import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ArchimedeanWhittakerUnfolding
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
open NumberField MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator Pointwise
noncomputable section
namespace RankinSelbergTheory.WhittakerModels.XArch
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open AutomorphicRepresentationsGL.Loc (cp)

section
variable {H : Type} [Group H] {S T : Set H} {f : H → ℂ}

theorem rightFinite_iff : IsRightTranslationFinite S f ↔ ∃ V : Submodule ℂ (H → ℂ), V.FG ∧ ∀ k ∈ S, rt k f ∈ V :=
  Module.Finite.iff_fg.trans ⟨fun h => ⟨_, h, fun k m => Submodule.subset_span ⟨k, m, rfl⟩⟩,
    fun ⟨_, h, m⟩ => h.of_le (Submodule.span_le.2 (forall_mem_image.2 m))⟩

def finSub (S : Set H) : Submodule ℂ (H → ℂ) where
  carrier := {f | IsRightTranslationFinite S f}
  zero_mem' := rightFinite_iff.2 ⟨⊥, Submodule.fg_bot, fun _ _ => rfl⟩
  add_mem' a b := let ⟨_, a, m⟩ := rightFinite_iff.1 a; let ⟨_, b, n⟩ := rightFinite_iff.1 b; rightFinite_iff.2 ⟨_, a.sup b, fun k h => Submodule.add_mem_sup (m k h) (n k h)⟩
  smul_mem' c _ a := let ⟨V, a, m⟩ := rightFinite_iff.1 a; rightFinite_iff.2 ⟨V, a, fun k h => V.smul_mem c (m k h)⟩

theorem rightFinite_mono (h : IsRightTranslationFinite S f) (le : T ⊆ S) : IsRightTranslationFinite T f := rightFinite_iff.2 ((rightFinite_iff.1 h).imp fun _ h => ⟨h.1, fun k m => h.2 k (le m)⟩)

theorem rightFinite_mul (a : IsRightTranslationFinite S f) (b : IsRightTranslationFinite T f) (c : ∀ s ∈ S, ∀ t ∈ T, s * t = t * s) : IsRightTranslationFinite (S * T) f := by
  obtain ⟨V, fg, m⟩ := rightFinite_iff.1 a
  obtain ⟨u, le, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (Module.Finite.iff_fg.1 b)
  obtain ⟨u, sub, rfl⟩ := Finset.subset_set_image_iff.1 le
  let R (k : H) := LinearMap.funLeft ℂ ℂ (· * k)
  have mul (s t) : rt (s * t) f = R s (rt t f) := funext fun _ => congrArg f (mul_assoc ..).symm
  refine rightFinite_iff.2 ⟨⨆ t : u, V.map (R t), Submodule.fg_iSup _ fun _ => fg.map _, ?_⟩
  rintro _ ⟨s, hs, t, ht, rfl⟩
  rw [mul, ← Submodule.mem_comap]
  refine Submodule.span_le.2 (Finset.forall_mem_image.2 fun t ht => ?_) (e.le (Submodule.subset_span ⟨t, ht, rfl⟩))
  exact Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem ⟨t, ht⟩ ⟨_, m s hs, by rw [← mul, ← mul, c s hs t (sub ht)]⟩)

theorem rightFinite_pi {ι A : Type} [Fintype ι] [DecidableEq ι] [Group A] (j : (ι → A) →* H) (U : Subgroup A) (h : ∀ i, IsRightTranslationFinite ((fun u => j (Pi.mulSingle i u)) '' U) f) :
    IsRightTranslationFinite (j '' {u | ∀ i, u i ∈ U}) f := by
  suffices ∀ s : Finset ι, IsRightTranslationFinite (j '' {u | ∀ i, u i ∈ U ∧ (i ∉ s → u i = 1)}) f by simpa using this .univ
  refine Finset.induction (FiniteDimensional.span_of_finite _ ((((finite_singleton 1).subset fun u h => funext fun i => (h i).2 (by simp)).image _).image _))
    fun i s hi ih => rightFinite_mono (rightFinite_mul ih (h i) ?_) ?_
  · rintro _ ⟨u, m, rfl⟩ _ ⟨a, -, rfl⟩
    refine Commute.map (funext fun k => ?_) j
    by_cases e : k = i <;> simp [e, (m i).2 hi]
  · rintro _ ⟨u, m, rfl⟩
    refine ⟨_, ⟨Function.update u i 1, fun k => ?_, rfl⟩, _, ⟨u i, (m i).1, rfl⟩, (map_mul ..).symm.trans (congrArg j (funext fun k => ?_))⟩
    · by_cases e : k = i
      exacts [by simp [e], by simpa [e] using m k]
    · by_cases e : k = i <;> simp [e]
end

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π π' : Cusp K (Fin n)} {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {b : Bool}

theorem partialWhittakerCoefficient_integral {Y : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [SFinite μ]
    {a : Y → ℂ} {p : Y → G K n} (ca : Continuous a) (ia : Integrable a μ) (cp : Continuous p) (φ : π.1) (bd : ∃ C, ∀ g, ‖φ.1 g‖ ≤ C) (g) :
    PartialWhittakerCoefficient (χb K b) 1 (fun g => ∫ y, a y * φ.1 (g * p y) ∂μ) g = ∫ y, a y * PartialWhittakerCoefficient (χb K b) 1 φ.1 (g * p y) ∂μ := by
  obtain ⟨C, bd⟩ := bd
  rw [A1.partialWhittakerCoefficient_integral₂ (Φ := fun y g => a y * φ.1 (g * p y)) (additiveCharacter_property b) (ca.fst'.mul ((π.cont φ.2).comp (continuous_snd.mul cp.fst'))) (ia.norm.mul_const C)
    fun _ _ => norm_mul_le_of_le le_rfl (bd _)]
  simp only [PartialWhittakerCoefficient, mul_assoc, integral_const_mul]

theorem compare {F F' : ArchimedeanGL₃ K n → ℂ} {c c' : ℂ} (hF : Continuous F) (hF' : Continuous F')
    (h : ∀ a, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a → ∃ t, ∫ y, a (rI y) * F y ∂ν = t * c ∧ ∫ y, a (rI y) * F' y ∂ν = t * c') : F' 1 * c = F 1 * c' := by
  have := isMulRightInvariant_archimedeanGL ν
  refine eq_of_forall_dist_le fun ε e0 => ?_
  obtain ⟨a, t, k⟩ := IntertwinerWhittakerLemmas.approx' (glL (AutomorphicRepresentationsGL.RP K) (CP K) n) ν (f := ![(F' · * c), (F · * c')]) (Fin.forall_fin_two.2 ⟨hF'.mul continuous_const, hF.mul continuous_const⟩) (half_pos e0)
  obtain ⟨t, e, e'⟩ := h a t
  have k0 : ‖∫ y, a (rI y) * (F' y * c) ∂ν - F' 1 * c‖ ≤ _ := k 0
  have k1 : ‖∫ y, a (rI y) * (F y * c') ∂ν - F 1 * c'‖ ≤ _ := k 1
  simp only [← mul_assoc, integral_mul_const, e, e', mul_right_comm t c c', ← dist_eq_norm] at k0 k1
  exact (dist_triangle_left ..).trans ((add_le_add k0 k1).trans (add_halves ε).le)

theorem exists_linear_partialWhittakerCoefficient (hn : 0 < n) (hu : π.Unitary) (b : Bool) (g : G K n) : ∃ L : π.1 →ₗ[ℂ] ℂ, ∀ φ : π.1, PartialWhittakerCoefficient (χb K b) 1 φ.1 g = L φ := by
  obtain ⟨D, h, W, M⟩ := exists_archimedeanWhittakerModel hn hu b Measure.haar
  exact ⟨W ∘ₗ ((tE D h).ρ g).toLinearMap ∘ₗ D.i, fun φ => .trans (by rw [M.hW, partialWhittakerCoefficient_rightTranslate₂, one_mul]) (congrArg W (M.eqv g φ))⟩

section
variable {E : URep (G K n)} {i : π.1 →ₗ[ℂ] E.E} {W : E.E →ₗ[ℂ] ℂ} (M : Md b ν E i W) {E1 : URep (ArchimedeanGL₃ K n)}
include M

theorem kf_iff (S : Set (G K n)) (φ : π.1) : GlobalFlathSymplectic.IsKFiniteVector₂ (ur E) S (i φ) ↔ IsRightTranslationFinite S φ.1 := by
  have := (Submodule.fg_map_iff (N := .span ℂ ((fun g => (⟨rt g φ.1, π.rinv g _ φ.2⟩ : π.1)) '' S)) i M.inj).trans
    (Submodule.fg_map_iff π.1.subtype Subtype.val_injective).symm
  simp only [Submodule.map_span, image_image, M.eqv] at this
  exact Module.Finite.iff_fg.trans (this.trans Module.Finite.iff_fg.symm)

set_option maxHeartbeats 1000000 in
theorem slice (bdd : RamanujanSelberg.Bdd) (hn : 0 < n) (hu : π.Unitary) (h0 : BoundedIntertwiners E1 (ur E) (MonoidHom.inl _ _) ≠ ⊥) {Λ} (hΛ : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (cb b) E1 Λ) {a0 x0}
    (t0 : (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a0) (n0 : Λ (fun y => a0 (rI y)) x0 ≠ 0) : ∃ l : JS' E1 E → GF K n → ℂ,
    (∀ W, RankinSelbergTheory.Adm b π W → ∃ κ, ∀ k, l κ k = ∏ᶠ v, W v (cp v k)) ∧ ∀ (κ : JS' E1 E) (x : E1.E), GlobalFlathSymplectic.IsKFiniteVector₂ (ur E1) (ArchimedeanMaximalCompactGL K n) x →
      ∃ φ : π.1, IsRightTranslationFinite (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) φ.1 ∧ i φ = κ.1 x ∧ ∀ a, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a → ∀ g k,
        ∫ y, a (rI y) * PartialWhittakerCoefficient (χb K b) 1 φ.1 (g * y, k) ∂ν = Λ (fun y => a (rI (g⁻¹ * y))) x * l κ k := by
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI E μ ca).2 E1 h0
  obtain ⟨rp, hr⟩ := M.rp
  obtain ⟨l, l0, hl⟩ := M.core hr S1.scOf hn hu (Submodule.nontrivial_iff_ne_bot.1 P.irr.1) hΛ t0 n0
  obtain ⟨Φ0, -, e0, -, w0⟩ := hl a0 x0 t0
  obtain ⟨-, g2⟩ := fin_fac (b := b) P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ l0 e0 n0 fun y k => by simpa only [inv_one, one_mul] using w0 y 1 k
  refine ⟨fun κ k => l (IntertwinerRepresentation E1 E k κ), g2, fun κ x kx => ?_⟩
  have kf : GlobalFlathSymplectic.IsKFiniteVector₂ (ur E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (κ.1 x) := kf_J StrongMultiplicityOne₂.flI.toGen2 (smooth_JRep _ _ _) Loc.Kf_compact (fun k hk =>
    ⟨k.1, (mem_KA'.1 hk).1, k.2, (mem_KA'.1 hk).2, by simp⟩) kx κ
  obtain ⟨φ, e⟩ := M.kf _ kf
  have fin := (kf_iff M (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) φ).1 (by rwa [e])
  refine ⟨φ, fin, e, fun a t g k => ?_⟩
  obtain ⟨Φ, e1, -, -, w⟩ := hl a x t
  obtain ⟨ψ, p1, p2⟩ := M.conv _ (tc t) φ
  refine .trans ?_ (w κ g k)
  rw [e] at p2
  rw [M.inj ((e1 κ).trans (p2.trans (oT_intertwiner_eq_integral κ (tc t) x)).symm), p1, partialWhittakerCoefficient_integral (tc t).1 ((tc t).1.integrable_of_hasCompactSupport (tc t).2) (.prodMk_left 1)]
  · simp only [Prod.mk_mul_mk, mul_one]
  · exact (eq_or_ne φ.1 0).elim (fun e => ⟨0, by simp [e]⟩) fun ne => (bdd K n π hn hu _ ⟨φ.2, fin⟩ ne).bdd
end

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem smooth {D : Dat π} {h W} (M : Md b ν (tE D h) D.i W) (φ : π.1) (bd : ∃ C, ∀ g, ‖φ.1 g‖ ≤ C) (fin : IsRightTranslationFinite ((·, 1) '' (ArchimedeanMaximalCompactGL K n : Set (ArchimedeanGL₃ K n))) φ.1)
    {w : ArchimedeanGL₃ K n → ℂ} {c : GF K n → ℂ} (e : ∀ g, PartialWhittakerCoefficient (χb K b) 1 φ.1 g = w g.1 * c g.2) {x} (ne : PartialWhittakerCoefficient (χb K b) 1 φ.1 x ≠ 0) :
    ∃ (ψ : π.1) (U : Subgroup (GF K n)), IsOpen (U : Set (GF K n)) ∧ (∀ u ∈ U, (tE D h).ρ (1, u) (D.i ψ) = D.i ψ) ∧
      GlobalFlathSymplectic.IsKFiniteVector₂ (ur (tE D h)) ((·, 1) '' (ArchimedeanMaximalCompactGL K n : Set (ArchimedeanGL₃ K n))) (D.i ψ) ∧ ∃ t ≠ 0, ∀ g, PartialWhittakerCoefficient (χb K b) 1 ψ.1 (g, x.2) = w g * t := by
  rw [e, mul_ne_zero_iff] at ne
  have cc : Continuous fun u => c (x.2 * u) := .comp ((((continuous_WK (additiveCharacter_property b) (π.cont φ.2) 1).comp (.prodMk_right x.1)).div_const (w x.1)).congr
    fun k => by simp [e, ne.1]) (continuous_const_mul _)
  obtain ⟨U, o, cU, le⟩ := locallyProfinite_GL_finiteAdeles _ (cc.tendsto 1 (Metric.closedBall_mem_nhds _ (half_pos (norm_pos_iff.2 ne.2))))
  have : CompactSpace U := isCompact_iff_compactSpace.1 cU
  have : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology (U : Set (GF K n))
  obtain ⟨μ, _, _⟩ : ∃ μ : Measure U, μ.IsMulLeftInvariant ∧ IsProbabilityMeasure μ := ⟨.haarMeasure ⊤, inferInstance, ⟨Measure.haarMeasure_self⟩⟩
  have : IsFiniteMeasure μ := ⟨by rw [measure_univ]; simp⟩
  have : IsFiniteMeasureOnCompacts μ := ⟨fun _ _ => measure_lt_top _ _⟩
  have := IsFiniteMeasure.toSigmaFinite μ
  have cp : Continuous fun u : U => ((1, u.1) : G K n) := continuous_const.prodMk continuous_subtype_val
  obtain ⟨ψ, p1, p2⟩ := D.conv U μ _ cp (fun _ => 1) continuous_const φ
  replace p2 : D.i ψ = ∫ u : U, (tE D h).ρ (1, u.1) (D.i φ) ∂μ := by simp only [p2, one_mul]; rfl
  have key (E : URep (G K n)) : ∃ T : E.E →ₗ[ℂ] E.E, ∀ v, T v = ∫ u : U, E.ρ (1, u.1) v ∂μ ∧ (∀ u ∈ U, E.ρ (1, u) (T v) = T v) ∧ ∀ g, E.ρ (g, 1) (T v) = T (E.ρ (g, 1) v) := by
    have int (v) : Integrable (fun u : U => E.ρ (1, u.1) v) μ := ((E.cont v).comp cp).integrable_of_hasCompactSupport (.of_compactSpace _)
    have cm (g) (f : U → E.E) : E.ρ g (∫ u, f u ∂μ) = ∫ u, E.ρ g (f u) ∂μ := ((E.ρ g).toLinearIsometry.integral_comp_comm _).symm
    have mul (g k v) : E.ρ g (E.ρ k v) = E.ρ (g * k) v := ((ur E).mul ..).symm
    refine ⟨⟨⟨fun v => ∫ u : U, E.ρ (1, u.1) v ∂μ, fun _ _ => by simp only [map_add, integral_add (int _) (int _)]⟩,
      fun _ _ => by simp [integral_smul]⟩, fun v => ⟨rfl, fun u m => ?_, fun g => ?_⟩⟩ <;>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, cm, mul, Prod.mk_mul_mk, mul_one, one_mul]
    exact integral_mul_left_eq_self (fun u : U => E.ρ (1, u.1) v) ⟨u, m⟩
  obtain ⟨T, hT⟩ := key (tE D h)
  refine ⟨ψ, U, o, ?_⟩
  rw [p2, ← (hT _).1]
  refine ⟨(hT _).2.1, ((kf_iff M _ φ).2 fin).map (π' := ur (tE D h)) T fun k m => ⟨k, m, m.elim fun g e => e.2 ▸ (hT _).2.2 g⟩, ∫ u : U, c (x.2 * u.1) ∂μ, fun z => ?_, fun g => ?_⟩
  · have := (convex_closedBall _ _).integral_mem (μ := μ) (f := fun u : U => c (x.2 * u.1)) Metric.isClosed_closedBall (.of_forall fun u => le u.2)
      ((cc.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _))
    exact (half_lt_self (norm_pos_iff.2 ne.2)).not_ge (by simpa [z] using this)
  · rw [p1, partialWhittakerCoefficient_integral continuous_const (integrable_const _) cp φ bd]; simp [e, integral_const_mul]

set_option maxHeartbeats 1000000 in
theorem transfer (bdd : RamanujanSelberg.Bdd) (hn : 0 < n) (hu : π.Unitary) (hu' : π'.Unitary) (S : SameInf π π') (φ : π.1) (bd : ∃ C, ∀ g, ‖φ.1 g‖ ≤ C) (ne : φ.1 ≠ 0)
    (fin : IsRightTranslationFinite ((·, 1) '' (ArchimedeanMaximalCompactGL K n : Set (ArchimedeanGL₃ K n))) φ.1) {w : ArchimedeanGL₃ K n → ℂ} {c : GF K n → ℂ} (e : ∀ g, PartialWhittakerCoefficient (χb K b) 1 φ.1 g = w g.1 * c g.2)
    {V} (hV : RankinSelbergTheory.Adm b π' V) : ∃ φ' ∈ π'.fin, ∀ g, PartialWhittakerCoefficient (χb K b) 1 φ' g = w g.1 * ∏ᶠ v, V v (cp v g.2) := by
  obtain ⟨D, h, W, E1, Λ, a0, x0, M, hE, hΛ, t0, -, n0, -⟩ := facAll S1.scOf hn hu b Measure.haar
  obtain ⟨D', h', W', M'⟩ := exists_archimedeanWhittakerModel hn hu' b Measure.haar
  obtain ⟨μ, _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨μ', _, ca'⟩ := M'.compactApproximateIdentity₂
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D h) μ ca).2 E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨⟨E1', hE'⟩, -⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE D' h') μ' ca'
  obtain ⟨l, -, s⟩ := slice M bdd hn hu (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ t0 n0
  obtain ⟨l', pure, s'⟩ := slice M' bdd hn hu' (same_hom D h D' h' S hE hE') hΛ t0 n0
  obtain ⟨κ', hκ⟩ := pure V hV
  obtain ⟨x, hx⟩ := not_forall.1 (mt (eq_zero_of_WK_eq_zero hn (additiveCharacter_property b) φ.2) ne)
  obtain ⟨ψ, U, o, fix, kf, t, t0, ht⟩ := smooth M φ bd fin e hx
  obtain ⟨m, κ, -, -, -, sum⟩ := P.basis U o
  obtain ⟨v, sum, kv⟩ : ∃ v : Fin m → E1.E, ∑ a, (κ a).1 (v a) = D.i ψ ∧ ∀ a, GlobalFlathSymplectic.IsKFiniteVector₂ (ur E1) (ArchimedeanMaximalCompactGL K n) (v a) := ⟨_, sum _ fix, fun a =>
    kf.map (π' := ur E1) (ContinuousLinearMap.adjoint (κ a).1).toLinearMap fun k m => ⟨_, ⟨k, m, rfl⟩, (adj_tw _ _ _ ((κ a).2.1 k) _).symm⟩⟩
  choose f _ f2 f3 using fun a => s (κ a) _ (kv a)
  choose f' f1 _ f3' using fun a => s' κ' _ (kv a)
  obtain rfl : ∑ a, f a = ψ := M.inj (((map_sum ..).trans (Finset.sum_congr rfl fun a _ => f2 a)).trans sum)
  have : ∑ a, (l (κ a) x.2 / t) • f' a ∈ (finSub (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n : Set (G K n))).comap π'.1.subtype := sum_mem fun a _ => Submodule.smul_mem _ _ (f1 a)
  refine ⟨_, ⟨Subtype.prop _, this⟩, fun ⟨g, k⟩ => ?_⟩
  obtain ⟨L, hL⟩ := exists_linear_partialWhittakerCoefficient hn hu b (g, x.2)
  obtain ⟨L', hL'⟩ := exists_linear_partialWhittakerCoefficient hn hu' b (g, k)
  rw [hL', ← hκ, ← div_eq_of_eq_mul t0 (ht g), hL, map_sum, map_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ct {π : Cusp K (Fin n)} (φ : π.1) (k) : Continuous fun y => PartialWhittakerCoefficient (χb K b) 1 φ.1 (g * y, k) :=
    (continuous_WK (additiveCharacter_property b) (π.cont φ.2) 1).comp ((continuous_const_mul g).prodMk continuous_const)
  have := compare (ct (f a) x.2) (ct (f' a) k) fun α t => ⟨_, f3 a α t g x.2, f3' a α t g k⟩
  rw [mul_one, hL, hL'] at this
  rw [map_smul, smul_eq_mul]; linear_combination this / t

theorem exists_finiteAdelic_component_eq (s : Finset (RamanujanSelberg.Pl K)) (g : ∀ v : RamanujanSelberg.Pl K, AutomorphicComparison.GLv (Fin n) v) : ∃ k : GF K n, ∀ v, cp v k = if v ∈ s then g v else 1 := by
  refine s.induction ⟨1, by simp⟩ fun u s hu ⟨k, h⟩ => ⟨k * (finitePlaceEmbeddingGL u (g u)).2, fun v => ?_⟩
  obtain rfl | ne := eq_or_ne v u
  exacts [by simp [h, hu, Loc.cp_jF_snd], by simp [h, ne, ne.symm, Loc.localComponent_finiteEmbedding_of_ne₂]]

theorem exists_adm [IsTotallyComplex K] (hn : 0 < n) (hu : π.Unitary) : ∃ V, RankinSelbergTheory.Adm true π V ∧ (∃ k : GF K n, ∏ᶠ v, V v (cp v k) ≠ 0) ∧
    ∀ v, (π.loc v).Sph → ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, V v (g * k) = V v g := by
  have gw := (facEx S1.scOf K n π true hn hu).1
  obtain ⟨V₀, ad, one⟩ := ArchimedeanUnfolding₂.ex_one (π := π) (b := true) fun v => C4.ψt v ▸ C4.gw (facEx S1.scOf) hn hu v
  have (v : RamanujanSelberg.Pl K) : ∃ V ∈ Wh (π.loc v) (ψb true v), (∃ g, V g ≠ 0) ∧ ((π.loc v).Sph → ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, V (g * k) = V g) ∧
      ((∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, V₀ v (g * k) = V₀ v g) → V = V₀ v) := by
    by_cases h : (π.loc v).Sph → ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, V₀ v (g * k) = V₀ v g
    · exact ⟨_, ad.1 v, ⟨1, by simp [one]⟩, h, fun _ => rfl⟩
    obtain ⟨⟨y, y0, fix⟩, h⟩ := Classical.not_imp.1 h
    obtain ⟨L, hL, z, e⟩ := ad.1 v
    refine ⟨_, ⟨L, hL, y, rfl⟩, ?_, fun _ k m g => by simp [fix k m], fun k => (h k).elim⟩
    by_contra! k
    obtain a | a := (gw v).1.2.2 (⨅ g, (L ∘ₗ (π.loc v).π g).ker) fun g x m =>
      (Submodule.mem_iInf _).2 fun k => by simpa using (Submodule.mem_iInf _).1 m (k * g)
    · exact y0 (a.le ((Submodule.mem_iInf _).2 k))
    · exact one_ne_zero ((one v).symm.trans ((congrFun e 1).trans ((Submodule.mem_iInf _).1 (a.ge (Submodule.mem_top (x := z))) 1)))
  choose V mem ne sph eq using this
  choose g ne using ne
  have ae : AeS V := ad.2.mono fun v h => eq v h.2 ▸ h
  refine ⟨V, ⟨mem, ae⟩, (exists_finiteAdelic_component_eq (eventually_cofinite.1 ae).toFinset g).imp fun k h => finprod_ne_zero fun v => ?_, sph⟩
  rw [h]; split_ifs with m
  exacts [ne v, ne_zero_of_eq_one (by_contra fun k => m ((Finite.mem_toFinset _).2 fun h => k h.1))]

theorem sph_of (hn : 0 < n) (hu : π.Unitary) (φ : π.1) {w : ArchimedeanGL₃ K n → ℂ} {V : ∀ v : RamanujanSelberg.Pl K, AutomorphicComparison.GLv (Fin n) v → ℂ}
    (e : ∀ g, PartialWhittakerCoefficient (χb K b) 1 φ.1 g = w g.1 * ∏ᶠ v, V v (cp v g.2)) {v k} (h : ∀ g, V v (g * k) = V v g) : rt (finitePlaceEmbeddingGL v k) φ.1 = φ.1 := by
  refine sub_eq_zero.1 (eq_zero_of_WK_eq_zero hn (additiveCharacter_property b) (⟨_, π.rinv (finitePlaceEmbeddingGL v k) _ φ.2⟩ - φ).2 fun g => ?_)
  obtain ⟨L, hL⟩ := exists_linear_partialWhittakerCoefficient hn hu b g
  refine (hL (⟨_, π.rinv (finitePlaceEmbeddingGL v k) _ φ.2⟩ - φ)).trans ?_
  rw [map_sub, ← hL, ← hL, partialWhittakerCoefficient_rightTranslate₂, e, e, sub_eq_zero]
  refine congrArg₂ _ (congrArg w (mul_one _)) (finprod_congr fun u => ?_)
  obtain rfl | ne := eq_or_ne v u
  exacts [by simp [h, Loc.cp_jF_snd], by simp [ne, ne.symm, Loc.localComponent_finiteEmbedding_of_ne₂]]

end RankinSelbergTheory.WhittakerModels.XArch
