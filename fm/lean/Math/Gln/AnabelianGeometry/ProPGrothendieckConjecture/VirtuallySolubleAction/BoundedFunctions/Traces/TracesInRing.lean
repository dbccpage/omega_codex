import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.ContinuousAdditiveMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime]
instance t2Space_dualNumber_padicComplex : T2Space (DualNumber ℂ_[p]) := inferInstanceAs (T2Space (ℂ_[p] × ℂ_[p]))
section
variable {V I : Type} [Group V] [TopologicalSpace V] [CompactSpace V] {l : V → ℂ_[p]} (hl : isContinuousAdditiveMap₂ l) {s : Pt p V} (cs : Continuous s) (hs : ∀ y, l y = 0 → s y = 1)
include hl cs hs
theorem exists_character_span_approx {η : ℝ} (η0 : 0 < η) : ∃ g ∈ Submodule.span ℂ_[p] {f : V → ℂ_[p] | ∃ ζ : Pt p V, Continuous ζ ∧ f = ζ}, ∀ y, ‖s y - 1 - g y * l y‖ ≤ η := by
  obtain ⟨M, hM⟩ := (isCompact_range cs).isBounded.exists_norm_le
  replace hM := fun y => hM _ ⟨y, rfl⟩
  have M1 : 1 ≤ M := by simpa using hM 1
  have e0 : 0 < η / M := by positivity
  have n : ∀ a b : ℂ_[p], ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  obtain ⟨ρ, r0, hρ⟩ := (isClosed_le (continuous_const (y := η / M)) (cs.sub (continuous_const (y := 1))).norm).isCompact.exists_forall_le' (a := 0) hl.1.norm.continuousOn
    fun t o => norm_pos_iff.2 fun z => e0.not_ge (by simpa [hs t z] using o)
  replace hρ : ∀ y, ‖l y‖ < ρ → ‖s y - 1‖ ≤ η / M := fun y o => (not_le.1 fun k => (hρ y k).not_gt o).le
  obtain ⟨G, _, _, f, c, hf⟩ := exists_finite_quotient_eq_one_iff_norm_lt hl (lt_min r0 (mul_pos r0 e0))
  have := Fintype.ofFinite G
  have : NeZero ((Monoid.exponent G : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have cd := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ_[p]
  have := Nat.finite_of_card_ne_zero (cd ▸ Nat.card_pos.ne' : Nat.card (G →* ℂ_[p]ˣ) ≠ 0)
  have := Fintype.ofFinite (G →* ℂ_[p]ˣ)
  have sp := ((linearIndependent_monoidHom G ℂ_[p]).comp (fun φ : G →* ℂ_[p]ˣ => (Units.coeHom _).comp φ) fun a b e => MonoidHom.ext fun y => Units.ext (DFunLike.congr_fun e y)).span_eq_top_of_card_eq_finrank'
    (by simpa using cd)
  let r := Function.invFun f
  refine ⟨_, Submodule.mem_comap.1 <| (sp.ge.trans (Submodule.span_le.2 ?_) : ⊤ ≤ Submodule.comap (LinearMap.funLeft _ _ f) _) (Submodule.mem_top (x := fun z => if ‖l (r z)‖ < ρ then 0 else (s (r z) - 1) / l (r z))), fun y => ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact Submodule.subset_span ⟨((Units.coeHom _).comp φ).comp f, (c.comp fun z => (φ z : ℂ_[p])).continuous, rfl⟩
  have q := lt_min_iff.1 ((hf (y * (r (f y))⁻¹)).1 (by rw [map_mul, map_inv, Function.invFun_eq (f := f) ⟨y, rfl⟩, mul_inv_cancel]))
  rw [LinearMap.funLeft_apply]
  generalize r (f y) = z at q
  obtain ⟨w, rfl⟩ : ∃ w, y = w * z := ⟨y * z⁻¹, by simp⟩
  rw [mul_inv_cancel_right] at q
  split_ifs with o
  · rw [zero_mul, sub_zero]
    exact (hρ _ (by rw [hl.2]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt q.1 o))).trans (div_le_self η0.le M1)
  have z0 := r0.trans_le (not_lt.1 o)
  rw [show s (w * z) - 1 - (s z - 1) / l z * l (w * z) = (s w - 1) * s z - l w / l z * (s z - 1) by have := norm_pos_iff.1 z0; rw [map_mul, hl.2]; field_simp; ring, ← div_mul_cancel₀ η (one_pos.trans_le M1).ne']
  refine (n _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact mul_le_mul (hρ w q.1) (hM z) (norm_nonneg _) e0.le
  · refine mul_le_mul ?_ ((n _ _).trans (max_le (hM z) (by simpa using M1))) (norm_nonneg _) e0.le
    rw [norm_div, div_le_iff₀' z0]
    exact q.2.le.trans (mul_le_mul_of_nonneg_right (not_lt.1 o) e0.le)
theorem eval_eq_of_direction_kills_series [Fintype I] {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis x χ) {t} (H : ∀ ψ : Pt p V, Continuous ψ → ∃ d : MvPowerSeries I ℤ_[p] →+ ℂ_[p], Continuous d ∧ (∀ y, d (χ y) = ψ y * l y) ∧ d t = 0)
    {e e' : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (c' : Continuous e') (h : ∀ y, e' (χ y) = e (χ y) * s y) : e' t = e t := by
  have cψ := c.comp u.2.2.2.1
  obtain ⟨M, hM⟩ := (isCompact_range cψ).isBounded.exists_pos_norm_le
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η η0 => ?_))
  obtain ⟨g, m, k⟩ := exists_character_span_approx hl cs hs (div_pos η0 hM.1)
  obtain ⟨d, d1, d2, d3⟩ : ∃ d : MvPowerSeries I ℤ_[p] →+ ℂ_[p], Continuous d ∧ (∀ y, d (χ y) = e (χ y) * g y * l y) ∧ d t = 0 := by
    clear k
    induction m using Submodule.span_induction with
    | mem _ o => obtain ⟨ζ, z, rfl⟩ := o; exact H (e.toMonoidHom.comp χ * ζ) (cψ.mul z)
    | zero => exact ⟨0, continuous_const, by simp⟩
    | add _ _ _ _ a b => obtain ⟨a, a1, a2, a3⟩ := a; obtain ⟨b, b1, b2, b3⟩ := b; exact ⟨a + b, a1.add b1, by simp [a2, b2, mul_add, add_mul], by simp [a3, b3]⟩
    | smul r _ _ a => obtain ⟨a, a1, a2, a3⟩ := a; exact ⟨r • a, a1.const_smul r, fun y => by simp [a2]; ring, by simp [a3]⟩
  let D := e'.toAddMonoidHom - e.toAddMonoidHom - d
  have : ‖D t‖ ≤ η := (denseRange_linearCombination_character u).induction_on (p := fun f => ‖D f‖ ≤ η) t (isClosed_le ((c'.sub c).sub d1).norm continuous_const) fun a => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg η0.le fun y _ => ?_
    rw [map_zsmul]
    refine (IsUltrametricDist.norm_zsmul_le _ _).trans ?_
    rw [show D (χ y) = e (χ y) * (s y - 1 - g y * l y) by simp [D, h, d2]; ring, norm_mul, ← mul_div_cancel₀ η hM.1.ne']
    exact mul_le_mul (hM.2 _ ⟨y, rfl⟩) (k y) (norm_nonneg _) hM.1.le
  simpa [D, d3] using this
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem exists_dualNumber_deformation (ψ : Pt p O) {m : Q → ℂ_[p]} (hm : IsZeroExtendedHom O m) : ∃ θ : O →* DualNumber ℂ_[p], ∀ y, θ y = ⟨ψ y, ψ y * m y⟩ := by
  have : m 1 = 0 := by simpa using hm.2.2 1 (one_mem _) 1 (one_mem _)
  exact ⟨⟨⟨fun y => TrivSqZeroExt.inl (ψ y) + TrivSqZeroExt.inr (ψ y * m y), by ext <;> simp [this]⟩, fun u v => by ext <;> simp [hm.2.2]; ring⟩, fun _ => Prod.ext (add_zero _) (zero_add _)⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ)
include hQ u
theorem exists_dualNumber_eval {e : SurfacePowerSeriesRing p h →+* ℂ_[p]} (c : Continuous e) {m : Q → ℂ_[p]} (hm : Continuous m) {θ : O →* DualNumber ℂ_[p]} (k : ∀ y, θ y = ⟨e (χ y), e (χ y) * m y⟩) :
    ∃ ev : SurfacePowerSeriesRing p h →+* DualNumber ℂ_[p], Continuous ev ∧ θ = ev.toMonoidHom.comp χ ∧ ∀ f, (ev f).fst = e f ∧ (ev f).snd = ∑ i, m (x i) * e (onePlusXMulPderiv i f) := by
  obtain ⟨ev, d, v⟩ := exists_continuous_eval_dualNumber (fun i => θ (x i) - 1) fun i => by rw [TrivSqZeroExt.fst_sub, k]; simpa [u.2.2.2] using norm_map_X_lt_one c i
  have cψ := c.comp u.2.2.1
  have cθ : Continuous θ := Continuous.congr (cψ.prodMk (cψ.mul (hm.comp continuous_subtype_val))) fun y => (k y).symm
  have q : θ = ev.toMonoidHom.comp χ := MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u) (θ.eqLocus _) (isClosed_eq cθ
    (d.comp u.2.2.1)) fun i => show _ = ev (χ _) by simp [u.2.2.2, v])
  have r : ∀ y, ev (χ y) = _ := fun y => (DFunLike.congr_fun q y).symm.trans (k y)
  obtain rfl : IR.klF ev = e := ringHom_ext_of_character (ub_of_uv hQ u) (continuous_fst_eval d) c fun y => by rw [kl_F, r]; rfl
  exact ⟨ev, d, q, fun f => ⟨rfl, snd_eval_eq_sum_onePlusXMulPderiv_surface u d (fun y => congrArg TrivSqZeroExt.snd (r y)) f⟩⟩
theorem sum_eval_eq_zero_of_general_torsion_points {J : Type} [Fintype J] (f : J → SurfacePowerSeriesRing p h) (c : J → ℂ_[p]) (H : HoldsOffThinSet fun ψ : Pt p O => ψ ∈ FiniteOrderCharacters₂ p O → ∀ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e → ψ = e.toMonoidHom.comp χ → ∑ j, c j * e (f j) = 0)
    (e : SurfacePowerSeriesRing p h →+* ℂ_[p]) (ce : Continuous e) : ∑ j, c j * e (f j) = 0 := by
  obtain ⟨φ, m, ⟨ψ, -, cψ, n⟩, H⟩ := H
  have w := ub_of_uv hQ u
  obtain ⟨g, hg⟩ := (mem_bf_iff_exists_finsupp w φ).1 m
  replace hg : ∀ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e → φ (e.toMonoidHom.comp χ) = ∑ j : g.support, algebraMap _ ℂ_[p] (g j) * e j := fun e c => by
    rw [hg e c, Finsupp.sum, ← Finset.sum_coe_sort]; simp only [Algebra.smul_def]
  have k {J : Type} [Fintype J] (f : J → SurfacePowerSeriesRing p h) (c : J → ℂ_[p]) d : coeff d (∑ j, c j • MvPowerSeries.map (zC p) (f j)) = ∑ j, c j * zC p (coeff d (f j)) := by simp [coeff_map]
  have := seriesVanishingAtTorsionPoints_holds p _ (g.support × J) (fun z => z.1.1 * f z.2) (fun z => algebraMap _ ℂ_[p] (g z.1) * c z.2) fun e d ⟨n, hn⟩ => by
    have d' := d.comp u.2.2.1
    simp only [map_mul, mul_mul_mul_comm _ (c _), Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, ← hg e d]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun o => H _ trivial d' o ?_ e d rfl)
    have f : (Set.range (e.toMonoidHom.comp χ)).Finite := (Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p])).finite_toSet.subset (by
      rintro _ ⟨y, rfl⟩
      exact (Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos n) _).2 (mem_closed_subgroup_of_generators_mem₄ w ((powMonoidHom (p ^ n)).comp (e.toMonoidHom.comp χ)).ker (isClosed_singleton.preimage (d'.pow _))
        (fun i => by simpa [u.2.2.2] using hn i) y))
    have := f.to_subtype
    exact ((IsLocallyConstant.iff_continuous (Set.rangeFactorization (e.toMonoidHom.comp χ))).2 (d'.subtype_mk _)).comp Subtype.val
  have z : (∑ j : g.support, algebraMap _ ℂ_[p] (g j) • MvPowerSeries.map (zC p) j.1) * ∑ j, c j • MvPowerSeries.map (zC p) (f j) = 0 := by
    ext1 d
    rw [map_zero, ← this d, ← k, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [map_mul, smul_mul_smul_comm]
  refine kl_val _ _ (fun d => ?_) e ce
  rw [← k, (mul_eq_zero.1 z).resolve_left fun o => n ?_, map_zero]
  obtain ⟨E, hE⟩ := exists_evaluation_universalCharacter w
  rw [← show (E ψ).toMonoidHom.comp χ = ψ from MonoidHom.ext (hE ψ cψ).2, hg _ (hE ψ cψ).1]
  exact kl_val _ _ (fun d => by rw [← k, o, map_zero]) _ (hE ψ cψ).1
include p2
theorem exists_trace_eq_eval (k : O →* O) (kc : Continuous k) (hk : ∀ ψ : Pt p O, Continuous ψ → ∀ y, ψ (k y) = ψ y) : ∃ t : SurfacePowerSeriesRing p h, ∀ (R : Type) [CommRing R] [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (ev : SurfacePowerSeriesRing p h →+* R) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → (∃ i, IsUnit (ev (X i))) → ∀ A, IsActionOnCohomology ψ k A → LinearMap.trace _ _ A = ev t := by
  have f2 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R), Continuous ev → ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w :=
    fun R _ _ _ _ ev c w => by rw [← mu_eq_zero_iff_exists_cocycle p2 hQ u c, show ev.toMonoidHom.comp χ ∘ x - 1 = ev ∘ X from funext fun i => by simp [u.2.2.2]]
  have kχ : ∀ y, χ (k y) = χ y := fun y => sub_eq_zero.1 (MvPowerSeries.ext fun d => by
    have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => χ (k y) - χ y) (fun _ => 1) (fun e c _ => by simpa [sub_eq_zero] using hk (e.toMonoidHom.comp χ) (c.comp u.2.2.1) y) d
    rwa [Fintype.sum_unique, one_mul, ← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at this)
  have kz : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ev : SurfacePowerSeriesRing p h →+* R} {c}, c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) → c ∘ k ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) :=
    fun m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp kc, fun y z => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, kχ]⟩
  choose α a1 a2 using exists_foxVector p2 hQ u
  let J := of fun i => α (k (x i))
  have j1 : ∀ i, IsSurfaceFoxVector x χ (k (x i)) (J i) := fun i => a1 _
  have cx : ∀ s t (f : SurfacePowerSeriesRing p h), coeff (.single s 1) (f * X t) = if t = s then constantCoeff f else 0 := fun s t f => by
    split_ifs with e
    · simpa [e, X_def] using coeff_add_mul_monomial 0 (.single s 1) f 1
    · exact X_dvd_iff.1 (dvd_mul_left _ _) _ (by simp [e])
  obtain ⟨m, -, m2⟩ := exists_symplecticForm_mulVec_eq_mul (zero_lt_two.trans_le u.2.1.1) J (by
      ext i j
      have := congrArg (coeff (.single j 1)) (a2 (k (x i)))
      rw [kχ, u.2.2.2, add_sub_cancel_left, ← one_mul (X i), cx] at this
      simpa [J, cx, one_apply, -Fintype.sum_sum_type] using this) fun w hw => by
    obtain ⟨c, m, rfl⟩ := (f2 _ (.id _) continuous_id w).1 hw
    exact (f2 _ (.id _) continuous_id _).2 ⟨_, kz m, funext fun i => a1 _ _ _ continuous_id c m⟩
  refine ⟨J.trace - 1 - m, ?_⟩
  rintro R _ _ _ _ _ ev _ ce rfl hu A' o
  have vx : ((fun y => (ev.toMonoidHom.comp χ) y - 1) ∘ x) = ev ∘ X := funext fun i => by simp [u.2.2.2]
  have jk : ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), (c ∘ k) ∘ x = J.map ev *ᵥ (c ∘ x) := fun c m => funext fun i => j1 i _ _ ce c m
  have mb := character_sub_one_mem_Zc (ψ := ev.toMonoidHom.comp χ) (ce.comp u.2.2.1)
  obtain ⟨-, hA⟩ := koszulMiddleHomologyFree_holds R h (ev ∘ X) hu
  obtain ⟨A, A1, A2, -⟩ := hA (J.map ev) (ev m) (by rw [← vx, ← jk _ mb]; exact funext fun i => by simp [kχ]) fun w => by
    refine LinearMap.congr_fun (f := kaPhi _ ∘ₗ toLin' (J.map ev)) (g := ev m • kaPhi _) ((Pi.basisFun R _).ext fun i => ?_) w
    have := congrArg ev (m2 (Pi.single i 1))
    rw [map_mul, ← symplecticForm_comp_ringHom, ← symplecticForm_comp_ringHom] at this
    convert this using 1
    · exact congrArg (mu _) (funext fun j => by simp)
    · exact congrArg (ev m * mu (ev ∘ X) ·) (funext fun j => by simp [Pi.single_apply, apply_ite ev])
  let r : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) →ₗ[R] SymplecticOrthogonal (ev ∘ X) := ((LinearMap.funLeft R R x).domRestrict _).codRestrict _ fun c => (mem_symplecticOrthogonal_iff _ _).2 ((f2 _ _ ce _).2 ⟨_, c.2, rfl⟩)
  have ri : Function.Injective r := fun c c' e => Subtype.ext (funext fun y => by
    have : ∀ i, c.1 (x i) = c'.1 (x i) := congrFun (congrArg Subtype.val e)
    simp only [a1 y _ _ ce _ c.2, a1 y _ _ ce _ c'.2, this])
  let E := LinearEquiv.ofBijective r ⟨ri, fun w => by
    obtain ⟨c, m, e⟩ := (f2 _ _ ce _).1 ((mem_symplecticOrthogonal_iff _ _).1 w.2)
    exact ⟨⟨c, m⟩, Subtype.ext e⟩⟩
  let F : IR.TwistedFirstCohomology (ev.toMonoidHom.comp χ) ≃ₗ[R] OrthogonalModSpan (ev ∘ X) := Submodule.Quotient.equiv _ _ E (by
    ext w
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, TwistedCoboundaries, Submodule.mem_span_singleton, Submodule.subtype_apply]
    constructor
    · rintro ⟨c, ⟨s, e⟩, rfl⟩
      exact ⟨s, (congrArg (s • ·) vx).symm.trans (congrArg (· ∘ x) e)⟩
    · rintro ⟨s, e⟩
      exact ⟨s • ⟨_, mb⟩, ⟨s, rfl⟩, Subtype.ext ((congrArg (s • ·) vx).trans e)⟩)
  rw [induced_cohomology_map_unique o (B := F.symm.conj A) fun c => ⟨⟨_, kz c.2⟩, rfl, ?_⟩, LinearMap.trace_conj', A2, map_sub, map_sub, map_one, AddMonoidHom.map_trace ev]
  obtain ⟨w, w1, w2⟩ := A1 (r c)
  exact F.symm_apply_eq.2 (w2.trans (congrArg Submodule.Quotient.mk (Subtype.ext (w1.trans (jk _ c.2).symm))))
end ProPGrothendieck.VirtuallySolubleAction
