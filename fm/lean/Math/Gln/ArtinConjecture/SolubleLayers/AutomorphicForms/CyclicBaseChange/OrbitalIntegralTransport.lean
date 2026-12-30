import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.TwistedConjugationNorms
noncomputable section
open MeasureTheory Filter Matrix Topology Polynomial
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (ElementCentralizer nrm TwistedOrbitalIntegral₂ LG IsTwoSidedHaarMeasure)
namespace ArtinSoluble.X.CyclicBaseChange₂.OrbitalIntegralTransport

section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {n : ℕ}

theorem implicit {M P : Type} [NontriviallyNormedField M] [NormedAlgebra K M] [CompleteSpace M] [NormedAddCommGroup P] [NormedSpace K P]
    [CompleteSpace P] {f : M × P → M} (h : ContDiff K ⊤ f) {x c a} (d : HasDerivAt (fun x => f (x, c)) a x) (a0 : a ≠ 0) {N} (hN : N ∈ 𝓝 x) :
    ∀ᶠ b in 𝓝 c, ∃ y ∈ N, f (y, b) = f (x, c) := by
  have s := (h.contDiffAt (x := (x, c))).analyticAt.hasStrictFDerivAt
  generalize fderiv K f (x, c) = D at s
  have u : ∀ y, D (y, 0) = y * a := DFunLike.congr_fun ((s.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := K) x c)).unique (d.hasFDerivAt.restrictScalars K))
  have m := (s.prodMk hasStrictFDerivAt_snd).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun z =>
    ⟨((z.1 - D (0, z.2)) / a, 0) + (0, z.2), by rw [map_add]; simp [u, a0]⟩)
  have : ∀ᶠ z : M × P in 𝓝 (f (x, c), c), ∃ y ∈ N, f (y, z.2) = z.1 :=
    m.ge ((continuousAt_fst (p := (x, c))).eventually_mem hN |>.mono fun z m => ⟨z.1, m, rfl⟩)
  exact this.curry_nhds.self_of_nhds

theorem root_near [CharZero K] [IsUltrametricDist K] {M : Type} [Field M] [Algebra K M] [FiniteDimensional K M] (φ : M →ₐ[K] Matrix (Fin n) (Fin n) K) {P : K[X]} (s : P.Separable)
    {γ : M} (g0 : γ ≠ 0) (z : aeval γ P = 0) {d m : ℕ} (hd : 0 < d) (l : P.natDegree < m) {N} (hN : N ∈ 𝓝 1) :
    ∃ ε > 0, ∀ Q : K[X], Q.natDegree < m → (∀ i : Fin m, ‖Q.coeff i - P.coeff i‖ < ε) → ∃ t, φ t ∈ N ∧ aeval (γ * t ^ d) Q = 0 := by
  let _ := spectralNorm.nontriviallyNormedField K M
  let _ := spectralNorm.normedAlgebra K M
  have := FiniteDimensional.complete K M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have e : ∀ Q : K[X], Q.natDegree < m → ∀ x : M, ∑ i : Fin m, Q.coeff i • x ^ (i : ℕ) = aeval x Q := fun Q l x => by
    rw [aeval_eq_sum_range' l, Finset.sum_range]
  obtain ⟨ε, e0, h⟩ := Metric.eventually_nhds_iff.1 (implicit (K := K) (f := fun z : M × (Fin m → K) => ∑ i, z.2 i • (γ * z.1 ^ d) ^ (i : ℕ))
    (by fun_prop) (x := 1) (c := fun i => P.coeff i) (a := aeval (γ * 1 ^ d) (derivative P) * (γ * (d * 1 ^ (d - 1))))
    (by simp only [e P l]; exact (P.hasDerivAt_aeval _).comp (1 : M) ((hasDerivAt_pow d (1 : M)).const_mul γ))
    (by simp [g0, hd.ne', s.aeval_derivative_ne_zero z]) (φ.toLinearMap.continuous_of_finiteDimensional.tendsto' 1 1 (map_one φ) hN))
  refine ⟨ε, e0, fun Q k b => (@h (fun i => Q.coeff i) ((dist_pi_lt_iff e0).2 fun i => (dist_eq_norm _ _).trans_lt (b i))).imp fun t a => ⟨a.1, ?_⟩⟩
  simpa only [e P l, e Q k, one_pow, mul_one, z] using a.2

open scoped Matrix.Norms.Operator in
theorem val_emb : IsOpenEmbedding (Units.val : GL (Fin n) K → _) :=
  have k (A : Type) [NormedRing A] [NormedAlgebra K A] [FiniteDimensional K A] : IsOpenEmbedding (Units.val : Aˣ → A) :=
    have := FiniteDimensional.complete K A; Units.isOpenEmbedding_val
  k (Matrix (Fin n) (Fin n) K)

theorem cont_coeff (i) : Continuous fun g : GL (Fin n) K => g.val.charpoly.coeff i :=
  ((((charpoly.univ K (Fin n)).coeff i).continuous_eval).comp (continuous_pi fun x : Fin n × Fin n =>
    (Units.continuous_val (M := Matrix (Fin n) (Fin n) K)).matrix_elem x.1 x.2)).congr fun _ => charpoly.univ_coeff_eval₂Hom _ (.id K) _ i

theorem stable (hn : 0 < n) {γ : GL (Fin n) K} (s : γ.val.charpoly.Separable) {Q S : Set (GL (Fin n) K)} (q : IsCompact Q) (c : IsCompact S) (o : IsOpen S) :
    ∀ᶠ z : GL (Fin n) K × GL (Fin n) K in 𝓝 (γ, 1), Commute z.2 z.1 → ∀ x, x⁻¹ * z.1 * x ∈ Q → ∀ y, y * (x⁻¹ * z.2 * x) ∈ S ↔ y ∈ S := by
  obtain ⟨W, hW, sub⟩ := compact_open_separated_mul_right c o le_rfl
  have tube : ∀ᶠ a : Fin n → K in 𝓝 0, ∀ y ∈ Q, 1 + ∑ i, a i • y.val ^ (i : ℕ) ∈ Units.val '' (W ∩ W⁻¹) :=
    q.eventually_forall_of_forall_eventually fun y _ => Continuous.tendsto' (f := fun z : (Fin n → K) × GL (Fin n) K => 1 + ∑ i, z.1 i • z.2.val ^ (i : ℕ))
      (by fun_prop) (0, y) 1 (by simp) (val_emb.isOpenMap.image_mem_nhds (inter_mem hW (inv_mem_nhds_one _ hW)))
  obtain ⟨w, d⟩ := SimpleTraceFormula.SupercuspidalOrbitalVanishing.ex_cyc hn s
  have cc : Continuous fun z : GL (Fin n) K × GL (Fin n) K => SimpleTraceFormula.SupercuspidalOrbitalVanishing.cm z.1.val w := continuous_matrix fun i j =>
    (continuous_apply i).comp (((Units.continuous_val.comp continuous_fst).pow j).matrix_mulVec continuous_const)
  have t := ((cc.matrix_det.tendsto (γ, 1)).inv₀ d).smul ((cc.matrix_adjugate.matrix_mulVec (B := fun z => (z.2.val - 1) *ᵥ w) (by fun_prop)).tendsto (γ, 1))
  simp only [Units.val_one, sub_self, zero_mulVec, mulVec_zero, smul_zero] at t
  filter_upwards [t.eventually tube, (cc.matrix_det.tendsto (γ, 1)).eventually_ne d] with ⟨g, t⟩ h d cm x m y
  obtain ⟨P, l, e⟩ := SimpleTraceFormula.SupercuspidalOrbitalVanishing.ex_poly hn ((SimpleTraceFormula.SupercuspidalOrbitalVanishing.cm g.val w).det⁻¹ • (SimpleTraceFormula.SupercuspidalOrbitalVanishing.cm g.val w).adjugate *ᵥ (t.val - 1) *ᵥ w)
  dsimp only at *
  have a : t.val - 1 = aeval g.val P := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_right_cancel (by
    rw [SimpleTraceFormula.SupercuspidalOrbitalVanishing.mul_cm (cm.units_val.sub_left (.one_left _)).eq, SimpleTraceFormula.SupercuspidalOrbitalVanishing.mul_cm (SimpleTraceFormula.SupercuspidalOrbitalVanishing.comm_aeval P), ← SimpleTraceFormula.SupercuspidalOrbitalVanishing.cm_mulVec l, ← e, mulVec_smul,
      mulVec_mulVec, mul_adjugate, smul_mulVec, inv_smul_smul₀ d, one_mulVec])
  obtain ⟨r, hr, f⟩ := h _ m
  rw [e] at f
  rw [show x⁻¹ * t * x = r from Units.ext (by
    simp only [f, e, Units.val_mul, sub_eq_iff_eq_add'.1 a, aeval_eq_sum_range' l, Finset.sum_range, Units.conj_pow', mul_add, add_mul, mul_one,
      Units.inv_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc])]
  exact ⟨fun m => sub ⟨_, m, _, hr.2, mul_inv_cancel_right ..⟩, fun m => sub ⟨_, m, _, hr.1, rfl⟩⟩

end

section
variable {T T' H : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group T'] [TopologicalSpace T'] [MeasurableSpace T'] [LG T']
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] {i : T →* H} {i' : T' →* H} {θ : H → H} {δ δ' : H} {S : Set H}

theorem lg_centralizer₃ (γ : H) : LG (ElementCentralizer γ) :=
  have : LocallyCompactSpace (ElementCentralizer γ) := (Set.isClosed_centralizer {γ}).locallyCompactSpace
  have : SecondCountableTopology (ElementCentralizer γ) := IsInducing.subtypeVal.secondCountableTopology
  {}

theorem unimodular_of_comm₂ (c : ∀ a b : T, a * b = b * a) (ν : Measure T) [ν.IsHaarMeasure] : IsTwoSidedHaarMeasure ν :=
  let _ : CommGroup T := { mul_comm := c }
  {}

theorem locallyConstantCompact_indicator₃ (c : IsCompact S) (o : IsOpen S) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (S.indicator 1) :=
  ⟨(LocallyConstant.charFn ℂ ⟨c.isClosed, o⟩).isLocallyConstant, .intro c fun _ h => Set.indicator_of_notMem h _⟩

variable (ν : Measure T) [IsTwoSidedHaarMeasure ν] (μ : Measure H) [IsTwoSidedHaarMeasure μ] (hi : IsClosedEmbedding i) (hθ : Continuous θ) (fix : ∀ t x, (θ (i t * x))⁻¹ * δ * (i t * x) = (θ x)⁻¹ * δ * x)
  (o : IsOpen S)
include hi hθ fix o

theorem orbitalIntegral_indicator_ne_zero (c : IsCompact S) (p : SimpleTraceFormula.IsTwistedConjProperMod i θ δ) (m : (θ 1)⁻¹ * δ * 1 ∈ S) : TwistedOrbitalIntegral₂ i ν μ θ δ (S.indicator 1) ≠ 0 := fun z => by
  obtain ⟨a, b⟩ := SimpleTraceFormula.BruhatQuotientIntegral.exists_bru₂ (ν := ν) hi
  have k : Continuous fun x => S.indicator (1 : H → ℂ) ((θ x)⁻¹ * δ * x) := (locallyConstantCompact_indicator₃ c o).1.continuous.comp (by fun_prop)
  have v : SimpleTraceFormula.Inv i fun x => S.indicator (1 : H → ℂ) ((θ x)⁻¹ * δ * x) := fun t x => congrArg _ (fix t x)
  have := congrFun (SimpleTraceFormula.BruhatQuotientIntegral.eq_zero (μ := μ) hi.continuous b k v (fun x => by by_cases h : (θ x)⁻¹ * δ * x ∈ S <;> simp [h])
    (SimpleTraceFormula.BruhatQuotientIntegral.int_bdd hi.continuous b k.measurable v ⟨1, fun x => by by_cases h : (θ x)⁻¹ * δ * x ∈ S <;> simp [h]⟩ (by simpa using p S c)) z) 1
  exact one_ne_zero ((Set.indicator_of_mem m (1 : H → ℂ)).symm.trans this)

theorem orbitalIntegral_transport {ν' : Measure T'} [IsTwoSidedHaarMeasure ν'] (hi' : IsClosedEmbedding i') {e : T' → T} (he : Measurable e) {r : NNReal} (hr : ν'.map e = r • ν) (k : H)
    (hk : ∀ t, k * i' t = i (e t) * k) (h : ∀ x, (θ x)⁻¹ * δ' * x ∈ S ↔ (θ (k * x))⁻¹ * δ * (k * x) ∈ S) :
    TwistedOrbitalIntegral₂ i ν μ θ δ (S.indicator 1) = TwistedOrbitalIntegral₂ i' ν' μ θ δ' (S.indicator 1) * (r : ℝ) := by
  obtain ⟨a, b⟩ := SimpleTraceFormula.BruhatQuotientIntegral.exists_bru₂ (ν := ν) hi
  obtain ⟨a', b'⟩ := SimpleTraceFormula.BruhatQuotientIntegral.exists_bru₂ (ν := ν') hi'
  let G δ x : ENNReal := S.indicator 1 ((θ x)⁻¹ * δ * x)
  have m δ : Measurable (G δ) := (measurable_one.indicator o.measurableSet).comp (Continuous.measurable (by fun_prop))
  have v : SimpleTraceFormula.Inv i (G δ) := fun t x => congrArg (S.indicator 1) (fix t x)
  have g x : G δ' x = G δ (k * x) := Set.indicator_eq_indicator (h x) rfl
  have I δ (μ : Measure H) : ∫ x, S.indicator (1 : H → ℂ) ((θ x)⁻¹ * δ * x) ∂μ = (∫⁻ x, G δ x ∂μ).toReal := by
    rw [← integral_toReal (m δ).aemeasurable (.of_forall fun x => by by_cases h : (θ x)⁻¹ * δ * x ∈ S <;> simp [G, h]), ← integral_complex_ofReal]
    congr with x; by_cases h : (θ x)⁻¹ * δ * x ∈ S <;> simp [G, h]
  have w := SimpleTraceFormula.BruhatQuotientIntegral.weil (μ := μ) (b := fun x => a (k * x)) hi'.continuous b' (m δ') (fun t x => by rw [g, g, ← mul_assoc, hk, mul_assoc, v])
    (b.1.comp (measurable_const_mul k))
  have u x : ∫⁻ t, a (k * (i' t * x)) ∂ν' = r := by
    simp only [← mul_assoc k, hk, mul_assoc (i _)]
    rw [← lintegral_map (f := fun t => a (i t * (k * x))) (b.1.comp (hi.continuous.measurable.mul_const _)) he, hr, lintegral_smul_measure, b.2]; simp
  simp only [u, lintegral_mul_const _ (m δ')] at w
  rw [TwistedOrbitalIntegral₂, TwistedOrbitalIntegral₂, I, I, SimpleTraceFormula.BruhatQuotientIntegral.lintegral_quotientMeasure_eq_bruhat hi.continuous b (m δ) v, ← lintegral_mul_left_eq_self _ k]
  simp [← g, ← w]

end

theorem nrm_mul {G : Type} [Group G] {θ : G →* G} {δ t : G} (f : θ t = t) (c : Commute δ t) (d) : nrm θ d (δ * t) = t ^ d * nrm θ d δ := by
  induction d with
  | zero => simp [SimpleTraceFormula.Desc.nrm_zero]
  | succ d ih =>
    have : Commute (θ^[d] δ) t := by simpa only [Commute, SemiconjBy, iterate_map_mul, Function.iterate_fixed f] using congrArg θ^[d] c.eq
    rw [SimpleTraceFormula.Desc.nrm_succ, SimpleTraceFormula.Desc.nrm_succ, ih, iterate_map_mul, Function.iterate_fixed f, ← (this.pow_right _).left_comm]; group

open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ} {γ : GLv (Fin n) u}

theorem exists_co {U} (h : U ∈ 𝓝 γ) : ∃ V, IsOpen V ∧ IsCompact V ∧ γ ∈ V ∧ V ⊆ U := by
  have : TotallyDisconnectedSpace (Matrix (Fin n) (Fin n) (Fv F u)) := inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → Fv F u))
  have : TotallyDisconnectedSpace (GLv (Fin n) u) := ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨C, a, b, c⟩ := local_compact_nhds h
  obtain ⟨V, o, m, s⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 a
  exact ⟨V, o.2, c.of_isClosed_subset o.1 s, m, s.trans b⟩

theorem exists_ball (e : SimpleTraceFormula.LocalCyclicExtension u w d) (hn : 0 < n) (hd : 0 < d) (ell : SimpleTraceFormula.Ell γ) {N : GLv (Fin n) u → Prop} (hN : ∀ᶠ t in 𝓝 1, N t) :
    ∃ Ω, IsClopen Ω ∧ e.j n γ ∈ Ω ∧ (∀ x y, x⁻¹ * y * x ∈ Ω ↔ y ∈ Ω) ∧
      ∀ g, e.j n g ∈ Ω → ∃ t c, N t ∧ Commute t γ ∧ g = c⁻¹ * (γ * t ^ d) * c := by
  have : CharZero (Fv F u) := charZero_of_injective_algebraMap (algebraMap F (Fv F u)).injective
  have : Fact (Irreducible γ.val.charpoly) := ⟨ell⟩
  have : NeZero n := ⟨hn.ne'⟩
  have := γ.val.charpoly_monic.finite_adjoinRoot
  have sep := (SimpleTraceFormula.conjugationProperFinitePlace_holds F u n hn).2.2.1
  obtain ⟨φ, r⟩ : ∃ φ : AdjoinRoot γ.val.charpoly →ₐ[Fv F u] _, φ (.root _) = γ.val :=
    ⟨Ideal.Quotient.liftₐ _ (aeval γ.val) fun _ m => aeval_eq_zero_of_dvd_aeval_eq_zero (Ideal.mem_span_singleton.1 m) (aeval_self_charpoly _), aeval_X (R := Fv F u) _⟩
  have o : ∀ᶠ t in 𝓝 1, SimpleTraceFormula.Ell (γ * t ^ d) := Continuous.tendsto' (f := fun t => γ * t ^ d) (by fun_prop) 1 γ (by simp) ((SimpleTraceFormula.SupercuspidalOrbitalVanishing.ell_open hn).mem_nhds ell)
  obtain ⟨ε, e0, h⟩ := root_near φ (sep γ ell) (γ := .root _) (fun z => γ.ne_zero (by rw [← map_zero φ, ← z, r])) (by simp) (m := n + 1) hd (by simp)
    (val_emb.isOpenMap.image_mem_nhds (hN.and o))
  refine ⟨⋂ i : Fin (n + 1), (·.val.charpoly.coeff i) ⁻¹' Metric.ball ((e.j n γ).val.charpoly.coeff i) (ε ^ d),
    isClopen_iInter_of_finite fun i => (IsUltrametricDist.isClopen_ball _ _).preimage (cont_coeff _), Set.mem_iInter.2 fun _ => Metric.mem_ball_self (pow_pos e0 d),
    fun x y => by simp only [Set.mem_iInter, Set.mem_preimage, SimpleTraceFormula.SupercuspidalOrbitalVanishing.charpoly_conj_localGL], fun g m => ?_⟩
  simp only [Set.mem_iInter, Set.mem_preimage, SimpleTraceFormula.Desc.j_val, charpoly_map, coeff_map, mem_ball_iff_norm, ← map_sub, e.nι] at m
  obtain ⟨s, ⟨t, ⟨a, b⟩, f⟩, z⟩ := h g.val.charpoly (by simp) fun i => lt_of_pow_lt_pow_left₀ d e0.le (m i)
  have z := congrArg φ z
  rw [← aeval_algHom_apply, map_mul, map_pow, r, ← f, map_zero] at z
  obtain ⟨c, k⟩ := isConj_iff.1 (SimpleTraceFormula.SupercuspidalOrbitalVanishing.isConj (g' := g) hn (sep _ b) (eq_of_monic_of_dvd_of_natDegree_le (charpoly_monic _) (charpoly_monic _)
    (by rw [SimpleTraceFormula.Desc.charpoly_eq_minpoly_of_separable _ (sep _ b)]; exact minpoly.dvd _ _ z) (by simp)))
  have cm := (Commute.all s (.root _)).map φ
  rw [r, ← f] at cm
  exact ⟨t, c⁻¹, a, cm.units_of_val, by rw [inv_inv, k]⟩

theorem comm (hn : 0 < n) (s : SimpleTraceFormula.Sep γ) {a b} (h : Commute a γ) (k : Commute b γ) : Commute a b :=
  SimpleTraceFormula.SupercuspidalOrbitalVanishing.elementCentralizer_comm_local hn s _ (Subgroup.mem_centralizer_singleton_iff.2 h) _ (Subgroup.mem_centralizer_singleton_iff.2 k)

theorem exists_equiv (hn : 0 < n) (s : SimpleTraceFormula.Sep γ) {g c} (s' : SimpleTraceFormula.Sep (c⁻¹ * g * c)) (h : Commute g γ) : ∃ E : ElementCentralizer (c⁻¹ * g * c) ≃ₜ* ElementCentralizer γ, ∀ t, c * t.1 = E t * c := by
  rw [SimpleTraceFormula.Sep, SimpleTraceFormula.SupercuspidalOrbitalVanishing.charpoly_conj_localGL] at s'
  have k t : t ∈ ElementCentralizer (c⁻¹ * g * c) ↔ c * t * c⁻¹ ∈ ElementCentralizer γ := by
    simp only [Subgroup.mem_centralizer_singleton_iff, ← commute_iff_eq]
    rw [← Commute.conj_iff c, show c * (c⁻¹ * g * c) * c⁻¹ = g by group]
    exact ⟨fun a => comm hn s' a h.symm, fun a => comm hn s a h⟩
  exact ⟨{ ((Homeomorph.mulLeft c).trans (.mulRight c⁻¹)).subtype k with map_mul' := fun a b => Subtype.ext (map_mul (MulAut.conj c) a.1 b.1) },
    fun t => (inv_mul_cancel_right _ c).symm⟩

end ArtinSoluble.X.CyclicBaseChange₂.OrbitalIntegralTransport
