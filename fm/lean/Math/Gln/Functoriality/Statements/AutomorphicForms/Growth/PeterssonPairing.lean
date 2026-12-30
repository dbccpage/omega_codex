import Gln.Functoriality.Statements.AutomorphicForms.Growth.OneParameterSubgroups
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.Pair
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open RamanujanSelberg.SquareIntegrableTranslateSpan
structure Bd (φ ψ : GK K n → ℂ) : Prop where
  c1 : Continuous φ
  c2 : Continuous ψ
  bd : ∀ Ω, IsCompact Ω → ∃ C, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ g, ‖φ (g * x) * ψ (g * y)‖ ≤ C
variable {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))} {φ ψ : GK K n → ℂ}
theorem petersson_eq_integral (a b : GK K n → ℂ) : ipK μ D a b = ∫ g, a g * conj (b g) ∂(nu μ D) := (int_nu (fun g => a g * conj (b g))).symm
theorem Bd.symm (h : Bd φ ψ) : Bd ψ φ := ⟨h.c2, h.c1, fun Ω c => by
  obtain ⟨C, hC⟩ := h.bd Ω c
  exact ⟨C, fun x hx y hy g => by rw [mul_comm]; exact hC y hy x hx g⟩⟩
theorem nrm_conj (a b : ℂ) : ‖a * conj b‖ = ‖a * b‖ := by simp
theorem Bd.cont (h : Bd φ ψ) (x y) : Continuous fun g => φ (g * x) * conj (ψ (g * y)) :=
  (h.c1.comp (continuous_id.mul continuous_const)).mul
    (continuous_conj.comp (h.c2.comp (continuous_id.mul continuous_const)))
theorem petersson_eq_conj_swap (a b : GK K n → ℂ) : ipK μ D a b = conj (ipK μ D b a) := by
  rw [ipK, ipK, ← integral_conj]
  simp [mul_comm]
variable [μ.IsHaarMeasure]
theorem Bd.int (h : Bd φ ψ) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (x y) :
    Integrable (fun g => φ (g * x) * conj (ψ (g * y))) (nu μ D) := by
  have := fin_nu hD
  obtain ⟨C, hC⟩ := h.bd {x, y} (Set.toFinite _).isCompact
  exact Integrable.of_bound (h.cont x y).aestronglyMeasurable C
    (.of_forall fun g => (nrm_conj _ _).trans_le (hC x (by simp) y (by simp) g))
theorem Bd.int1 (h : Bd φ ψ) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) : Integrable (fun g => φ g * conj (ψ g)) (nu μ D) := by
  simpa using h.int hD 1 1
theorem petersson_rightTranslate (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (i1 : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g) (i2 : ∀ γ g, ψ (rationalToAdelicGL₄ K _ γ * g) = ψ g)
    (hA : SameSplitCentreAction φ ψ) (x) : ipK μ D (rt x φ) (rt x ψ) = ipK μ D φ ψ := by
  have := WhittakerFunctionals.right_of_lattice μ hD (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D inferInstance hD).1
  obtain ⟨s, s0, c1, c2⟩ := hA
  rw [ipK, ipK, ← SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right (Γ := Γ1 K (Fin n)) hD (f := fun y => φ y.1 * conj (ψ y.1)) (fun γ hγ g => by
    obtain ⟨c, e⟩ := mem_Γ1.1 hγ
    show φ (γ.1 * g.1) * conj (ψ (γ.1 * g.1)) = _
    rw [← e, i1, i2]) (pj x)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e : Complex.exp (s * tG x) * conj (Complex.exp (s * tG x)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq]
    simp [Complex.norm_exp, s0]
  simp only [rt]
  rw [c1.eq (Submodule.mem_span_singleton_self φ), c2.eq (Submodule.mem_span_singleton_self ψ) (y.1 * x), logNormDet_mul, tG_eq_zero_of_mem_G1,
    zero_add, normOneProj_mul, normOneProj_coe, map_mul, mul_mul_mul_comm, e, one_mul]
theorem skew (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) {y : ℝ → GK K n} (f : Flow y) {φ' ψ' : GK K n → ℂ}
    (d1 : ∀ g s, HasDerivAt (fun t => φ (g * y t)) (φ' (g * y s)) s)
    (d2 : ∀ g s, HasDerivAt (fun t => ψ (g * y t)) (ψ' (g * y s)) s) (b0 : Bd φ ψ) (b1 : Bd φ' ψ) (b2 : Bd φ ψ')
    (iv : ∀ x, ipK μ D (rt x φ) (rt x ψ) = ipK μ D φ ψ) : ipK μ D φ' ψ + ipK μ D φ ψ' = 0 := by
  have := fin_nu hD
  have cO : IsCompact (y '' Metric.closedBall 0 1) := (isCompact_closedBall 0 1).image f.cont
  obtain ⟨C1, h1⟩ := b1.bd _ cO
  obtain ⟨C2, h2⟩ := b2.bd _ cO
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := nu μ D) (x₀ := (0 : ℝ)) (s := Metric.closedBall 0 1)
    (F := fun t g => φ (g * y t) * conj (ψ (g * y t)))
    (F' := fun t g => φ' (g * y t) * conj (ψ (g * y t)) + φ (g * y t) * conj (ψ' (g * y t))) (bound := fun _ => C1 + C2)
    (Metric.closedBall_mem_nhds 0 one_pos) (.of_forall fun t => (b0.cont _ _).aestronglyMeasurable) (b0.int hD _ _)
    ((b1.cont _ _).add (b2.cont _ _)).aestronglyMeasurable
    (.of_forall fun g t ht => (norm_add_le _ _).trans (add_le_add
      ((nrm_conj _ _).trans_le (h1 _ ⟨t, ht, rfl⟩ _ ⟨t, ht, rfl⟩ g))
      ((nrm_conj _ _).trans_le (h2 _ ⟨t, ht, rfl⟩ _ ⟨t, ht, rfl⟩ g))))
    (integrable_const _) (.of_forall fun g t ht => (d1 g t).mul (d2 g t).star)).2
  have e : (fun t => ∫ g, φ (g * y t) * conj (ψ (g * y t)) ∂(nu μ D)) = fun _ => ipK μ D φ ψ := funext fun t => by
    rw [← iv (y t), petersson_eq_integral]; rfl
  rw [e] at d
  have z := d.unique (hasDerivAt_const _ _)
  simp only [f.zero, mul_one] at z
  rw [petersson_eq_integral, petersson_eq_integral, ← integral_add (b1.int1 hD) (b2.int1 hD), z]
set_option synthInstance.maxHeartbeats 400000 in
theorem petersson_integral_fubini (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) (h : Bd φ ψ) {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z) [SFinite ν] {α : Z → ℂ} {p : Z → GK K n} {C : Set Z}
    (hα : Integrable α ν) (hp : Continuous p) (hC : IsCompact C) (h0 : ∀ z ∉ C, α z = 0) :
    ipK μ D (fun g => ∫ z, α z * φ (g * p z) ∂ν) ψ = ∫ z, α z * ipK μ D (rt (p z) φ) ψ ∂ν := by
  have := fin_nu hD
  obtain ⟨B, hB⟩ := h.bd _ ((hC.image hp).insert 1)
  have i1 : Integrable (fun q : Z × GK K n => ‖α q.1‖ * B) (ν.prod (nu μ D)) :=
    hα.norm.mul_prod (g := fun _ => B) (integrable_const _)
  have m1 : AEStronglyMeasurable (fun q : Z × GK K n => φ (q.2 * p q.1) * conj (ψ q.2)) (ν.prod (nu μ D)) :=
    ((h.c1.comp (continuous_snd.mul (hp.comp continuous_fst))).mul
      (continuous_conj.comp (h.c2.comp continuous_snd))).aestronglyMeasurable
  have i2 : Integrable (fun q : Z × GK K n => α q.1 * (φ (q.2 * p q.1) * conj (ψ q.2))) (ν.prod (nu μ D)) :=
    i1.mono' (hα.1.comp_fst.mul m1) (.of_forall fun q => by
      by_cases hq : q.1 ∈ C
      · rw [norm_mul, nrm_conj]
        have := hB _ (.inr ⟨_, hq, rfl⟩) 1 (.inl rfl) q.2
        rw [mul_one] at this
        gcongr
      · simp [h0 _ hq])
  have e := integral_integral_swap (f := fun z g => α z * (φ (g * p z) * conj (ψ g))) i2
  simp only [petersson_eq_integral, rt, ← integral_const_mul, ← integral_mul_const, mul_assoc]
  exact e.symm
end AutomorphicRepComparison.Pair
namespace AutomorphicRepComparison
open AutomorphicRepComparison.Pair AutomorphicRepresentationsGL
theorem pair : Pair := by
  intro mg K _ _ n hn μ D ⟨hμ, hD⟩ φ ψ c1 c2 hA
  have bd : ∀ {a b : Fa K n}, IsModerateCuspFunction a → RankinSelbergTheory.IsSmoothBoundedCuspidal b → Bd a b := fun a b => ⟨a.cont, b.cont, mg K n hn _ _ a b⟩
  have iv := petersson_rightTranslate hD c1.inv c2.inv hA
  have sk : ∀ {𝕜 : Type} [RCLike 𝕜] (j : RamanujanSelberg.GLFin n 𝕜 →* RamanujanSelberg.GK K n), (∀ X, Flow fun t => j (matrixExpGL X t)) → ∀ X, RankinSelbergTheory.Sm φ →
      IsModerateCuspFunction (lieDerivativeAlong j X φ) → RankinSelbergTheory.IsSmoothBoundedCuspidal (lieDerivativeAlong j X ψ) → RamanujanSelberg.ipK μ D (lieDerivativeAlong j X φ) ψ + RamanujanSelberg.ipK μ D φ (lieDerivativeAlong j X ψ) = 0 :=
    fun j f X s a b => skew hD (f X) ((f X).der s) ((f X).der c2.sm) (bd c1 c2) (bd a c2) (bd c1 b) iv
  refine ⟨?_, iv, ⟨fun w => sk _ (flow_all.1 w), fun w => ⟨sk _ (flow_all.2 w).1, sk _ (flow_all.2 w).2⟩⟩, ?_⟩
  · exact LocalHarmonicAnalysis.NumberFieldFlath.me.integrable_map_iff.1 ((bd c1 c2).int1 hD)
  · intro Z _ _ _ _ ν _ α p C hα hp hC h0
    refine ⟨petersson_integral_fubini hD (bd c1 c2) ν hα hp hC h0, ?_⟩
    rw [petersson_eq_conj_swap, petersson_integral_fubini hD (bd c1 c2).symm ν hα hp hC h0, ← integral_conj]
    simp only [map_mul, ← petersson_eq_conj_swap]
end AutomorphicRepComparison
