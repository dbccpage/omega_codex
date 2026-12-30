import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.HeatEquation
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ThetaRecurrenceStatements
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.Immersion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
open Filter Topology Matrix MvPowerSeries ProP.Family Two.Comparison
open ProP.Count (Mat)
open MumfordTateTateForms (tc partialDerivAt)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ}

namespace Flow

variable {σ J : Type} [Fintype σ] [DecidableEq σ] {C M M' : ℝ} {l : List σ} {f f' : (σ → ℂ) → ℂ}

theorem analyticAt_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : E → (σ → ℂ) → ℂ} {e : E}
    (h : AnalyticAt ℂ (fun x : E × _ => H x.1 x.2) (e, 0)) (d) :
    AnalyticAt ℂ (fun e => coeff d (tc (H e))) e := by
  have joint (l : List σ) : AnalyticAt ℂ (fun x : E × _ => l.foldr partialDerivAt (H x.1) x.2) (e, 0) := by
    induction l with
    | nil => exact h
    | cons k l ih =>
      refine (((ContinuousLinearMap.apply ℂ ℂ ((0, Pi.single k 1) : E × (σ → ℂ))).analyticAt _).comp
        ih.fderiv).congr (ih.eventually_analyticAt.mono fun x hx => ?_)
      exact congr($((hx.differentiableAt.hasFDerivAt.comp x.2
        (hasFDerivAt_prodMk_right (𝕜 := ℂ) x.1 x.2)).fderiv.symm) (Pi.single k 1))
  exact (joint _).curry_left.div_const

variable (ι) in
def DerivativeLE (l : List σ) (M : ℝ) (f : (σ → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ‖ι (l.foldr partialDerivAt f 0)‖ ≤ M

namespace DerivativeLE

theorem mono (h : DerivativeLE ι l M f) (le : M ≤ M') : DerivativeLE ι l M' f := ⟨h.1, h.2.trans le⟩

theorem nonneg (h : DerivativeLE ι l M f) : 0 ≤ M := (norm_nonneg _).trans h.2

theorem add (h : DerivativeLE ι l M f) (h' : DerivativeLE ι l M' f') :
    DerivativeLE ι l (M + M') fun s => f s + f' s :=
  ⟨h.1.add h'.1, by rw [MumfordTateTateForms.foldr_partialDeriv_add f f' l ⟨h.1, h'.1⟩, map_add]; exact norm_add_le_of_le h.2 h'.2⟩

theorem const_mul (h : DerivativeLE ι l M f) {c : ℂ} (hc : ‖ι c‖ ≤ M') :
    DerivativeLE ι l (M' * M) fun s => c * f s :=
  ⟨analyticAt_const.mul h.1, by rw [MumfordTateTateForms.foldr_partialDeriv_const_mul, map_mul]; exact norm_mul_le_of_le hc h.2⟩

end DerivativeLE

variable (ι σ J C) in
def boundedOperators : Subalgebra ℂ (Module.End ℂ (MvPowerSeries J ℂ)) where
  carrier := {Δ | ∃ K : ℝ, ∀ (l : List σ) M (F : (σ → ℂ) → MvPowerSeries J ℂ),
    (∀ d, DerivativeLE ι l (M * C ^ d.degree) fun s => coeff d (F s)) →
      ∀ d, DerivativeLE ι l (K * M * C ^ d.degree) fun s => coeff d (Δ (F s))}
  mul_mem' := fun ⟨K, h⟩ ⟨K', h'⟩ => ⟨K * K', fun l M F b d => (h l _ _ (h' l M F b) d).mono (by grind)⟩
  add_mem' := fun ⟨K, h⟩ ⟨K', h'⟩ =>
    ⟨K + K', fun l M F b d => ((h l M F b d).add (h' l M F b d)).mono (by grind)⟩
  algebraMap_mem' c := ⟨‖ι c‖, fun _ _ _ b d => ((b d).const_mul (c := c) le_rfl).mono (by grind)⟩

theorem weyl_mem [Fintype J] (hC : 0 < C) (E : Matrix J J ℂ) (j : J) :
    weyl E j ∈ boundedOperators ι σ J C := by
  refine (boundedOperators ι σ J C).add_mem ⟨C, fun l M F b d => ?_⟩ ?_
  · have := (b (d + Finsupp.single j 1)).const_mul (c := (d j + 1 : ℕ))
      (M' := 1) (by rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one ..)
    convert this using 1
    · rw [map_add, Finsupp.degree_single]
      ring
    · simp [coeff_pderiv, mul_comm]
  change Algebra.lmul ℂ _ (act E X j) ∈ _
  simp only [act_apply, map_sum, _root_.map_smul]
  refine sum_mem fun k _ => (boundedOperators ι σ J C).smul_mem ⟨C⁻¹, fun l M F b d => ?_⟩ _
  change DerivativeLE ι l _ fun s => coeff d (monomial (Finsupp.single k 1) 1 * F s)
  simp only [coeff_monomial_mul, one_mul]
  split_ifs with h
  · obtain ⟨d, rfl⟩ := exists_add_of_le h
    exact (b _).mono (le_of_eq (by simp [pow_add]; field_simp))
  · simpa [mul_assoc] using (b d).const_mul (c := 0) (M' := C⁻¹) (by simpa using hC.le)

theorem heatOperator_mem (hC : 0 < C) (S : Mat g ℂ) : heatOperator S ∈ boundedOperators ι σ _ C :=
  sum_mem fun _ _ => sum_mem fun _ _ => Subalgebra.smul_mem _ (mul_mem (weyl_mem hC ..) (weyl_mem hC ..)) _

variable (h : IsPeriodMatrix Ω) (L : (σ → ℂ) →ₗ[ℂ] Mat g ℂ)
include h

omit [DecidableEq σ] in
theorem analyticAt_thetaJet (N m β d) :
    AnalyticAt ℂ (fun s => coeff d (thetaJet (Ω + L s) 1 N m β)) 0 := by
  simp only [thetaJet_one]
  exact analyticAt_coeff (analyticAt_thetaGerm (by simpa) (fun i j => analyticAt_const.add
    (((entryLinearMap ℂ ℂ i j ∘ₗ L).toContinuousLinearMap.analyticAt _).comp analyticAt_fst))
      analyticAt_snd N m β) d

theorem partialDeriv_thetaJet_eq_heatOperator (symm : ∀ s, (L s).IsSymm) (k N m β d) :
    partialDerivAt k (fun s => coeff d (thetaJet (Ω + L s) 1 N m β)) =ᶠ[𝓝 0]
      fun s => coeff d (heatOperator (L (Pi.single k 1)) (thetaJet (Ω + L s) 1 N m β)) := by
  filter_upwards [(analyticAt_thetaJet h L N m β d).eventually_analyticAt,
    ((L.continuous_on_pi.const_add Ω).tendsto' 0 Ω (by simp)).eventually (MumfordTateTateForms.LG.LevelRing.B.sieg_near h)]
    with s analytic period
  rw [partialDerivAt, ← analytic.differentiableAt.lineDeriv_eq_fderiv, lineDeriv]
  simpa [add_assoc] using iteratedDeriv_thetaJet (period (h.1.add (symm s))) (L (Pi.single k 1)) N m β d 1

theorem exists_coeff_thetaJet_le (bounded : JetsAreBounded ι) (hg : 0 < g) (symm : ∀ s, (L s).IsSymm) :
    ∃ K : ℝ, ∀ β d, ∃ M : ℝ, ∀ e,
      ‖ι (coeff e (tc fun s => coeff d (thetaJet (Ω + L s) 1 1 0 β)))‖ ≤ M * K ^ e.degree := by
  obtain ⟨C, hC, b⟩ : ∃ C > (0 : ℝ), ∀ β d, ‖ι (coeff d (thetaJet Ω 1 1 0 β))‖ ≤ C ^ (d.degree + 1) := by
    obtain ⟨C, b⟩ := bounded g Ω hg h
    refine ⟨|C| + 1, by positivity, fun β d => (b 1 odd_one 0 β d).trans ((le_abs_self _).trans ?_)⟩
    rw [abs_pow]
    gcongr
    simp
  choose A hA using fun k => heatOperator_mem (ι := ι) (σ := σ) hC (L (Pi.single k 1))
  obtain ⟨K, hK⟩ := Finite.exists_le A
  have key (β) (l : List σ) : ∀ d, DerivativeLE ι l (K ^ l.length * C * C ^ d.degree)
      fun s => coeff d (thetaJet (Ω + L s) 1 1 0 β) := by
    induction l using List.reverseRecOn with
    | nil => exact fun d => ⟨analyticAt_thetaJet h .., by simpa [pow_succ'] using b β d⟩
    | append_singleton l k ih =>
      refine fun d => ⟨(ih d).1, ?_⟩
      rw [List.foldr_concat, (MumfordTateTateForms.foldr_partialDeriv_eventuallyEq (partialDeriv_thetaJet_eq_heatOperator h L symm k 1 0 β d) l).eq_of_nhds]
      refine (hA k l _ _ ih d).2.trans ?_
      simpa [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_right (hK k) (ih d).nonneg
  refine ⟨2 * K, fun β d => ⟨C * C ^ d.degree, fun e => ?_⟩⟩
  have legendre : ‖ι (∏ k, ((e k).factorial : ℂ))⁻¹‖ ≤ 2 ^ e.degree := by
    rw [← Finset.prod_inv_distrib, map_prod, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    gcongr with k
    simpa using norm_factorial_inv_le_prime_pow (K := ℂ_[2]) 2 (e k)
  rw [MumfordTateTateForms.coeff_taylorSeries_apply, div_eq_mul_inv, map_mul]
  refine (norm_mul_le_of_le (key β _ d).2 legendre).trans_eq ?_
  rw [Multiset.length_toList, show e.toMultiset.card = e.degree from Finsupp.card_toMultiset e]
  ring

end Flow

theorem jetsConverge_of (bounded : JetsAreBounded ι) : Hecke.JetsConverge ι := by
  intro g Ω hg h
  let L : (Fin g × Fin g → ℂ) →ₗ[ℂ] Mat g ℂ :=
    { toFun S := (2⁻¹ : ℂ) • (of S.curry + (of S.curry)ᵀ)
      map_add' _ _ := by ext; simp; ring
      map_smul' _ _ := by ext; simp; ring }
  have form (S) (x : Fin g → ℂ) : x ⬝ᵥ (Ω + L S) *ᵥ x = x ⬝ᵥ (Ω + of S.curry) *ᵥ x := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      mulVec_transpose, dotProduct_comm x (x ᵥ* _), ← dotProduct_mulVec, smul_eq_mul]
    ring
  have theta (S) : complexTheta (Ω + L S) = complexTheta (Ω + of S.curry) := by
    ext x
    simp only [complexTheta, form]
  simpa only [thetaJet, thetaGerm, theta] using
    Flow.exists_coeff_thetaJet_le h L bounded hg fun S => (isSymm_add_transpose_self _).smul _

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
