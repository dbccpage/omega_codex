import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.RegularFunctionSize
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.GenericEvaluation
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.PowerBasisCoordinates
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.IntegrallyClosed

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

@[reducible] def polAlg {S : Subring (BaseFunction Φ)} (hS : Pol Φ K ≤ S) : Algebra (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S :=
  ((pol Φ K).codRestrict S fun P => hS (pol_range (Φ := Φ) (K := K) ▸ ⟨P, rfl⟩)).toAlgebra

def PolynomialFunctionHom (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* Pol Φ K :=
  (pol Φ K).codRestrict (Pol Φ K) fun P => pol_range (Φ := Φ) (K := K) ▸ ⟨P, rfl⟩

theorem polynomialFunctionHom_surjective : Function.Surjective (PolynomialFunctionHom Φ K) := by
  rintro ⟨f, hf⟩
  rw [← pol_range (Φ := Φ) (K := K)] at hf
  obtain ⟨P, rfl⟩ := hf
  exact ⟨P, rfl⟩

theorem polynomial_eval_in_functionSubring {S : Subring (BaseFunction Φ)} (hS : Pol Φ K ≤ S) (x : S) (P : Polynomial (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1))) :
    letI := polAlg hS; (Polynomial.aeval x P).1 = Polynomial.aeval x.1 (P.map (PolynomialFunctionHom Φ K)) := by
  letI := polAlg hS
  have e : (algebraMap (Pol Φ K) (BaseFunction Φ)).comp (PolynomialFunctionHom Φ K) = S.subtype.comp (algebraMap _ S) :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, e]
  exact Polynomial.hom_eval₂ P (algebraMap _ S) S.subtype x

theorem exists_polynomial_eq_denominator (h : Std Φ K l) : ∃ D' : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1), pol Φ K (Φ.b * D') = bd Φ ∧
    (Φ.b * D' : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) ≠ 0 := by
  obtain ⟨D', hD', -⟩ := bd_pol h
  refine ⟨D', hD', fun h0 => ?_⟩
  have hT : Nonempty Φ.T := by
    by_contra hT
    haveI : IsEmpty Φ.T := not_nonempty_iff.mp hT
    exact one_ne_zero (pol_inj h.fam (Subsingleton.elim (pol Φ K 1) (pol Φ K 0)))
  obtain ⟨τ⟩ := hT
  apply bd_ne h.fam τ
  rw [← hD', h0, map_zero]
  rfl

theorem polynomialAlgebra_faithful (h : Φ.Fam l) {S : Subring (BaseFunction Φ)} (hS : Pol Φ K ≤ S) :
    letI := polAlg hS; FaithfulSMul (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S := by
  letI := polAlg hS
  exact (faithfulSMul_iff_algebraMap_injective _ _).mpr fun P Q hPQ => pol_inj h (congrArg Subtype.val hPQ)

theorem polAlg_int {S : Subring (BaseFunction Φ)} (hS : Pol Φ K ≤ S) (f : S) :
    letI := polAlg hS; IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) f ↔ IsIntegral (Pol Φ K) f.1 := by
  letI := polAlg hS
  constructor
  · rintro ⟨P, hP, h0⟩
    refine ⟨P.map (PolynomialFunctionHom Φ K), hP.map _, ?_⟩
    have := polynomial_eval_in_functionSubring hS f P
    rw [Polynomial.aeval_def, Polynomial.aeval_def, h0] at this
    exact this.symm
  · rintro ⟨Q, hQ, h0⟩
    obtain ⟨P, hPQ, -, hP⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective _ polynomialFunctionHom_surjective Q)) hQ
    refine ⟨P, hP, Subtype.ext ?_⟩
    have := polynomial_eval_in_functionSubring hS f P
    rw [Polynomial.aeval_def, Polynomial.aeval_def, hPQ, h0] at this
    exact this

theorem polAlg_alg (h : Std Φ K l) {S : Subring (BaseFunction Φ)} (hS : Pol Φ K ≤ S) (hi : ∀ f ∈ S, IsIntegral (RegK Φ K) f) :
    letI := polAlg hS; Algebra.IsAlgebraic (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) S := by
  letI := polAlg hS
  obtain ⟨D', hD', hD0⟩ := exists_polynomial_eq_denominator h
  refine ⟨fun f => ?_⟩
  obtain ⟨s, hs⟩ := int_clear h (hi f.1 f.2)
  have e : ((((Φ.b * D' : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) ^ s) • f : S) : BaseFunction Φ) = bd Φ ^ s * f.1 := by
    rw [Algebra.smul_def, Subring.coe_mul]
    show pol Φ K _ * f.1 = _
    rw [map_pow, hD']
  have key : IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (((Φ.b * D' : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) ^ s) • f) :=
    (polAlg_int hS _).2 (by rw [e]; exact hs)
  exact IsAlgebraic.of_smul_isIntegral (fun hn => pow_ne_zero s hD0 hn.eq_zero) key

theorem reg_prim (h : Std Φ K l) : letI := polAlg (pol_le (Φ := Φ) (K := K)); ∃ (k C : ℕ) (θ W : RegK Φ K),
    (θ.1 = fun τ : Φ.T => Φ.b ^ k * Φ.a τ) ∧ IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ ∧ IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) W ∧
    (W * Polynomial.aeval θ (minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ).derivative).1 = bd Φ ^ C ∧
    ∀ f : RegK Φ K, ∃ r : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1), r ≠ 0 ∧ r • f ∈ Algebra.adjoin (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) {θ} := by
  letI := polAlg (pol_le (Φ := Φ) (K := K))
  haveI : IsDomain (RegK Φ K) := isDomain_of_le_analyticSubring h.fam (regularSubring_le_analyticSubring h.fam)
  haveI : FaithfulSMul (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K) := polynomialAlgebra_faithful h.fam pol_le
  haveI : Module.IsTorsionFree (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K) :=
    Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  haveI : FiniteDimensional ℚ K := h.fin
  haveI : IsIntegrallyClosed (IntegersAwayFrom₂ K 1) := isIntegrallyClosed_integersAwayFrom_one
  haveI : IsIntegrallyClosed (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) := mv_closed _ n
  obtain ⟨k, C, A, w, hA, hA0, hw⟩ := a_root h
  obtain ⟨D', hD', hD0⟩ := exists_polynomial_eq_denominator h
  have ha : (fun τ : Φ.T => Φ.a τ) ∈ RegK Φ K := Subring.subset_closure (Or.inr (Set.mem_insert _ _))
  have hθe : (fun τ : Φ.T => Φ.b ^ k * Φ.a τ) = (Φ.b : BaseFunction Φ) ^ k * fun τ : Φ.T => Φ.a τ := by
    funext τ; simp
  have hθm : (fun τ : Φ.T => Φ.b ^ k * Φ.a τ) ∈ RegK Φ K := by
    rw [hθe]; exact (RegK Φ K).mul_mem ((RegK Φ K).pow_mem (natCast_mem (RegK Φ K) _) _) ha
  let θ : RegK Φ K := ⟨_, hθm⟩
  have ev := polynomial_eval_in_functionSubring pol_le θ
  obtain ⟨At, hAt, -, hAtm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective _ polynomialFunctionHom_surjective A)) hA
  obtain ⟨wt, hwt⟩ := Polynomial.map_surjective _ polynomialFunctionHom_surjective w
  have hθi : IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ :=
    (polAlg_int pol_le θ).2 ⟨A, hA, by rw [← Polynomial.aeval_def]; exact hA0⟩
  have hAt0 : Polynomial.aeval θ At = 0 := Subtype.ext (by rw [ev, hAt]; exact hA0)
  obtain ⟨A₂, hA₂⟩ := minpoly.isIntegrallyClosed_dvd hθi hAt0
  have hW : Polynomial.aeval θ (wt * A₂) * Polynomial.aeval θ (minpoly (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) θ).derivative =
      Polynomial.aeval θ (wt * At.derivative) := by
    rw [hA₂, Polynomial.derivative_mul]
    simp only [map_mul, map_add, minpoly.aeval, zero_mul, add_zero]
    ring
  have hfin : (Polynomial.aeval θ (wt * At.derivative)).1 = bd Φ ^ C := by
    rw [ev, Polynomial.map_mul, ← Polynomial.derivative_map, hAt, hwt]; exact hw
  refine ⟨k, C, θ, Polynomial.aeval θ (wt * A₂), rfl, hθi, ?_, by rw [hW]; exact hfin, ?_⟩
  · have hc := Polynomial.aeval_algHom_apply (integralClosure (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K)).val
      (⟨θ, (mem_integralClosure_iff _ _).2 hθi⟩ : integralClosure (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K)) (wt * A₂)
    have hv : (integralClosure (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K)).val ⟨θ, (mem_integralClosure_iff _ _).2 hθi⟩ = θ := rfl
    rw [hv] at hc
    rw [hc]
    exact (mem_integralClosure_iff _ _).1 (Polynomial.aeval (⟨θ, (mem_integralClosure_iff _ _).2 hθi⟩ :
      integralClosure (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (RegK Φ K)) (wt * A₂)).2
  · intro f
    obtain ⟨s, Q, hQ⟩ := reg_clear h k f.2
    obtain ⟨Qt, hQt⟩ := Polynomial.map_surjective _ polynomialFunctionHom_surjective Q
    refine ⟨(Φ.b * D') ^ s, pow_ne_zero _ hD0, ?_⟩
    have hfQ : ((Φ.b * D' : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) ^ s) • f = Polynomial.aeval θ Qt := by
      apply Subtype.ext
      rw [ev, hQt, Algebra.smul_def, Subring.coe_mul]
      show pol Φ K _ * f.1 = _
      rw [map_pow, hD']
      exact hQ
    rw [hfQ]
    exact Polynomial.aeval_mem_adjoin_singleton _ _

end MumfordTateTateForms.LG
