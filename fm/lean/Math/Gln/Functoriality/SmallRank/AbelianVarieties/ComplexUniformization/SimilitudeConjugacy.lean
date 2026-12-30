import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
noncomputable section
namespace UnitaryShimuraModels
namespace UniformisationClosure
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k}

theorem sim_quot {β : B} {x y : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν₁ ν₂ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (hx : UnitarySimilitudeShimura.Sim C β x ν₁)
    (hy : UnitarySimilitudeShimura.Sim C β y ν₂) : UnitarySimilitudeShimura.Sim C 1 (x⁻¹ * y) (ν₂ * ν₁⁻¹) := by
  unfold UnitarySimilitudeShimura.Sim at *
  set d := dag B (adc C) with hd
  set b : Ad k ⊗[k] B := 1 ⊗ₜ[k] β with hb
  set X := x.val with hX
  set X' := (x⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val with hX'
  set Y := y.val with hY
  set n₁ : Ad k ⊗[k] B := ((ν₁ : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1 with hn₁
  set n₁' : Ad k ⊗[k] B := (((ν₁⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1 with hn₁'
  set n₂ : Ad k ⊗[k] B := ((ν₂ : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1 with hn₂
  have h1 : d X' * d X = 1 := by
    rw [hd, ← adjointInvolution_mul, hX, hX', Units.mul_inv, dagger_one]
  have h2 : X * X' = 1 := Units.mul_inv x
  have hnn : n₁' * n₁ = 1 := by
    rw [hn₁, hn₁', Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, Units.inv_mul]
    simp [Algebra.TensorProduct.one_def]
  have hc : ∀ z, n₁' * z = z * n₁' := UnitarySimilitudeShimura.cen _
  have h3 : b = d X' * n₁ * X' := by
    rw [← hx]
    calc b = (d X' * d X) * b * (X * X') := by rw [h1, h2, one_mul, mul_one]
      _ = _ := by noncomm_ring
  have h4 : d X' * X' = n₁' * b := by
    have e : n₁' * (d X' * n₁ * X') = d X' * (n₁' * n₁) * X' := by
      rw [← mul_assoc, ← mul_assoc, hc (d X'), mul_assoc (d X') n₁' n₁]
    calc d X' * X' = n₁' * (d X' * n₁ * X') := by rw [e, hnn, mul_one]
      _ = n₁' * b := by rw [← h3]
  have hval : ((x⁻¹ * y : UnitaryTraceComparison.FiniteAdelicUnits k B)).val = X' * Y := rfl
  rw [hval, adjointInvolution_mul, ← Algebra.TensorProduct.one_def, mul_one]
  calc d Y * d X' * (X' * Y) = d Y * (d X' * X') * Y := by noncomm_ring
    _ = d Y * (n₁' * b) * Y := by rw [h4]
    _ = n₁' * (d Y * b * Y) := by
      rw [← mul_assoc (d Y), ← hc (d Y)]; simp only [mul_assoc]
    _ = _ := by
      rw [hy, hn₁', hn₂, Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, mul_comm]
      simp

def qa (q : ℚ) (hq : q ≠ 0) : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ where
  val := ⟨algebraMap k (Ad k) (q : k), Subring.le_topologicalClosure _ ⟨q, by simp⟩⟩
  inv := ⟨algebraMap k (Ad k) (q⁻¹ : ℚ), Subring.le_topologicalClosure _ ⟨q⁻¹, by simp⟩⟩
  val_inv := by
    apply Subtype.ext
    simp [← map_mul, mul_inv_cancel₀ (show (q : k) ≠ 0 by exact_mod_cast hq)]
  inv_val := by
    apply Subtype.ext
    simp [← map_mul, inv_mul_cancel₀ (show (q : k) ≠ 0 by exact_mod_cast hq)]

omit [IsCMField k] [StarRing B] [StarModule k B] in
theorem rationalUnit_val (γ : Bˣ) : (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 ⊗ₜ[k] (γ : B) := rfl

theorem sim_hom {β : B} {γ : Bˣ} {c : ℚ} {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (hc : c ≠ 0)
    (hβ : β = algebraMap k B c * (star (γ : B) * β * γ)) (hx : UnitarySimilitudeShimura.Sim C β x ν) :
    UnitarySimilitudeShimura.Sim C β (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x) (qa c⁻¹ (inv_ne_zero hc) * ν) := by
  unfold UnitarySimilitudeShimura.Sim at *
  have hck : (c : k) ≠ 0 := by exact_mod_cast hc
  have h1 : star (γ : B) * β * γ = algebraMap k B ((c⁻¹ : ℚ) : k) * β := by
    conv_rhs => rw [hβ]
    rw [← mul_assoc, ← map_mul]
    simp [inv_mul_cancel₀ hck]
  have h2 : dag B (adc C) (1 ⊗ₜ[k] (γ : B)) * (1 ⊗ₜ[k] β) * (1 ⊗ₜ[k] (γ : B)) =
      ((((qa (k := k) c⁻¹ (inv_ne_zero hc)) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) * (1 ⊗ₜ[k] β) := by
    have e : ∀ a : k, (1 : Ad k) ⊗ₜ[k] (algebraMap k B a * β) = (algebraMap k (Ad k) a) ⊗ₜ[k] β := by
      intro a
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        TensorProduct.smul_tmul]
    rw [dagger_tmul₂, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, h1, map_one, one_mul, one_mul, mul_one, one_mul, e]
    rfl
  rw [Units.val_mul, rationalUnit_val, adjointInvolution_mul]
  calc _ = dag B (adc C) x.val * (dag B (adc C) (1 ⊗ₜ[k] (γ : B)) * (1 ⊗ₜ[k] β) * (1 ⊗ₜ[k] (γ : B))) * x.val := by
        noncomm_ring
    _ = _ := by
      have e : ∀ (z z' : Ad k ⊗[k] B), (∀ w, z * w = w * z) →
          dag B (adc C) x.val * (z * z') * x.val = z * (dag B (adc C) x.val * z' * x.val) := by
        intro z z' hz
        rw [← mul_assoc, ← hz]; simp only [mul_assoc]
      rw [h2, e _ _ (UnitarySimilitudeShimura.cen _), hx, Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul,
        ← Units.val_mul, mul_one]

omit [IsCMField k] [StarRing B] [StarModule k B] in
theorem minpoly_conj [FiniteDimensional k B] {γ γ' : Bˣ} {x x' δ : UnitaryTraceComparison.FiniteAdelicUnits k B} (h : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x = x * δ)
    (h' : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ' * x' = x' * δ) : minpoly k (γ' : B) = minpoly k (γ : B) := by
  let g : UnitaryTraceComparison.FiniteAdelicUnits k B := x' * x⁻¹
  have hg : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ' = g * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * g⁻¹ := by
    have h1 : δ = x⁻¹ * (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x) := by rw [h]; group
    have h2 : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ' = x' * δ * x'⁻¹ := by rw [← h']; group
    rw [h2, h1]; simp only [g]; group
  let I : B →ₐ[k] Ad k ⊗[k] B := Algebra.TensorProduct.includeRight
  have hc : ∀ q : k[X], aeval (I γ') q = g.val * aeval (I γ) q * (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by
    have hv : I γ' = g.val * I γ * (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val := congrArg Units.val hg
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, hv, Units.conj_pow]
      have e := Algebra.commutes (R := k) a g.val
      calc _ = (algebraMap k _ a * g.val) * I γ ^ n * (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by simp only [mul_assoc]
        _ = _ := by rw [e]; simp only [mul_assoc]
  have hi : IsIntegral k (γ : B) := Algebra.IsIntegral.isIntegral _
  have hinj : Function.Injective I := by
    obtain ⟨P, h1, h2⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField k)
    have := (ev (E := k) ⟨P, h2, h1⟩).toRingHom.domain_nontrivial
    exact Algebra.TensorProduct.includeRight_injective (algebraMap k (Ad k)).injective
  have h0 : aeval (γ' : B) (minpoly k (γ : B)) = 0 := by
    apply hinj
    rw [map_zero, ← aeval_algHom_apply, hc, aeval_algHom_apply, minpoly.aeval, map_zero]
    simp
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) h0 (minpoly.monic hi)).symm

end UniformisationClosure
end UnitaryShimuraModels
