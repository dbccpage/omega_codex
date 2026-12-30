import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ThetaFunctions
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace LevelGroupFixedPoints
open UnitarySimilitudeShimura

theorem ring_core {R : Type} [Ring R] {dX dY dG X Y G Bt N₀ N₁ : R} (h1 : dY * dX = 1) (h2 : X * Y = 1)
    (hN : N₁ * N₀ = 1) (hc1 : ∀ z, N₁ * z = z * N₁) (hx : dX * Bt * X = N₀)
    (hg : dG * Bt * G = Bt) : dX * dG * dY * (Y * G * X) = 1 := by
  have hB : Bt = dY * N₀ * Y := by
    rw [← hx]
    calc Bt = (dY * dX) * Bt * (X * Y) := by rw [h1, h2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hYY : dY * Y = N₁ * Bt := by
    calc dY * Y = dY * (N₁ * N₀) * Y := by rw [hN, mul_one]
      _ = (dY * N₁) * N₀ * Y := by simp only [mul_assoc]
      _ = (N₁ * dY) * N₀ * Y := by rw [hc1 dY]
      _ = N₁ * (dY * N₀ * Y) := by simp only [mul_assoc]
      _ = N₁ * Bt := by rw [← hB]
  calc dX * dG * dY * (Y * G * X) = dX * dG * (dY * Y) * G * X := by simp only [mul_assoc]
    _ = (dX * dG) * N₁ * Bt * G * X := by rw [hYY]; simp only [mul_assoc]
    _ = N₁ * (dX * dG) * Bt * G * X := by rw [hc1 (dX * dG)]
    _ = N₁ * (dX * (dG * Bt * G) * X) := by simp only [mul_assoc]
    _ = 1 := by rw [hg, hx, hN]

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : UnitarySimilitudeShimura.Inf k B N}

theorem inv_fix {β γ : Bˣ} (h : star (γ : B) * β * γ = β) :
    (γ : B) * ((β⁻¹ : Bˣ) : B) * star (γ : B) = ((β⁻¹ : Bˣ) : B) := by
  have h1 : star (γ : B) * β = β * ((γ⁻¹ : Bˣ) : B) := by
    calc star (γ : B) * β = star (γ : B) * β * ((γ : B) * ((γ⁻¹ : Bˣ) : B)) := by simp
      _ = (star (γ : B) * β * γ) * ((γ⁻¹ : Bˣ) : B) := by simp only [mul_assoc]
      _ = _ := by rw [h]
  calc (γ : B) * ((β⁻¹ : Bˣ) : B) * star (γ : B)
      = (γ : B) * ((β⁻¹ : Bˣ) : B) * star (γ : B) * ((β : B) * ((β⁻¹ : Bˣ) : B)) := by simp
    _ = (γ : B) * ((β⁻¹ : Bˣ) : B) * (star (γ : B) * β) * ((β⁻¹ : Bˣ) : B) := by simp only [mul_assoc]
    _ = (γ : B) * (((β⁻¹ : Bˣ) : B) * β) * ((γ⁻¹ : Bˣ) : B) * ((β⁻¹ : Bˣ) : B) := by
        rw [h1]; simp only [mul_assoc]
    _ = _ := by simp

theorem psi_star (b : B) : I.ψ (star b) = (I.ψ b)ᴴ := I.arch.2 b

theorem neg_pres {β γ : Bˣ} (h : star (γ : B) * β * γ = β) {u : Fin N → ℂ}
    (hu : u ∈ UnitarySimilitudeShimura.Neg (-(I.ψ ((β⁻¹ : Bˣ) : B))ᵀ)) :
    (I.ψ (γ : B))ᵀ *ᵥ u ∈ UnitarySimilitudeShimura.Neg (-(I.ψ ((β⁻¹ : Bˣ) : B))ᵀ) := by
  have e1 : ((I.ψ (γ : B))ᵀ)ᴴ = ((I.ψ (γ : B))ᴴ)ᵀ := by ext; simp
  have hm : ((I.ψ (γ : B))ᵀ)ᴴ * (-(I.ψ ((β⁻¹ : Bˣ) : B))ᵀ) * (I.ψ (γ : B))ᵀ =
      -(I.ψ ((β⁻¹ : Bˣ) : B))ᵀ := by
    rw [e1, ← psi_star, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← map_mul, ← map_mul, ← mul_assoc, inv_fix h]
  have key : star ((I.ψ (γ : B))ᵀ *ᵥ u) ⬝ᵥ ((-(I.ψ ((β⁻¹ : Bˣ) : B))ᵀ) *ᵥ ((I.ψ (γ : B))ᵀ *ᵥ u)) =
      star u ⬝ᵥ ((-(I.ψ ((β⁻¹ : Bˣ) : B))ᵀ) *ᵥ u) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]
  simp only [UnitarySimilitudeShimura.Neg, Set.mem_ofPred_eq] at hu ⊢
  rw [key]
  exact hu

theorem v_rel {β γ : Bˣ} (h : star (γ : B) * β * γ = β) {v v' : Fin N → ℂ}
    (hu : star v' ᵥ* I.ψ (β : B) = (I.ψ (γ : B))ᵀ *ᵥ (star v ᵥ* I.ψ (β : B))) : I.ψ (γ : B) *ᵥ v' = v := by
  have hBB : I.ψ (β : B) * I.ψ ((β⁻¹ : Bˣ) : B) = 1 := by rw [← map_mul]; simp
  have hA : I.ψ (γ : B) * I.ψ ((β⁻¹ : Bˣ) : B) * (I.ψ (γ : B))ᴴ = I.ψ ((β⁻¹ : Bˣ) : B) := by
    rw [← psi_star, ← map_mul, ← map_mul, inv_fix h]
  rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul] at hu
  have h2 := congrArg (fun z => z ᵥ* (I.ψ ((β⁻¹ : Bˣ) : B) * (I.ψ (γ : B))ᴴ)) hu
  simp only [Matrix.vecMul_vecMul] at h2
  have e1 : I.ψ (β : B) * (I.ψ ((β⁻¹ : Bˣ) : B) * (I.ψ (γ : B))ᴴ) = (I.ψ (γ : B))ᴴ := by
    rw [← mul_assoc, hBB, one_mul]
  have e2 : I.ψ (β : B) * I.ψ (γ : B) * (I.ψ ((β⁻¹ : Bˣ) : B) * (I.ψ (γ : B))ᴴ) = 1 := by
    rw [mul_assoc, ← mul_assoc (I.ψ (γ : B)), hA, hBB]
  rw [e1, e2, Matrix.vecMul_one] at h2
  apply star_injective
  rw [Matrix.star_mulVec]
  exact h2

theorem similitude_conj_of_star_mul_mul_eq {β γ : Bˣ} (h : star (γ : B) * β * γ = β) (x : UnitaryTraceComparison.FiniteAdelicUnits k B) {ν : (RationalFiniteAdeles k)ˣ}
    (hx : Sim C (β : B) x ν) : Sim C (1 : B) (x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x) 1 := by
  have hG : (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (1 : Ad k) ⊗ₜ[k] (γ : B) := rfl
  have h1 : dag B (adc C) (x⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * dag B (adc C) x.val = 1 := by
    rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have hN : ((((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) * ((((ν : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, Units.inv_mul]
    simp [Algebra.TensorProduct.one_def]
  have hg : dag B (adc C) (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((1 : Ad k) ⊗ₜ[k] (β : B)) * (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ : UnitaryTraceComparison.FiniteAdelicUnits k B).val =
      (1 : Ad k) ⊗ₜ[k] (β : B) := by
    rw [hG, dagger_tmul₂, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h]
    simp [adc]
  have c := ring_core h1 (Units.mul_inv x) hN (fun z => cen _ z) hx hg
  unfold Sim
  simp only [Units.val_mul, adjointInvolution_mul, Units.val_one, Subring.coe_one, ← Algebra.TensorProduct.one_def, mul_one]
  rw [← c]
  simp only [mul_assoc]

theorem tri_hom {τ τ' : Tri C I} {γ : Bˣ} (h : star (γ : B) * τ.β * γ = τ.β) (hβ : τ'.β = τ.β)
    (hx : τ'.x = τ.x) (hv : star τ'.v ᵥ* I.ψ (τ.β : B) = (I.ψ (γ : B))ᵀ *ᵥ (star τ.v ᵥ* I.ψ (τ.β : B)))
    {δ : UnitaryTraceComparison.FiniteAdelicUnits k B} (hδ : δ = τ.x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x) : τ'.Hom τ γ 1 δ := by
  refine ⟨⟨1, one_pos, ?_⟩, ?_, ?_⟩
  · simp [h, hβ]
  · rw [one_smul]
    have hv' : star τ'.v ᵥ* I.ψ (τ.β : B) = _ := hv
    exact v_rel h hv'
  · rw [hδ, hx]
    group

end LevelGroupFixedPoints
end UnitaryShimuraModels
