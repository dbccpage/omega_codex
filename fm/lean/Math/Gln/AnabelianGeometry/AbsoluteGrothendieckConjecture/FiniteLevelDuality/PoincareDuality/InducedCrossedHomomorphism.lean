import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.Statements

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] (U : Subgroup Φ) [U.Normal]

def transversalCocycle₂ (g : Φ) (t : Φ ⧸ U) : Φ :=
  (Quotient.out t)⁻¹ * g * Quotient.out ((g : Φ ⧸ U)⁻¹ * t)

theorem transversalCocycle_mem (g : Φ) (t : Φ ⧸ U) : transversalCocycle₂ U g t ∈ U := by
  rw [← QuotientGroup.eq_one_iff]
  simp only [transversalCocycle₂, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq']
  group

theorem transversalCocycle_mul (g h : Φ) (t : Φ ⧸ U) :
    transversalCocycle₂ U (g * h) t = transversalCocycle₂ U g t * transversalCocycle₂ U h ((g : Φ ⧸ U)⁻¹ * t) := by
  have e : ((g * h : Φ) : Φ ⧸ U)⁻¹ * t = (h : Φ ⧸ U)⁻¹ * ((g : Φ ⧸ U)⁻¹ * t) := by
    rw [QuotientGroup.mk_mul, mul_inv_rev, mul_assoc]
  simp only [transversalCocycle₂]
  rw [e]
  group

theorem transversalCocycle_of_mem {u : Φ} (hu : u ∈ U) (t : Φ ⧸ U) :
    transversalCocycle₂ U u t = (Quotient.out t)⁻¹ * u * Quotient.out t := by
  simp only [transversalCocycle₂, (QuotientGroup.eq_one_iff u).mpr hu, inv_one, one_mul]

variable [Finite (Φ ⧸ U)]

def inducedCrossedHom₂ (η : Φ → ZMod p) (g : Φ) : QuotientGroupAlgebra p U :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun t => η (transversalCocycle₂ U g t))

theorem c_coeff (η : Φ → ZMod p) (g : Φ) (t : Φ ⧸ U) :
    (inducedCrossedHom₂ p U η g).coeff t = η (transversalCocycle₂ U g t) := rfl

variable {U₁ : Subgroup Φ} (hUU₁ : U ≤ U₁) {η : Φ → ZMod p}
  (hηa : ∀ a ∈ U₁, ∀ b ∈ U₁, η (a * b) = η a + η b)
include hUU₁ hηa

theorem inducedCrossedHom_mul (g h : Φ) : inducedCrossedHom₂ p U η (g * h) = inducedCrossedHom₂ p U η g + bar p U g * inducedCrossedHom₂ p U η h := by
  rw [← MonoidAlgebra.coeff_inj]
  ext t
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, bar, MonoidAlgebra.coeff_single_mul_apply,
    one_mul, c_coeff, c_coeff, c_coeff, transversalCocycle_mul]
  exact hηa _ (hUU₁ (transversalCocycle_mem U g t)) _ (hUU₁ (transversalCocycle_mem U h _))

theorem c_of_mem (hηc : ∀ g, ∀ y ∈ U₁, η (g * y * g⁻¹) = η y) {y : Φ} (hy : y ∈ U)
    (t : Φ ⧸ U) : (inducedCrossedHom₂ p U η y).coeff t = η y := by
  rw [c_coeff, transversalCocycle_of_mem U hy]
  have := hηc (Quotient.out t)⁻¹ y (hUU₁ hy)
  rwa [inv_inv] at this

theorem c_crossed [TopologicalSpace Φ] [IsTopologicalGroup Φ] (hUo : IsOpen (U : Set Φ))
    (hηl : IsLocallyConstant η) (hηc : ∀ g, ∀ y ∈ U₁, η (g * y * g⁻¹) = η y) :
    Crossed p U (inducedCrossedHom₂ p U η) := by
  refine ⟨?_, inducedCrossedHom_mul p U hUU₁ hηa⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  set W : Set Φ := (U : Set Φ) ∩ {u | η u = 0} with hW
  have hWo : IsOpen W := hUo.inter (hηl.isOpen_fiber 0)
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' W, hWo.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · have h1 := hηa 1 U₁.one_mem 1 U₁.one_mem
    rw [one_mul] at h1
    refine ⟨by simp [U.one_mem], ?_⟩
    show η (g⁻¹ * g) = 0
    rw [inv_mul_cancel]
    linear_combination -h1
  · intro x hx
    obtain ⟨hxU, hx0⟩ := hx
    have hx0' : η (g⁻¹ * x) = 0 := hx0
    have e : x = g * (g⁻¹ * x) := (mul_inv_cancel_left g x).symm
    have hz : inducedCrossedHom₂ p U η (g⁻¹ * x) = 0 := by
      rw [← MonoidAlgebra.coeff_inj]
      ext t
      rw [c_of_mem p U hUU₁ hηa hηc hxU t, hx0', MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply]
    rw [e, inducedCrossedHom_mul p U hUU₁ hηa, hz, mul_zero, add_zero]
end

theorem crossedHomNormLift_holds : crossedHomNormLift p := by
  intro Φ _ _ _ _ _ _ U₁ U _ η _ _ _ hUo hUU₁ hηl hηa hηc
  have : Finite (Φ ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  exact ⟨inducedCrossedHom₂ p U η, c_crossed p U hUU₁ hηa hUo hηl hηc,
    fun y hy t => c_of_mem p U hUU₁ hηa hηc hy t⟩

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
