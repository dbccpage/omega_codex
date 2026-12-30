import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_residueField_ringHom_of_liesOver {K K' : Type} [Field K] [Field K'] [Algebra K K'] (x : ValuationSubring K)
    (y : ValuationSubring K') (hxy : y.comap (algebraMap K K') = x) :
    ∃ (R : IsLocalRing.ResidueField x →+* IsLocalRing.ResidueField y)
      (hm : ∀ a ∈ x, algebraMap K K' a ∈ y),
      ∀ a : x, R (IsLocalRing.residue x a) =
        IsLocalRing.residue y ⟨algebraMap K K' a, hm a a.2⟩ := by
  have hm : ∀ a ∈ x, algebraMap K K' a ∈ y := by
    intro a ha
    rw [← hxy] at ha
    exact ha
  let ρ : x →+* y := (algebraMap K K').restrict x y hm
  have hloc : IsLocalHom ρ := by
    refine ⟨fun a ha => ?_⟩
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      have : ρ a = 0 := by
        apply Subtype.ext
        show algebraMap K K' (a : K) = 0
        rw [h0, map_zero]
      rw [this] at ha
      exact not_isUnit_zero ha
    obtain ⟨u, hu⟩ := ha
    have hinv' : (a : K)⁻¹ ∈ y.comap (algebraMap K K') := by
      rw [ValuationSubring.mem_comap, map_inv₀]
      have : ((u⁻¹ : yˣ) : y) * ρ a = 1 := by rw [← hu]; exact u.inv_mul
      have h2 : (((u⁻¹ : yˣ) : y) : K') = (algebraMap K K' (a : K))⁻¹ := by
        have h3 := congrArg (fun z : y => (z : K')) this
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h3
        have h4 : algebraMap K K' (a : K) ≠ 0 := by
          rw [map_ne_zero]; exact ha0
        exact eq_inv_of_mul_eq_one_left h3
      rw [← h2]
      exact (((u⁻¹ : yˣ) : y)).2
    have hinv : (a : K)⁻¹ ∈ x := hxy ▸ hinv'
    exact isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, hinv⟩, Subtype.ext (by simp [ha0])⟩
  refine ⟨IsLocalRing.ResidueField.map ρ, hm, fun a => ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  rfl

theorem exists_card_eq_card_pow_of_ringHom {A B : Type} [Field A] [Field B] [Finite B] (R : A →+* B) :
    ∃ f : ℕ, Nat.card B = Nat.card A ^ f := by
  let _ := R.toAlgebra
  have : Module.Finite A B := Module.Finite.of_finite
  exact ⟨Module.finrank A B, Module.natCard_eq_pow_finrank⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
