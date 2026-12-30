import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.RiemannRochSpaceGrowth

noncomputable section

namespace PadicSections
namespace V

open B

section RiemannRochSpaceGrowth
variable {K FK : Type} [Field K] [Field FK] [Algebra K FK]

theorem finrank_inf_add_single_le {R : HPlace K FK} {t : FK} (ht : IsUnif R t)
    (hfin : FiniteDimensional K (R.ring ⧸ (R.max).comap R.ring.subtype))
    (W : Submodule K FK) [FiniteDimensional K W] (D : HDiv K FK) :
    Module.finrank K ↥(W ⊓ LSp (D + Finsupp.single R 1)) ≤
      Module.finrank K ↥(W ⊓ LSp D) + R.deg := by
  let ι0 : ↥(W ⊓ LSp (D + Finsupp.single R 1)) →ₗ[K] LSp (D + Finsupp.single R 1) :=
    Submodule.inclusion inf_le_right
  let ψ := LeadingCoeffResidueMap ht D ∘ₗ ι0
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : Module.finrank K (LinearMap.range ψ) ≤ R.deg := Submodule.finrank_le _
  let ι : LinearMap.ker ψ →ₗ[K] ↥(W ⊓ LSp D) :=
    LinearMap.codRestrict (W ⊓ LSp D)
      ((W ⊓ LSp (D + Finsupp.single R 1)).subtype ∘ₗ (LinearMap.ker ψ).subtype)
      (fun x => Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp x.1.2).1,
        mem_of_InL (inL_of_leadingCoeffResidueMap_eq_zero ht D (ι0 x.1) (LinearMap.mem_ker.mp x.2))⟩)
  have hι : Function.Injective ι := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [ι, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype] at h
    exact Subtype.ext (Subtype.ext h)
  have hk := LinearMap.finrank_le_finrank_of_injective hι
  omega

theorem finrank_inf_riemannRochSpace_add_single_le {R : HPlace K FK} {t : FK} (ht : IsUnif R t)
    (hfin : FiniteDimensional K (R.ring ⧸ (R.max).comap R.ring.subtype))
    (W : Submodule K FK) [FiniteDimensional K W] (D : HDiv K FK) (b : ℕ) :
    (Module.finrank K ↥(W ⊓ LSp (D + Finsupp.single R (b : ℤ))) : ℤ) ≤
      Module.finrank K ↥(W ⊓ LSp D) + (b : ℤ) * R.deg := by
  induction b with
  | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]; simp
  | succ b ih =>
    have e : D + Finsupp.single R ((b + 1 : ℕ) : ℤ) =
        (D + Finsupp.single R (b : ℤ)) + Finsupp.single R 1 := by
      rw [add_assoc, ← Finsupp.single_add]; push_cast; rfl
    rw [e]
    have := finrank_inf_add_single_le ht hfin W (D + Finsupp.single R (b : ℤ))
    push_cast
    have : (Module.finrank K ↥(W ⊓ LSp ((D + Finsupp.single R (b : ℤ)) + Finsupp.single R 1)) : ℤ) ≤
        Module.finrank K ↥(W ⊓ LSp (D + Finsupp.single R (b : ℤ))) + R.deg := by exact_mod_cast this
    nlinarith

theorem finrank_inf_riemannRochSpace_add_le (hu : ∀ V : HPlace K FK, ∃ t : FK, IsUnif V t)
    (hR : ∀ V : HPlace K FK, FiniteDimensional K (V.ring ⧸ (V.max).comap V.ring.subtype))
    (W : Submodule K FK) [FiniteDimensional K W] (D E : HDiv K FK) (hE : 0 ≤ E) :
    (Module.finrank K ↥(W ⊓ LSp (D + E)) : ℤ) ≤ Module.finrank K ↥(W ⊓ LSp D) + E.deg := by
  classical
  induction E using Finsupp.induction generalizing D with
  | zero =>
    rw [add_zero, show HDiv.deg (0 : HDiv K FK) = 0 from map_zero (degHom K FK), add_zero]
  | single_add a b f haf hb ih =>
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 haf
    have hEa := hE a
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hfa, add_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hEa
    have hf0 : 0 ≤ f := by
      intro V
      have := hE V
      by_cases hV : V = a
      · subst hV; simp [hfa]
      · simpa [Finsupp.single_apply, Ne.symm hV] using this
    obtain ⟨t, ht⟩ := hu a
    have h1 := finrank_inf_riemannRochSpace_add_single_le ht (hR a) W (D + f) b.toNat
    rw [Int.toNat_of_nonneg hEa] at h1
    have h2 := ih D hf0
    have e : D + (Finsupp.single a b + f) = (D + f) + Finsupp.single a b := by abel
    rw [e, divisor_deg_add₁₉, divisor_deg_single₁₁]
    linarith

end RiemannRochSpaceGrowth

end V
end PadicSections
