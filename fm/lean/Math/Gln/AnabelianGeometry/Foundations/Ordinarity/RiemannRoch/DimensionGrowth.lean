import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.SimplePolePowers
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.RiemannRochSpaceGrowth

noncomputable section

universe u

namespace PadicSections
namespace O

open PadicSections.B PadicSections.V

section Step
variable {K FK : Type u} [Field K] [Field FK] [Algebra K FK]

theorem valuation_eq_of_isUnif₂₃ {R : HPlace K FK} {t t' : FK} (ht : IsUnif R t) (ht' : IsUnif R t') :
    R.1.valuation t = R.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem mul_unif_zpow_mem_ring_of_mem_lSp {R : HPlace K FK} {t : FK} (ht : IsUnif R t) (D : HDiv K FK)
    (x : LSp (D + Finsupp.single R 1)) : (x : FK) * t ^ (D R + 1) ∈ R.ring := by
  show _ ∈ R.1
  rw [← R.1.valuation_le_one_iff, map_mul, map_zpow₀]
  have h0 := Voc_unif_ne_zero R ht
  have hx := inL_of_mem_LSp₂ x.2 R t ht
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hx
  calc R.1.valuation (x : FK) * R.1.valuation t ^ (D R + 1)
      ≤ R.1.valuation t ^ (-(D R + 1)) * R.1.valuation t ^ (D R + 1) := by gcongr
    _ = 1 := by rw [← zpow_add₀ h0, neg_add_cancel, zpow_zero]

def RiemannRochLeadingCoeffMap {R : HPlace K FK} {t : FK} (ht : IsUnif R t) (D : HDiv K FK) :
    LSp (D + Finsupp.single R 1) →ₗ[K] (R.ring ⧸ (R.max).comap R.ring.subtype) :=
  ((R.max).comap R.ring.subtype).mkQ ∘ₗ
    { toFun := fun x => ⟨(x : FK) * t ^ (D R + 1), mul_unif_zpow_mem_ring_of_mem_lSp ht D x⟩
      map_add' := fun x y => by ext; simp [add_mul]
      map_smul' := fun c x => by ext; simp [smul_mul_assoc] }

theorem inL_of_leadingCoeffMap_eq_zero {R : HPlace K FK} {t : FK} (ht : IsUnif R t) (D : HDiv K FK)
    (x : LSp (D + Finsupp.single R 1)) (hx : RiemannRochLeadingCoeffMap ht D x = 0) : InL D (x : FK) := by
  classical
  simp only [RiemannRochLeadingCoeffMap, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
  have hlt : R.1.valuation ((x : FK) * t ^ (D R + 1)) < 1 := hx
  have hxL := inL_of_mem_LSp₂ x.2
  intro V t' ht'
  by_cases hVR : V = R
  · subst hVR
    rw [← valuation_eq_of_isUnif₂₃ ht ht']
    have h0 := Voc_unif_ne_zero V ht
    have key := ht.2 _ hlt
    rw [map_mul, map_zpow₀] at key
    calc V.1.valuation (x : FK)
        = V.1.valuation (x : FK) * V.1.valuation t ^ (D V + 1) * V.1.valuation t ^ (-(D V + 1)) := by
          rw [mul_assoc, ← zpow_add₀ h0, add_neg_cancel, zpow_zero, mul_one]
      _ ≤ V.1.valuation t * V.1.valuation t ^ (-(D V + 1)) := by gcongr
      _ = V.1.valuation t ^ (-(D V)) := by
          rw [← zpow_one_add₀ h0]; congr 1; ring
  · have := hxL V t' ht'
    simpa [Finsupp.single_apply, Ne.symm hVR] using this

end Step

section Bound
variable {K FK : Type u} [Field K] [Field FK] [Algebra K FK]

theorem finrank_add_single_le_add_deg {g : ℤ} (hg : IsGenus K FK g) {R : HPlace K FK} {t : FK} (ht : IsUnif R t)
    (hfin : FiniteDimensional K (R.ring ⧸ (R.max).comap R.ring.subtype)) (D : HDiv K FK) :
    Module.finrank K (LSp (D + Finsupp.single R 1)) ≤ Module.finrank K (LSp D) + R.deg := by
  haveI := (hg.1 (D + Finsupp.single R 1)).1
  haveI := (hg.1 D).1
  let ψ := RiemannRochLeadingCoeffMap ht D
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : Module.finrank K (LinearMap.range ψ) ≤ R.deg := Submodule.finrank_le _
  let ι : LinearMap.ker ψ →ₗ[K] LSp D :=
    LinearMap.codRestrict (LSp D) ((LSp (D + Finsupp.single R 1)).subtype ∘ₗ (LinearMap.ker ψ).subtype)
      (fun x => mem_of_InL (inL_of_leadingCoeffMap_eq_zero ht D x.1 x.2))
  have hι : Function.Injective ι := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [ι, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype] at h
    exact Subtype.ext (Subtype.ext h)
  have hk := LinearMap.finrank_le_finrank_of_injective hι
  omega

theorem finrank_lSp_add_single_le {g : ℤ} (hg : IsGenus K FK g) {R : HPlace K FK} {t : FK} (ht : IsUnif R t)
    (hfin : FiniteDimensional K (R.ring ⧸ (R.max).comap R.ring.subtype)) (D : HDiv K FK) (b : ℕ) :
    (Module.finrank K (LSp (D + Finsupp.single R (b : ℤ))) : ℤ) ≤
      Module.finrank K (LSp D) + (b : ℤ) * R.deg := by
  induction b with
  | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]; simp
  | succ b ih =>
    have e : D + Finsupp.single R ((b + 1 : ℕ) : ℤ) = (D + Finsupp.single R (b : ℤ)) + Finsupp.single R 1 := by
      rw [add_assoc, ← Finsupp.single_add]; push_cast; rfl
    rw [e]
    have := finrank_add_single_le_add_deg hg ht hfin (D + Finsupp.single R (b : ℤ))
    push_cast
    have : (Module.finrank K (LSp ((D + Finsupp.single R (b : ℤ)) + Finsupp.single R 1)) : ℤ) ≤
        Module.finrank K (LSp (D + Finsupp.single R (b : ℤ))) + R.deg := by exact_mod_cast this
    nlinarith

end Bound

end O
end PadicSections
