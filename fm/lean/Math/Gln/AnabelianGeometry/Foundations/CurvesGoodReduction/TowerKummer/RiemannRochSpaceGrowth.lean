import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity

noncomputable section

namespace PadicSections
namespace V

open B

def PlaceResidueFieldFiniteDim : Prop :=
  ∀ (K FK : Type) [Field K] [Field FK] [Algebra K FK], IsFunField K FK → ∀ V : HPlace K FK,
    FiniteDimensional K (V.ring ⧸ (V.max).comap V.ring.subtype)

section Step
variable {K FK : Type} [Field K] [Field FK] [Algebra K FK]

theorem valuation_eq_of_isUnif_of_isUnif₅ {R : HPlace K FK} {t t' : FK} (ht : IsUnif R t) (ht' : IsUnif R t') :
    R.1.valuation t = R.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem mul_uniformizer_zpow_mem_ring {R : HPlace K FK} {t : FK} (ht : IsUnif R t) (D : HDiv K FK)
    (x : LSp (D + Finsupp.single R 1)) : (x : FK) * t ^ (D R + 1) ∈ R.ring := by
  show _ ∈ R.1
  rw [← R.1.valuation_le_one_iff, map_mul, map_zpow₀]
  have h0 := Voc_unif_ne_zero R ht
  have hx := inL_of_mem_LSp₂ x.2 R t ht
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hx
  calc R.1.valuation (x : FK) * R.1.valuation t ^ (D R + 1)
      ≤ R.1.valuation t ^ (-(D R + 1)) * R.1.valuation t ^ (D R + 1) := by gcongr
    _ = 1 := by rw [← zpow_add₀ h0, neg_add_cancel, zpow_zero]

def LeadingCoeffResidueMap {R : HPlace K FK} {t : FK} (ht : IsUnif R t) (D : HDiv K FK) :
    LSp (D + Finsupp.single R 1) →ₗ[K] (R.ring ⧸ (R.max).comap R.ring.subtype) :=
  ((R.max).comap R.ring.subtype).mkQ ∘ₗ
    { toFun := fun x => ⟨(x : FK) * t ^ (D R + 1), mul_uniformizer_zpow_mem_ring ht D x⟩
      map_add' := fun x y => by ext; simp [add_mul]
      map_smul' := fun c x => by ext; simp [smul_mul_assoc] }

theorem inL_of_leadingCoeffResidueMap_eq_zero {R : HPlace K FK} {t : FK} (ht : IsUnif R t) (D : HDiv K FK)
    (x : LSp (D + Finsupp.single R 1)) (hx : LeadingCoeffResidueMap ht D x = 0) : InL D (x : FK) := by
  classical
  simp only [LeadingCoeffResidueMap, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
  have hlt : R.1.valuation ((x : FK) * t ^ (D R + 1)) < 1 := hx
  have hxL := inL_of_mem_LSp₂ x.2
  intro V t' ht'
  by_cases hVR : V = R
  · subst hVR
    rw [← valuation_eq_of_isUnif_of_isUnif₅ ht ht']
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
variable {K FK : Type} [Field K] [Field FK] [Algebra K FK]

theorem finrank_riemannRochSpace_add_single_le_add_deg {g : ℤ} (hg : IsGenus K FK g) {R : HPlace K FK} {t : FK} (ht : IsUnif R t)
    (hfin : FiniteDimensional K (R.ring ⧸ (R.max).comap R.ring.subtype)) (D : HDiv K FK) :
    Module.finrank K (LSp (D + Finsupp.single R 1)) ≤ Module.finrank K (LSp D) + R.deg := by
  haveI := (hg.1 (D + Finsupp.single R 1)).1
  haveI := (hg.1 D).1
  let ψ := LeadingCoeffResidueMap ht D
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : Module.finrank K (LinearMap.range ψ) ≤ R.deg := Submodule.finrank_le _
  let ι : LinearMap.ker ψ →ₗ[K] LSp D :=
    LinearMap.codRestrict (LSp D) ((LSp (D + Finsupp.single R 1)).subtype ∘ₗ (LinearMap.ker ψ).subtype)
      (fun x => mem_of_InL (inL_of_leadingCoeffResidueMap_eq_zero ht D x.1 x.2))
  have hι : Function.Injective ι := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [ι, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype] at h
    exact Subtype.ext (Subtype.ext h)
  have hk := LinearMap.finrank_le_finrank_of_injective hι
  omega

theorem finrank_riemannRochSpace_add_single_le₃ {g : ℤ} (hg : IsGenus K FK g) {R : HPlace K FK} {t : FK} (ht : IsUnif R t)
    (hfin : FiniteDimensional K (R.ring ⧸ (R.max).comap R.ring.subtype)) (D : HDiv K FK) (b : ℕ) :
    (Module.finrank K (LSp (D + Finsupp.single R (b : ℤ))) : ℤ) ≤
      Module.finrank K (LSp D) + (b : ℤ) * R.deg := by
  induction b with
  | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]; simp
  | succ b ih =>
    have e : D + Finsupp.single R ((b + 1 : ℕ) : ℤ) = (D + Finsupp.single R (b : ℤ)) + Finsupp.single R 1 := by
      rw [add_assoc, ← Finsupp.single_add]; push_cast; rfl
    rw [e]
    have := finrank_riemannRochSpace_add_single_le_add_deg hg ht hfin (D + Finsupp.single R (b : ℤ))
    push_cast
    have : (Module.finrank K (LSp ((D + Finsupp.single R (b : ℤ)) + Finsupp.single R 1)) : ℤ) ≤
        Module.finrank K (LSp (D + Finsupp.single R (b : ℤ))) + R.deg := by exact_mod_cast this
    nlinarith

end Bound

theorem riemannRochDimAddEffectiveLe_of_residueFinite (hB : UniformizersAndDivisorsExist) (hR : PlaceResidueFieldFiniteDim) : RiemannRochDimAddEffectiveLe := by
  classical
  intro K FK _ _ _ hFF g hg D E hE
  obtain ⟨hu, -⟩ := hB K FK hFF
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
    have h1 := finrank_riemannRochSpace_add_single_le₃ hg ht (hR K FK hFF a) (D + f) b.toNat
    rw [Int.toNat_of_nonneg hEa] at h1
    have h2 := ih D hf0
    have e : D + (Finsupp.single a b + f) = (D + f) + Finsupp.single a b := by abel
    rw [e, divisor_deg_add₁₉, divisor_deg_single₁₁]
    push_cast at h1 ⊢
    linarith

end V
end PadicSections
