import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.PlaceDifferences
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem iterate_eq_self_of_dvd {α : Type*} (f : α → α) {b B : ℕ} {x : α} (h : f^[b] x = x) (hd : b ∣ B) :
    f^[B] x = x := by
  obtain ⟨c, rfl⟩ := hd
  exact Function.IsPeriodicPt.mul_const h c

def AbelJacobiClass [IsAlgClosed k] (hF : IsFunField k F) (P0 V : HPlace k F) : PicardZero k F :=
  Pic0ClassOfDegZero (Finsupp.single V 1 - Finsupp.single P0 1) (deg_single_sub_single_eq_zero hF V P0)

theorem abelJacobiClass_inj [IsAlgClosed k] (hF : IsFunField k F)
    (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t) {g : ℤ} (hg : IsGenus k F g) (hN : NoFunctionDegreeLeTwo k F)
    (P0 : HPlace k F) : Function.Injective (AbelJacobiClass hF P0) := by
  intro V W h
  unfold AbelJacobiClass at h
  have h2 := (pic0ClassOfDegZero_eq_iff_sub_mem_prin _ _ _ _).1 h
  rw [sub_sub_sub_cancel_right] at h2
  exact place_eq_of_single_sub_single_principal hF hU hg hN h2

theorem finite_fibre_push_abelJacobiClass_sub {q : ℕ} [IsAlgClosed k] [CharP k q] (hFib : DifferenceClassFibresFinite.{u}) (hq : q.Prime)
    (hF : IsFunField k F) {g : ℤ} (hg : IsGenus k F g) (hg2 : 2 ≤ g) (hN : NoFunctionDegreeLeTwo k F)
    (β : ConstantPreservingAut₃ k F) (κ : ℕ) (hβ : ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ)))
    (hx : ∃ x : F, β.σ x ≠ x) (P0 : HPlace k F) (s : PicardZero k F) :
    {V : HPlace k F | PicardZero.push placeDegreeAutInvariant_holds β (AbelJacobiClass hF P0 V) -
      AbelJacobiClass hF P0 V = s}.Finite := by
  obtain ⟨Ds, hs, rfl⟩ := exists_pic0ClassOfDegZero_eq s
  refine (hFib q k F hq hF g hg hg2 hN β κ hβ hx
    (Finsupp.single (HPlace.push β P0) 1 - Finsupp.single P0 1 + Ds)).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV ⊢
  unfold AbelJacobiClass at hV
  have hd := deg_single_sub_single_eq_zero hF V P0
  have e1 := (pic0_push_pic0ClassOfDegZero β _ hd).symm.trans ((sub_eq_iff_eq_add.mp hV).trans
    (pic0ClassOfDegZero_add Ds _ hs hd (by rw [divisor_deg_add_eq, hs, hd, add_zero])).symm)
  have e2 := (pic0ClassOfDegZero_eq_iff_sub_mem_prin _ _ _ _).1 e1
  convert e2 using 1
  rw [map_sub, divisor_push_single_eq_single_push, divisor_push_single_eq_single_push]
  abel

theorem abelJacobiClass_mem_G_of_periodic {q : ℕ} [IsAlgClosed k] (hF : IsFunField k F) (m : FrobeniusModel q k F)
    (B : ℕ) (hB : 0 < B) (V : HPlace k F) (hV : (HPlace.push m.pi)^[B] V = V) :
    AbelJacobiClass hF m.P0 V ∈ (m.pow B hB).G := by
  show PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow m.pi B) (Pic0ClassOfDegZero _ _) = Pic0ClassOfDegZero _ _
  rw [pic0_push_pic0ClassOfDegZero]
  apply pic0ClassOfDegZero_eq_of_eq
  rw [map_sub, divisor_push_single_eq_single_push, divisor_push_single_eq_single_push, place_push_autPow,
    place_push_autPow, hV, Function.iterate_fixed m.P0_rat]

theorem deg_sub_genus_sub_one_smul_single_eq_zero [IsAlgClosed k] (hF : IsFunField k F) {g : ℤ} (E : HDiv k F)
    (hE : E.deg = g - 1) (P0 : HPlace k F) :
    (E - (g - 1) • Finsupp.single P0 1).deg = 0 := by
  rw [divisor_deg_sub_eq, Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_eq,
    CPDeg1_all k F hF P0, hE]
  simp

theorem divisorClass_mem_fixedClasses_pow {q : ℕ} (m : FrobeniusModel q k F) (g : ℤ) (B : ℕ) (hB : 0 < B) (E : HDiv k F)
    (hE : (HDiv.push m.pi)^[B] E = E) (h : (E - (g - 1) • Finsupp.single m.P0 1).deg = 0) :
    Pic0ClassOfDegZero _ h ∈ (m.pow B hB).G := by
  show PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow m.pi B) (Pic0ClassOfDegZero _ _) = Pic0ClassOfDegZero _ _
  rw [pic0_push_pic0ClassOfDegZero]
  apply pic0ClassOfDegZero_eq_of_eq
  rw [map_sub, map_zsmul, divisor_push_autPow, hE, divisor_push_single_eq_single_push, place_push_autPow,
    Function.iterate_fixed m.P0_rat]

end

end O
end PadicSections
