import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.WeilPairingCharacters
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_push_autPow (s : ConstantPreservingAut₃ k F) (n : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s n) V = (HPlace.push s)^[n] V := by
  induction n with
  | zero => exact ConstantPreservingAutPowers.push_one V
  | succ n ih =>
    change HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)) V = _
    rw [ConstantPreservingAutPowers.push_mul, ih, Function.iterate_succ_apply']

theorem divisor_push_autMul (s t : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push (ConstantPreservingAutPowers.mul s t) D = HDiv.push s (HDiv.push t D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · D) (funext fun V => ConstantPreservingAutPowers.push_mul s t V)

theorem divisor_push_autOne (D : HDiv k F) : HDiv.push (ConstantPreservingAutPowers.one (k := k) (F := F)) D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : HPlace.push (ConstantPreservingAutPowers.one (k := k) (F := F)) = id := funext ConstantPreservingAutPowers.push_one
  rw [this, Finsupp.mapDomain_id]

theorem divisor_push_autPow (s : ConstantPreservingAut₃ k F) (n : ℕ) (D : HDiv k F) :
    HDiv.push (ConstantPreservingAutPowers.pow s n) D = (HDiv.push s)^[n] D := by
  induction n generalizing D with
  | zero => exact divisor_push_autOne D
  | succ n ih =>
    change HDiv.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)) D = _
    rw [divisor_push_autMul, ih, Function.iterate_succ_apply']

theorem divisor_push_single_eq_single_push (s : ConstantPreservingAut₃ k F) (V : HPlace k F) (n : ℤ) :
    HDiv.push s (Finsupp.single V n) = Finsupp.single (HPlace.push s V) n := by
  simp [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

theorem pic0ClassOfDegZero_eq_of_eq {D D' : HDiv k F} (h : D = D') (hD : D.deg = 0) (hD' : D'.deg = 0) :
    Pic0ClassOfDegZero D hD = Pic0ClassOfDegZero D' hD' := by
  subst h; rfl

theorem pic0_push_pic0ClassOfDegZero (s : ConstantPreservingAut₃ k F) (D : HDiv k F) (hD : D.deg = 0) :
    PicardZero.push placeDegreeAutInvariant_holds s (Pic0ClassOfDegZero D hD) =
      Pic0ClassOfDegZero (HDiv.push s D) (by rw [HDiv.deg_push placeDegreeAutInvariant_holds]; exact hD) := rfl

theorem pic0ClassOfDegZero_add (D D' : HDiv k F) (hD : D.deg = 0) (hD' : D'.deg = 0)
    (h : (D + D').deg = 0) : Pic0ClassOfDegZero (D + D') h = Pic0ClassOfDegZero D hD + Pic0ClassOfDegZero D' hD' := rfl

theorem pic0ClassOfDegZero_sub (D D' : HDiv k F) (hD : D.deg = 0) (hD' : D'.deg = 0)
    (h : (D - D').deg = 0) : Pic0ClassOfDegZero (D - D') h = Pic0ClassOfDegZero D hD - Pic0ClassOfDegZero D' hD' := rfl

theorem pic0ClassOfDegZero_eq_zero_iff (D : HDiv k F) (hD : D.deg = 0) : Pic0ClassOfDegZero D hD = 0 ↔ D ∈ Prin k F := by
  unfold Pic0ClassOfDegZero
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

theorem pic0ClassOfDegZero_eq_iff_sub_mem_prin (D D' : HDiv k F) (hD : D.deg = 0) (hD' : D'.deg = 0) :
    Pic0ClassOfDegZero D hD = Pic0ClassOfDegZero D' hD' ↔ D - D' ∈ Prin k F := by
  have hs : (D - D').deg = 0 := by
    change degHom k F (D - D') = 0
    rw [map_sub]; change D.deg - D'.deg = 0; rw [hD, hD', sub_zero]
  rw [← pic0ClassOfDegZero_eq_zero_iff _ hs, pic0ClassOfDegZero_sub D D' hD hD' hs, sub_eq_zero]

theorem exists_pic0ClassOfDegZero_eq (x : PicardZero k F) : ∃ (D : HDiv k F) (hD : D.deg = 0), Pic0ClassOfDegZero D hD = x := by
  obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨D, hD, rfl⟩

theorem pic0_push_autMul (s t : ConstantPreservingAut₃ k F) (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.mul s t) x =
      PicardZero.push placeDegreeAutInvariant_holds s (PicardZero.push placeDegreeAutInvariant_holds t x) := by
  obtain ⟨D, hD, rfl⟩ := exists_pic0ClassOfDegZero_eq x
  rw [pic0_push_pic0ClassOfDegZero, pic0_push_pic0ClassOfDegZero, pic0_push_pic0ClassOfDegZero]
  exact pic0ClassOfDegZero_eq_of_eq (divisor_push_autMul s t D) _ _

theorem pic0_push_autOne (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.one (k := k) (F := F)) x = x := by
  obtain ⟨D, hD, rfl⟩ := exists_pic0ClassOfDegZero_eq x
  rw [pic0_push_pic0ClassOfDegZero]
  exact pic0ClassOfDegZero_eq_of_eq (divisor_push_autOne D) _ _

theorem pic0_push_autPow (s : ConstantPreservingAut₃ k F) (n : ℕ) (x : PicardZero k F) :
    PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.pow s n) x = (PicardZero.push placeDegreeAutInvariant_holds s)^[n] x := by
  induction n generalizing x with
  | zero => exact pic0_push_autOne x
  | succ n ih =>
    change PicardZero.push placeDegreeAutInvariant_holds (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s n)) x = _
    rw [pic0_push_autMul, ih, Function.iterate_succ_apply']

theorem piP_pow {q : ℕ} (m : FrobeniusModel q k F) (b : ℕ) (hb : 0 < b) (x : PicardZero k F) :
    (m.pow b hb).piP x = (m.piP)^[b] x :=
  pic0_push_autPow m.pi b x

end

end O
end PadicSections
