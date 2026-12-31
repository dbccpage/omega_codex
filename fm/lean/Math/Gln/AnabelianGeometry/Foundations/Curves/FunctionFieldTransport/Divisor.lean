import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.PlaceDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

def DivisorCongr (e : F ≃ₐ[K] F') : HDiv K F ≃+ HDiv K F' :=
  Finsupp.domCongr (PlaceCongr e)

theorem divisorCongr_apply (e : F ≃ₐ[K] F') (D : HDiv K F) (V : HPlace K F) :
    DivisorCongr e D (PlaceMapAlgEquiv e V) = D V := by
  unfold DivisorCongr
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  exact congrArg D (placeMapAlgEquiv_symm e V)

theorem divisorCongr_single (e : F ≃ₐ[K] F') (V : HPlace K F) (n : ℤ) :
    DivisorCongr e (Finsupp.single V n) = Finsupp.single (PlaceMapAlgEquiv e V) n := by
  unfold DivisorCongr
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  rfl

theorem divisorCongr_symm (e : F ≃ₐ[K] F') (D : HDiv K F) :
    DivisorCongr e.symm (DivisorCongr e D) = D := by
  ext V
  have := divisorCongr_apply e.symm (DivisorCongr e D) (PlaceMapAlgEquiv e V)
  rw [placeMapAlgEquiv_symm, divisorCongr_apply] at this
  exact this

theorem symm_div (e : F ≃ₐ[K] F') (D : HDiv K F') :
    DivisorCongr e (DivisorCongr e.symm D) = D := by
  have := divisorCongr_symm e.symm D
  simpa using this

theorem deg_divisorCongr (e : F ≃ₐ[K] F') (D : HDiv K F) :
    (DivisorCongr e D).deg = D.deg := by
  induction D using Finsupp.induction_linear with
  | zero => simp [HDiv.deg]
  | add D D' h h' =>
    have := (degHom K F').map_add (DivisorCongr e D) (DivisorCongr e D')
    have h2 := (degHom K F).map_add D D'
    change HDiv.deg _ = HDiv.deg _ + HDiv.deg _ at this
    change HDiv.deg _ = HDiv.deg _ + HDiv.deg _ at h2
    rw [map_add, this, h2, h, h']
  | single V n =>
    rw [divisorCongr_single]
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      placeMapAlgEquiv_deg]

end G
end PadicSections
