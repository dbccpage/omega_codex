import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {T S X Y : SmallScheme₂}
variable (Λ) in
lemma exists_comp_ofSh_id_eq_cart (u : T ⟶ X) (F : Sh Λ X) :
    ∃ α : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj F)) ((singleTerm₂ Λ T).obj ((pb Λ u).obj F)),
      α.comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ u).obj F))) u 0 (Category.id_comp u) = DerivedArrowOver.cartesianArrow u _ :=
  (((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance).bij (𝟙 T) u (Category.id_comp u) 0 0 rfl _).2 (DerivedArrowOver.cartesianArrow u _)
variable (Λ) in
def alpha3b (u : T ⟶ X) (F : Sh Λ X) :
    DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj F)) ((singleTerm₂ Λ T).obj ((pb Λ u).obj F)) :=
  (exists_comp_ofSh_id_eq_cart Λ u F).choose
lemma alpha3b_spec (u : T ⟶ X) (F : Sh Λ X) :
    (alpha3b Λ u F).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ u).obj F))) u 0 (Category.id_comp u) = DerivedArrowOver.cartesianArrow u _ :=
  (exists_comp_ofSh_id_eq_cart Λ u F).choose_spec
lemma alpha3b_isCartesianOfDegree (u : T ⟶ X) (F : Sh Λ X) : (alpha3b Λ u F).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.of_comp (ψ := DerivedArrowOver.ofSh (𝟙 ((pb Λ u).obj F))) (fg := u) (k := 0) (Category.id_comp u) rfl
    (by rw [alpha3b_spec]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _) ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance)
def actEquiv3b {K L : D Λ T} (α : DerivedArrowOver (𝟙 T) 0 K L) (hα : α.IsCartesianOfDegree) : EtaleHypercohomology L 0 ≃ₗ[Λ] EtaleHypercohomology K 0 :=
  LinearEquiv.ofBijective (DerivedArrowOver.actLinearMap α 0 0) (((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hα).acyc 0 0 rfl)
lemma actEquiv3b_apply {K L : D Λ T} (α : DerivedArrowOver (𝟙 T) 0 K L) (hα : α.IsCartesianOfDegree) (c) :
    actEquiv3b α hα c = α.act c 0 := rfl
def etSec (F : Sh Λ X) (U : X.Etale) : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh U) 0 ≃ₗ[Λ] F.obj.obj (op U) :=
  (actEquiv3b (alpha3b Λ (eh U) F) (alpha3b_isCartesianOfDegree _ _)).symm ≪≫ₗ h0Equiv ((pb Λ (eh U)).obj F) ≪≫ₗ
    (sigEquiv3b Λ F U).symm
lemma etSec_act (F : Sh Λ X) (U : X.Etale) (d : EtaleHypercohomology ((singleTerm₂ Λ U.left).obj ((pb Λ (eh U)).obj F)) 0) :
    etSec F U ((alpha3b Λ (eh U) F).act d 0) = (sigEquiv3b Λ F U).symm (h0Equiv _ d) := by
  show (sigEquiv3b Λ F U).symm (h0Equiv _ ((actEquiv3b _ _).symm (actEquiv3b _ (alpha3b_isCartesianOfDegree _ _) d))) = _
  rw [LinearEquiv.symm_apply_apply]
lemma etSec_surj3b (F : Sh Λ X) (U : X.Etale) (c : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh U) 0) :
    ∃ d : EtaleHypercohomology ((singleTerm₂ Λ U.left).obj ((pb Λ (eh U)).obj F)) 0, (alpha3b Λ (eh U) F).act d 0 = c :=
  ⟨(actEquiv3b _ (alpha3b_isCartesianOfDegree _ _)).symm c, (actEquiv3b _ (alpha3b_isCartesianOfDegree _ _)).apply_symm_apply c⟩
end EtaleCohomologyTheory
