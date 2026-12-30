import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.OfUnramifiedStandardSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianAffineUnramifiedSlice
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FinitePresentationOverNoetherian
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Flatness.FlatOfSurjectiveComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianSaturatedSliceRelation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FiniteFlatEquivalenceRelation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianLocalFppfQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FppfQuotientFromLocal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianSeparatedQuasiCompact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianQuotientGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianQuotientRelativeDimension
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_action_shear_and_equivalence_of_isClosedImmersion

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace SubgroupActionShear

open GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of R)}

theorem inv_natural (L : RelativeGroupLaw R f) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : L.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x))
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = L.one t' := by
    rw [← L.mul_natural, L.inv_mul_cancel, L.one_natural]
  exact eq_inv_of_mul_eq_one_left (G := SchemeHomOver t' f) h

theorem mul_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t')
    (v w : T ⟶ G) (hv : v ≫ f = t) (hw : w ≫ f = t) (hv' : v ≫ f = t') (hw' : w ≫ f = t') :
    (L.mul t ⟨v, hv⟩ ⟨w, hw⟩).1 = (L.mul t' ⟨v, hv'⟩ ⟨w, hw'⟩).1 := by
  subst h; rfl

theorem inv_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of R)} (h : t = t')
    (v : T ⟶ G) (hv : v ≫ f = t) (hv' : v ≫ f = t') :
    (L.inv t ⟨v, hv⟩).1 = (L.inv t' ⟨v, hv'⟩).1 := by
  subst h; rfl

variable (L : RelativeGroupLaw R f) {N : Scheme.{u}} (i : N ⟶ G) (LN : RelativeGroupLaw R (i ≫ f))

theorem hom_one
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (LN.one t) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = L.one t := by
  letI := L.pointGroup t
  have h := hi t (LN.one t) (LN.one t)
  rw [LN.one_mul] at h

  have : L.mul t (NeronModelInfra.schemeHomOverComp (LN.one t) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) (L.one t) =
      L.mul t (NeronModelInfra.schemeHomOverComp (LN.one t) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
        (NeronModelInfra.schemeHomOverComp (LN.one t) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
    rw [L.mul_one]; exact h
  exact (mul_left_cancel (G := SchemeHomOver t f) this).symm

theorem hom_inv
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : SchemeHomOver t (i ≫ f)) :
    NeronModelInfra.schemeHomOverComp (LN.inv t n) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
      L.inv t (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)) := by
  letI := L.pointGroup t
  have h := hi t (LN.inv t n) n
  rw [LN.inv_mul_cancel, hom_one L i LN hi] at h
  exact eq_inv_of_mul_eq_one_left (G := SchemeHomOver t f) h.symm

theorem comp_action {T : Scheme.{u}} (φ : T ⟶ pullback (i ≫ f) f) :
    φ ≫ L.action i =
      (L.mul (φ ≫ actionSource f i)
        (GoodReductionJacobian.schemeHomOverComp φ rfl (L.actionFstPoint i))
        (GoodReductionJacobian.schemeHomOverComp φ rfl (L.actionSndPoint i))).1 :=
  congrArg Subtype.val (L.mul_natural _ _ φ rfl (L.actionFstPoint i) (L.actionSndPoint i))

theorem comp_action' {T : Scheme.{u}} (φ : T ⟶ pullback (i ≫ f) f) (t : T ⟶ Spec (CommRingCat.of R))
    (ht : φ ≫ actionSource f i = t) :
    φ ≫ L.action i =
      (L.mul t ⟨φ ≫ pullback.fst (i ≫ f) f ≫ i, by rw [← ht, Category.assoc, Category.assoc, pullback.condition]⟩
        ⟨φ ≫ pullback.snd (i ≫ f) f, by rw [← ht, Category.assoc]⟩).1 := by
  rw [comp_action L i φ]
  exact mul_val_congr L ht _ _ _ _ _ _

def shearHom : pullback (i ≫ f) f ⟶ pullback (i ≫ f) f :=
  pullback.lift (pullback.fst (i ≫ f) f) (L.action i)
    (by rw [L.action_over]; exact pullback.condition)

def shearInv : pullback (i ≫ f) f ⟶ pullback (i ≫ f) f :=
  pullback.lift (pullback.fst (i ≫ f) f)
    (L.mul (actionSource f i) (L.inv (actionSource f i) (L.actionFstPoint i)) (L.actionSndPoint i)).1
    (by rw [(L.mul (actionSource f i) _ _).2]; exact pullback.condition)

@[scoped simp] theorem shearHom_fst : shearHom L i ≫ pullback.fst (i ≫ f) f = pullback.fst (i ≫ f) f := pullback.lift_fst _ _ _
@[scoped simp] theorem shearHom_snd : shearHom L i ≫ pullback.snd (i ≫ f) f = L.action i := pullback.lift_snd _ _ _
@[scoped simp] theorem shearInv_fst : shearInv L i ≫ pullback.fst (i ≫ f) f = pullback.fst (i ≫ f) f := pullback.lift_fst _ _ _
@[scoped simp] theorem shearInv_snd : shearInv L i ≫ pullback.snd (i ≫ f) f =
    (L.mul (actionSource f i) (L.inv (actionSource f i) (L.actionFstPoint i)) (L.actionSndPoint i)).1 :=
  pullback.lift_snd _ _ _

theorem shearHom_src : shearHom L i ≫ actionSource f i = actionSource f i := by
  show shearHom L i ≫ pullback.snd (i ≫ f) f ≫ f = pullback.snd (i ≫ f) f ≫ f
  rw [← Category.assoc, shearHom_snd, L.action_over]

theorem shearInv_src : shearInv L i ≫ actionSource f i = actionSource f i := by
  show shearInv L i ≫ pullback.snd (i ≫ f) f ≫ f = pullback.snd (i ≫ f) f ≫ f
  rw [← Category.assoc, shearInv_snd, (L.mul (actionSource f i) _ _).2]

def shear : pullback (i ≫ f) f ≅ pullback (i ≫ f) f where
  hom := shearHom L i
  inv := shearInv L i
  hom_inv_id := by
    have ha : GoodReductionJacobian.schemeHomOverComp (shearHom L i) (shearHom_src L i) (L.actionFstPoint i) =
        L.actionFstPoint i := Subtype.ext (by
          show shearHom L i ≫ pullback.fst (i ≫ f) f ≫ i = pullback.fst (i ≫ f) f ≫ i
          rw [← Category.assoc, shearHom_fst])
    have hb : GoodReductionJacobian.schemeHomOverComp (shearHom L i) (shearHom_src L i) (L.actionSndPoint i) =
        L.mul (actionSource f i) (L.actionFstPoint i) (L.actionSndPoint i) :=
      Subtype.ext ((shearHom_snd L i).trans (L.action_def i))
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, shearInv_fst, shearHom_fst]
    · rw [Category.id_comp, Category.assoc, shearInv_snd]
      have := congrArg Subtype.val (L.mul_natural _ _ (shearHom L i) (shearHom_src L i)
        (L.inv (actionSource f i) (L.actionFstPoint i)) (L.actionSndPoint i))
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
      rw [this, inv_natural, ha, hb, ← L.mul_assoc, L.inv_mul_cancel, L.one_mul]
      rfl
  inv_hom_id := by
    have ha : GoodReductionJacobian.schemeHomOverComp (shearInv L i) (shearInv_src L i) (L.actionFstPoint i) =
        L.actionFstPoint i := Subtype.ext (by
          show shearInv L i ≫ pullback.fst (i ≫ f) f ≫ i = pullback.fst (i ≫ f) f ≫ i
          rw [← Category.assoc, shearInv_fst])
    have hb : GoodReductionJacobian.schemeHomOverComp (shearInv L i) (shearInv_src L i) (L.actionSndPoint i) =
        L.mul (actionSource f i) (L.inv (actionSource f i) (L.actionFstPoint i)) (L.actionSndPoint i) :=
      Subtype.ext (shearInv_snd L i)
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, shearHom_fst, shearInv_fst]
    · rw [Category.id_comp, Category.assoc, shearHom_snd, L.action_def]
      have := congrArg Subtype.val (L.mul_natural _ _ (shearInv L i) (shearInv_src L i)
        (L.actionFstPoint i) (L.actionSndPoint i))
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
      rw [this, ha, hb, ← L.mul_assoc, L.mul_inv_cancel, L.one_mul]
      rfl

end SubgroupActionShear
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_action_shear_and_equivalence_of_isClosedImmersion.SubgroupActionShear"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_action_shear_and_equivalence_of_isClosedImmersion.SubgroupActionShear"

open SubgroupActionShear GoodReductionJacobian.RelativeGroupLaw in
theorem solution
    {R : Type u} [CommRing R] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw R (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    L.action i ≫ f = CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ f ∧
    (∃ σ : CategoryTheory.Limits.pullback (i ≫ f) f ≅ CategoryTheory.Limits.pullback (i ≫ f) f,
      σ.hom ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = L.action i ∧
      σ.hom ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) f = CategoryTheory.Limits.pullback.fst (i ≫ f) f) ∧
    (∀ {T : Scheme.{u}} (a b : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) f),
      a ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = b ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f → a ≫ L.action i = b ≫ L.action i → a = b) ∧
    (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ G =>
      ∃ φ : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) f, φ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = x ∧ φ ≫ L.action i = y) := by
  refine ⟨L.action_over i, ⟨shear L i, shearHom_snd L i, shearHom_fst L i⟩, ?_, ?_⟩
  ·
    intro T a b hs ht
    apply pullback.hom_ext _ hs

    let t : T ⟶ Spec (CommRingCat.of R) := a ≫ actionSource f i
    have hbt : b ≫ actionSource f i = t := by
      show b ≫ pullback.snd (i ≫ f) f ≫ f = a ≫ pullback.snd (i ≫ f) f ≫ f
      rw [← Category.assoc, ← hs, Category.assoc]
    rw [comp_action' L i a t rfl, comp_action' L i b t hbt] at ht
    letI := L.pointGroup t
    have hx : (⟨b ≫ pullback.snd (i ≫ f) f, by rw [← hbt, Category.assoc]⟩ : SchemeHomOver t f) =
        ⟨a ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc]⟩ := Subtype.ext hs.symm
    rw [hx] at ht
    have := mul_right_cancel (G := SchemeHomOver t f) (Subtype.ext ht)
    have h1 : (a ≫ pullback.fst (i ≫ f) f) ≫ i = (b ≫ pullback.fst (i ≫ f) f) ≫ i := by
      simpa only [Category.assoc] using congrArg Subtype.val this
    exact (cancel_mono i).mp h1
  ·
    intro T
    refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    ·
      refine ⟨pullback.lift (LN.one (x ≫ f)).1 x (LN.one (x ≫ f)).2, pullback.lift_snd _ _ _, ?_⟩
      rw [comp_action' L i _ (x ≫ f) (by
        show pullback.lift (LN.one (x ≫ f)).1 x (LN.one (x ≫ f)).2 ≫ pullback.snd (i ≫ f) f ≫ f = x ≫ f
        rw [← Category.assoc, pullback.lift_snd])]
      have key : L.mul (x ≫ f) (NeronModelInfra.schemeHomOverComp (LN.one (x ≫ f)) ⟨i, rfl⟩) ⟨x, rfl⟩ = ⟨x, rfl⟩ := by
        rw [hom_one L i LN hi, L.one_mul]
      refine Eq.trans ?_ (congrArg Subtype.val key)
      congr 2 <;> apply Subtype.ext
      · show pullback.lift (LN.one (x ≫ f)).1 x _ ≫ pullback.fst (i ≫ f) f ≫ i = (LN.one (x ≫ f)).1 ≫ i
        rw [← Category.assoc, pullback.lift_fst]
      · exact pullback.lift_snd _ _ _
    ·
      obtain ⟨φ, rfl, rfl⟩ := hxy
      let t : T ⟶ Spec (CommRingCat.of R) := φ ≫ actionSource f i
      let n : SchemeHomOver t (i ≫ f) := ⟨φ ≫ pullback.fst (i ≫ f) f, by
        show (φ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = φ ≫ pullback.snd (i ≫ f) f ≫ f
        rw [Category.assoc, pullback.condition]⟩
      let x : SchemeHomOver t f := ⟨φ ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc]⟩
      have hact : φ ≫ L.action i = (L.mul t (NeronModelInfra.schemeHomOverComp n ⟨i, rfl⟩) x).1 :=
        (comp_action' L i φ t rfl).trans (mul_val_congr L rfl _ _ _ _ _ _)
      refine ⟨pullback.lift (LN.inv t n).1 (φ ≫ L.action i)
        (by rw [(LN.inv t n).2, Category.assoc, L.action_over]), pullback.lift_snd _ _ _, ?_⟩
      have hsrc : pullback.lift (LN.inv t n).1 (φ ≫ L.action i)
          (by rw [(LN.inv t n).2, Category.assoc, L.action_over]) ≫ actionSource f i = t := by
        show _ ≫ pullback.snd (i ≫ f) f ≫ f = t
        rw [← Category.assoc, pullback.lift_snd, Category.assoc, L.action_over]
      rw [comp_action' L i _ t hsrc]
      letI := L.pointGroup t
      have key : L.mul t (NeronModelInfra.schemeHomOverComp (LN.inv t n) ⟨i, rfl⟩)
          (L.mul t (NeronModelInfra.schemeHomOverComp n ⟨i, rfl⟩) x) = x := by
        rw [hom_inv L i LN hi, ← L.mul_assoc, L.inv_mul_cancel, L.one_mul]
      refine Eq.trans ?_ (congrArg Subtype.val key)
      congr 2 <;> apply Subtype.ext
      · show pullback.lift (LN.inv t n).1 (φ ≫ L.action i) _ ≫ pullback.fst (i ≫ f) f ≫ i = (LN.inv t n).1 ≫ i
        rw [← Category.assoc, pullback.lift_fst]
      · show pullback.lift (LN.inv t n).1 (φ ≫ L.action i) _ ≫ pullback.snd (i ≫ f) f = (L.mul t _ x).1
        rw [pullback.lift_snd, hact]
    ·
      obtain ⟨φ, rfl, rfl⟩ := hxy
      obtain ⟨ψ, hψ, rfl⟩ := hyz
      let t : T ⟶ Spec (CommRingCat.of R) := φ ≫ actionSource f i
      let n₁ : SchemeHomOver t (i ≫ f) := ⟨φ ≫ pullback.fst (i ≫ f) f, by
        show (φ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = φ ≫ pullback.snd (i ≫ f) f ≫ f
        rw [Category.assoc, pullback.condition]⟩
      let x : SchemeHomOver t f := ⟨φ ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc]⟩
      have hψt : ψ ≫ actionSource f i = t := by
        show ψ ≫ pullback.snd (i ≫ f) f ≫ f = t
        rw [← Category.assoc, hψ, Category.assoc, L.action_over]
      let n₂ : SchemeHomOver t (i ≫ f) := ⟨ψ ≫ pullback.fst (i ≫ f) f, by
        rw [← hψt]
        show (ψ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = ψ ≫ pullback.snd (i ≫ f) f ≫ f
        rw [Category.assoc, pullback.condition]⟩
      have hact1 : φ ≫ L.action i = (L.mul t (NeronModelInfra.schemeHomOverComp n₁ ⟨i, rfl⟩) x).1 :=
        (comp_action' L i φ t rfl).trans (mul_val_congr L rfl _ _ _ _ _ _)
      have hact2 : ψ ≫ L.action i = (L.mul t (NeronModelInfra.schemeHomOverComp n₂ ⟨i, rfl⟩)
          (L.mul t (NeronModelInfra.schemeHomOverComp n₁ ⟨i, rfl⟩) x)).1 := by
        rw [comp_action' L i ψ t hψt]
        congr 2
        apply Subtype.ext
        show ψ ≫ pullback.snd (i ≫ f) f = _
        rw [hψ, hact1]
      refine ⟨pullback.lift (LN.mul t n₂ n₁).1 (φ ≫ pullback.snd (i ≫ f) f)
        (by rw [(LN.mul t n₂ n₁).2, Category.assoc]), pullback.lift_snd _ _ _, ?_⟩
      have hsrc : pullback.lift (LN.mul t n₂ n₁).1 (φ ≫ pullback.snd (i ≫ f) f)
          (by rw [(LN.mul t n₂ n₁).2, Category.assoc]) ≫ actionSource f i = t := by
        show _ ≫ pullback.snd (i ≫ f) f ≫ f = t
        rw [← Category.assoc, pullback.lift_snd, Category.assoc]
      rw [comp_action' L i _ t hsrc, hact2, ← L.mul_assoc, ← hi]
      congr 2 <;> apply Subtype.ext
      · show pullback.lift (LN.mul t n₂ n₁).1 _ _ ≫ pullback.fst (i ≫ f) f ≫ i = (LN.mul t n₂ n₁).1 ≫ i
        rw [← Category.assoc, pullback.lift_fst]
      · exact pullback.lift_snd _ _ _

end S_GoodReductionJacobian_RelativeGroupLaw_action_shear_and_equivalence_of_isClosedImmersion
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.action_shear_and_equivalence_of_isClosedImmersion
    {R : Type u} [CommRing R] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw R (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    L.action i ≫ f = CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ f ∧
    (∃ σ : CategoryTheory.Limits.pullback (i ≫ f) f ≅ CategoryTheory.Limits.pullback (i ≫ f) f,
      σ.hom ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = L.action i ∧
      σ.hom ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) f = CategoryTheory.Limits.pullback.fst (i ≫ f) f) ∧
    (∀ {T : Scheme.{u}} (a b : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) f),
      a ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = b ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f → a ≫ L.action i = b ≫ L.action i → a = b) ∧
    (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ G =>
      ∃ φ : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) f, φ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) f = x ∧ φ ≫ L.action i = y) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_action_shear_and_equivalence_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_etale_opensInclusion_comp_of_formallyUnramified_stalkMap_of_smoothOfRelativeDimension

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace UnramifiedOfStalkMap

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

lemma appLE_comp_algebraMap_basicOpen {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (r : Γ(X, V)) :
    (algebraMap Γ(X, V) Γ(X, X.basicOpen r)).comp (f.appLE U V e).hom =
      (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans e)).hom := by
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.appLE_map]

lemma mem_basicOpen_of_not_mem {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hx : x ∈ V)
    (r : Γ(X, V)) (hr : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ X.basicOpen r := by
  set_option backward.isDefEq.respectTransparency false in
  rwa [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
      ← hV.fromSpec_preimage_basicOpen, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
      IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec] at hr

set_option backward.isDefEq.respectTransparency false in

lemma isUnramifiedAt_of_formallyUnramified_stalkMap {x : X} (U : Y.Opens)
    (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (H : (f.stalkMap x).hom.FormallyUnramified) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  letI := (f.appLE U V hVU).hom.toAlgebra
  let p := (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).1).symm⟩
  letI := Localization.AtPrime.algebraOfLiesOver p q
  have h1 : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) := by
    rw [← RingHom.formallyUnramified_algebraMap]
    exact (RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)).mp H
  have h2 : Algebra.FormallyUnramified Γ(Y, U) (Localization.AtPrime p) :=
    .of_isLocalization p.primeCompl
  exact Algebra.FormallyUnramified.comp Γ(Y, U) (Localization.AtPrime p) (Localization.AtPrime q)

set_option backward.isDefEq.respectTransparency false in

lemma exists_basicOpen_formallyUnramified_appLE [LocallyOfFiniteType f] {x : X} (U : Y.Opens)
    (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (H : (f.stalkMap x).hom.FormallyUnramified) :
    ∃ r : Γ(X, V), x ∈ X.basicOpen r ∧
      (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans hVU)).hom.FormallyUnramified := by
  have := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    isUnramifiedAt_of_formallyUnramified_stalkMap f U hU V hV hVU hx H
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := Γ(Y, U))
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  refine ⟨r, mem_basicOpen_of_not_mem hV hx r hrx, ?_⟩
  have := hV.isLocalization_basicOpen r
  rw [← RingHom.formallyUnramified_algebraMap] at hr
  rw [← appLE_comp_algebraMap_basicOpen f hVU r]
  convert RingHom.FormallyUnramified.respectsIso.1 _
      (IsLocalization.algEquiv (.powers r) (Localization.Away r) Γ(X, X.basicOpen r)).toRingEquiv hr
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe,
    IsScalarTower.algebraMap_apply Γ(Y, U) Γ(X, V) (Localization.Away r), AlgEquiv.commutes,
    RingHom.algebraMap_toAlgebra]

end UnramifiedOfStalkMap

open UnramifiedOfStalkMap in
theorem solution
    {k : Type u} [Field k] {X Y : Scheme.{u}} (n : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension n fX] [SmoothOfRelativeDimension n fY]
    (φ : X ⟶ Y) (hφ : φ ≫ fY = fX) (x : X) (hx : (φ.stalkMap x).hom.FormallyUnramified) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ φ) := by
  subst hφ
  have hsY : Smooth fY := SmoothOfRelativeDimension.smooth n fY
  have hsX : Smooth (φ ≫ fY) := SmoothOfRelativeDimension.smooth n (φ ≫ fY)
  have : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ fY

  obtain ⟨U', hU', U₂, hU₂, hxU₂, e₂, hS⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := fY) (φ x)

  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) hxU₂ (U₂.2.preimage φ.continuous)
  obtain ⟨r, hxr, hur⟩ := exists_basicOpen_formallyUnramified_appLE φ U₂ hU₂ V hV hVU hxV hx

  have hV₃ : IsAffineOpen (X.basicOpen r) := hV.basicOpen r
  have e₃ : X.basicOpen r ≤ (φ ≫ fY) ⁻¹ᵁ U' := by
    rw [Scheme.Hom.comp_preimage]
    exact ((X.basicOpen_le r).trans hVU).trans (Scheme.Hom.preimage_mono φ e₂)
  have hloc := HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) (φ ≫ fY) inferInstance
    ⟨U', hU'⟩ ⟨X.basicOpen r, hV₃⟩ e₃
  obtain ⟨s, hs, hsP⟩ := (RingHom.locally_iff_isLocalization
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso _).mp hloc

  obtain ⟨t, hts, htx⟩ : ∃ t ∈ s, t ∉ (hV₃.primeIdealOf ⟨x, hxr⟩).asIdeal := by
    by_contra! h
    have : Ideal.span (↑s : Set Γ(X, X.basicOpen r)) ≤ (hV₃.primeIdealOf ⟨x, hxr⟩).asIdeal :=
      Ideal.span_le.mpr h
    rw [hs, top_le_iff] at this
    exact (hV₃.primeIdealOf ⟨x, hxr⟩).isPrime.ne_top this
  have hxt : x ∈ X.basicOpen t := mem_basicOpen_of_not_mem hV₃ hxr t htx
  have hV₄ : IsAffineOpen (X.basicOpen t) := hV₃.basicOpen t
  haveI := hV₃.isLocalization_basicOpen t

  have hT : (((φ ≫ fY).appLE U' (X.basicOpen t) ((X.basicOpen_le t).trans e₃)).hom)
      |>.IsStandardSmoothOfRelativeDimension n := by
    rw [← appLE_comp_algebraMap_basicOpen]
    exact hsP t hts _

  have e₄ : X.basicOpen t ≤ φ ⁻¹ᵁ U₂ := (X.basicOpen_le t).trans ((X.basicOpen_le r).trans hVU)
  have hU4 : (φ.appLE U₂ (X.basicOpen t) e₄).hom.FormallyUnramified := by
    rw [← appLE_comp_algebraMap_basicOpen φ ((X.basicOpen_le r).trans hVU) t]
    exact RingHom.FormallyUnramified.stableUnderComposition _ _ hur
      (RingHom.formallyUnramified_algebraMap.mpr (.of_isLocalization (.powers t)))

  have hEt : (φ.appLE U₂ (X.basicOpen t) e₄).hom.Etale := by
    algebraize [(fY.appLE U' U₂ e₂).hom, (φ.appLE U₂ (X.basicOpen t) e₄).hom,
      ((φ ≫ fY).appLE U' (X.basicOpen t) ((X.basicOpen_le t).trans e₃)).hom]
    have : IsScalarTower Γ(Spec (CommRingCat.of k), U') Γ(Y, U₂) Γ(X, X.basicOpen t) :=
      IsScalarTower.of_algebraMap_eq' (by
        simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE])
    exact Algebra.Etale.of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
      (R := Γ(Spec (CommRingCat.of k), U')) n

  refine ⟨X.basicOpen t, hxt, ?_⟩
  have : Etale (φ.resLE U₂ (X.basicOpen t) e₄) := by
    have : IsAffine _ := hU₂
    have : IsAffine _ := hV₄
    rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
    exact (RingHom.Etale.propertyIsLocal.respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso φ U₂ (X.basicOpen t) e₄)).mpr hEt
  rw [← Scheme.Hom.resLE_comp_ι φ e₄]
  infer_instance
end S_AlgebraicGeometry_exists_etale_opensInclusion_comp_of_formallyUnramified_stalkMap_of_smoothOfRelativeDimension
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_etale_opensInclusion_comp_of_formallyUnramified_stalkMap_of_smoothOfRelativeDimension
    {k : Type u} [Field k] {X Y : Scheme.{u}} (n : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension n fX] [SmoothOfRelativeDimension n fY]
    (φ : X ⟶ Y) (hφ : φ ≫ fY = fX) (x : X) (hx : (φ.stalkMap x).hom.FormallyUnramified) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ φ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_etale_opensInclusion_comp_of_formallyUnramified_stalkMap_of_smoothOfRelativeDimension.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian"

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc one mul_natural inv one_mul inv_mul_cancel mul actionSource actionFstPoint actionSndPoint action action_def actionFstPoint_coe actionSndPoint_coe"
namespace SpreadEtale
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {N : Scheme.{u}} {i : N ⟶ G} {S' : Scheme.{u}} {j' : S' ⟶ G}

abbrev P (f : G ⟶ Spec (CommRingCat.of k)) (i : N ⟶ G) (j' : S' ⟶ G) : Scheme.{u} :=
  pullback (i ≫ f) (j' ≫ f)

abbrev tP (f : G ⟶ Spec (CommRingCat.of k)) (i : N ⟶ G) (j' : S' ⟶ G) :
    P f i j' ⟶ Spec (CommRingCat.of k) :=
  pullback.snd (i ≫ f) (j' ≫ f) ≫ j' ≫ f

def act (L : RelativeGroupLaw k f) (i : N ⟶ G) (j' : S' ⟶ G) : P f i j' ⟶ G :=
  pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i

def fstPt (f : G ⟶ Spec (CommRingCat.of k)) (i : N ⟶ G) (j' : S' ⟶ G) : SchemeHomOver (tP f i j') (i ≫ f) :=
  ⟨pullback.fst (i ≫ f) (j' ≫ f), by rw [pullback.condition]⟩

def constPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) : SchemeHomOver t (i ≫ f) :=
  ⟨t ≫ n, by rw [Category.assoc, hn, Category.comp_id]⟩

def transl (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) : P f i j' ⟶ P f i j' :=
  pullback.lift (LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).1 (pullback.snd (i ≫ f) (j' ≫ f))
    ((LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).2)

def ltrans (L : RelativeGroupLaw k f) (g : Spec (CommRingCat.of k) ⟶ G) (hg : g ≫ f = 𝟙 _) : G ⟶ G :=
  (L.mul f ⟨f ≫ g, by rw [Category.assoc, hg, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1

def sec (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) : S' ⟶ P f i j' :=
  pullback.lift ((j' ≫ f) ≫ (LN.one (𝟙 _)).1) (𝟙 S')
    (by rw [Category.assoc, (LN.one (𝟙 _)).2, Category.comp_id, Category.id_comp])

@[scoped simp] theorem transl_fst (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) :
    transl LN j' n hn ≫ pullback.fst _ _ = (LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).1 :=
  pullback.lift_fst _ _ _

@[scoped simp] theorem transl_snd (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) : transl LN j' n hn ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem transl_comp_productStructureMap (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) : transl LN j' n hn ≫ tP f i j' = tP f i j' := by
  rw [← Category.assoc, transl_snd]

theorem ltrans_over (L : RelativeGroupLaw k f) (g : Spec (CommRingCat.of k) ⟶ G) (hg : g ≫ f = 𝟙 _) :
    ltrans L g hg ≫ f = f :=
  (L.mul f _ _).2

@[scoped simp] theorem sec_fst (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) :
    sec LN j' ≫ pullback.fst _ _ = (j' ≫ f) ≫ (LN.one (𝟙 _)).1 := pullback.lift_fst _ _ _

@[scoped simp] theorem sec_snd (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) :
    sec LN j' ≫ pullback.snd _ _ = 𝟙 S' := pullback.lift_snd _ _ _

end GoodReductionJacobian.RelativeGroupLaw.SpreadEtale
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian"

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc one mul_natural inv one_mul inv_mul_cancel mul actionSource actionFstPoint actionSndPoint action action_def actionFstPoint_coe actionSndPoint_coe"
namespace SpreadEtale
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {N : Scheme.{u}} {i : N ⟶ G} {S' : Scheme.{u}} {j' : S' ⟶ G}

theorem map_comp_actionSource (i : N ⟶ G) (j' : S' ⟶ G) :
    pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ actionSource f i =
      tP f i j' := by
  show pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.snd (i ≫ f) f ≫ f = pullback.snd (i ≫ f) (j' ≫ f) ≫ j' ≫ f
  rw [← Category.assoc, pullback.lift_snd, Category.assoc]

theorem act_eq (L : RelativeGroupLaw k f) (i : N ⟶ G) (j' : S' ⟶ G) :
    act L i j' = (L.mul (tP f i j')
      ⟨pullback.fst _ _ ≫ i, by simp only [Category.assoc, pullback.condition]⟩
      ⟨pullback.snd _ _ ≫ j', Category.assoc _ _ _⟩).1 := by
  rw [act, action_def]
  have h := L.mul_natural (actionSource f i) (tP f i j')
    (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _))
    (map_comp_actionSource i j') (L.actionFstPoint i) (L.actionSndPoint i)
  have h1 := congrArg Subtype.val h
  rw [schemeHomOverComp_coe] at h1
  rw [h1]
  congr 2
  · apply Subtype.ext
    rw [schemeHomOverComp_coe, actionFstPoint_coe, ← Category.assoc, pullback.lift_fst, Category.comp_id]
  · apply Subtype.ext
    rw [schemeHomOverComp_coe, actionSndPoint_coe, pullback.lift_snd]

theorem act_over (L : RelativeGroupLaw k f) (i : N ⟶ G) (j' : S' ⟶ G) : act L i j' ≫ f = tP f i j' := by
  rw [act_eq]; exact (L.mul _ _ _).2

theorem transl_comp_act (L : RelativeGroupLaw k f) (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G)
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _) :
    transl LN j' n hn ≫ act L i j' = act L i j' ≫ ltrans L (n ≫ i) (by rw [Category.assoc]; exact hn) := by

  have lhs : transl LN j' n hn ≫ act L i j' =
      (L.mul (tP f i j') ⟨(LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).1 ≫ i, by
          rw [Category.assoc, (LN.mul _ _ _).2]⟩
        ⟨pullback.snd _ _ ≫ j', Category.assoc _ _ _⟩).1 := by
    rw [act_eq]
    have h := L.mul_natural (tP f i j') (tP f i j') (transl LN j' n hn) (transl_comp_productStructureMap LN j' n hn)
      ⟨pullback.fst _ _ ≫ i, by simp only [Category.assoc, pullback.condition]⟩
      ⟨pullback.snd _ _ ≫ j', Category.assoc _ _ _⟩
    have h1 := congrArg Subtype.val h
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
    rw [h1]
    congr 2
    · apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, transl_fst]
    · apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, transl_snd]

  have hpush : (⟨(LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).1 ≫ i, by
          rw [Category.assoc, (LN.mul _ _ _).2]⟩ : SchemeHomOver (tP f i j') f) =
      L.mul (tP f i j') ⟨(tP f i j' ≫ n) ≫ i, by simp only [Category.assoc, hn, Category.comp_id]⟩
        ⟨pullback.fst _ _ ≫ i, by simp only [Category.assoc, pullback.condition]⟩ := by
    have h := hi (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')
    have h1 := congrArg Subtype.val h
    apply Subtype.ext
    exact h1

  have rhs : act L i j' ≫ ltrans L (n ≫ i) (by rw [Category.assoc]; exact hn) =
      (L.mul (tP f i j') ⟨tP f i j' ≫ n ≫ i, by simp only [Category.assoc, hn, Category.comp_id]⟩
        ⟨act L i j', act_over L i j'⟩).1 := by
    rw [ltrans]
    have h := L.mul_natural f (tP f i j') (act L i j') (act_over L i j')
      ⟨f ≫ n ≫ i, by simp only [Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩
    have h1 := congrArg Subtype.val h
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
    rw [h1]
    congr 2
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, act_over]
  rw [lhs, rhs, hpush]
  have hact : (⟨act L i j', act_over L i j'⟩ : SchemeHomOver (tP f i j') f) =
      L.mul (tP f i j') ⟨pullback.fst _ _ ≫ i, by simp only [Category.assoc, pullback.condition]⟩
        ⟨pullback.snd _ _ ≫ j', Category.assoc _ _ _⟩ := by
    apply Subtype.ext; exact act_eq L i j'
  rw [hact, L.mul_assoc]
  rfl

end GoodReductionJacobian.RelativeGroupLaw.SpreadEtale
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc one mul_natural inv one_mul inv_mul_cancel mul actionSource actionFstPoint actionSndPoint action action_def actionFstPoint_coe actionSndPoint_coe"
namespace SpreadEtale
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {N : Scheme.{u}} {i : N ⟶ G} {S' : Scheme.{u}} {j' : S' ⟶ G}

theorem constPt_eq_comp {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) :
    constPt t n hn = GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) (⟨n, hn⟩ : SchemeHomOver (𝟙 _) (i ≫ f)) := rfl

theorem comp_transl_eq_lift (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G)
    (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _)
    (ζ : Spec (CommRingCat.of k) ⟶ P f i j') (hζ : ζ ≫ tP f i j' = 𝟙 _)
    (h1 : LN.mul (𝟙 _) ⟨n, hn⟩ ⟨ζ ≫ pullback.fst _ _, by
        rw [Category.assoc, pullback.condition]; exact hζ⟩ = LN.one (𝟙 _)) :
    ζ ≫ transl LN j' n hn = pullback.lift (LN.one (𝟙 _)).1 (ζ ≫ pullback.snd _ _)
      (by rw [(LN.one _).2, Category.assoc]; exact hζ.symm) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, transl_fst]
    have h := LN.mul_natural (tP f i j') (𝟙 _) ζ hζ (constPt (tP f i j') n hn) (fstPt f i j')
    have h2 := congrArg Subtype.val h
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
    rw [h2, ← h1]
    congr 2
    · apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe]
      show ζ ≫ tP f i j' ≫ n = n
      rw [← Category.assoc, hζ, Category.id_comp]
  · rw [pullback.lift_snd, Category.assoc, transl_snd]

theorem transl_comp_transl (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G)
    (n₁ : Spec (CommRingCat.of k) ⟶ N) (hn₁ : n₁ ≫ i ≫ f = 𝟙 _)
    (n₂ : Spec (CommRingCat.of k) ⟶ N) (hn₂ : n₂ ≫ i ≫ f = 𝟙 _) :
    transl LN j' n₁ hn₁ ≫ transl LN j' n₂ hn₂ =
      transl LN j' (LN.mul (𝟙 _) ⟨n₂, hn₂⟩ ⟨n₁, hn₁⟩).1 (LN.mul (𝟙 _) ⟨n₂, hn₂⟩ ⟨n₁, hn₁⟩).2 := by
  apply pullback.hom_ext
  · rw [Category.assoc, transl_fst, transl_fst]

    have h := LN.mul_natural (tP f i j') (tP f i j') (transl LN j' n₁ hn₁) (transl_comp_productStructureMap LN j' n₁ hn₁)
      (constPt (tP f i j') n₂ hn₂) (fstPt f i j')
    have h2 := congrArg Subtype.val h
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
    rw [h2]
    have e1 : GoodReductionJacobian.schemeHomOverComp (transl LN j' n₁ hn₁) (transl_comp_productStructureMap LN j' n₁ hn₁) (constPt (tP f i j') n₂ hn₂) =
        constPt (tP f i j') n₂ hn₂ := by
      apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe]
      show transl LN j' n₁ hn₁ ≫ tP f i j' ≫ n₂ = tP f i j' ≫ n₂
      rw [← Category.assoc, transl_comp_productStructureMap]
    have e2 : GoodReductionJacobian.schemeHomOverComp (transl LN j' n₁ hn₁) (transl_comp_productStructureMap LN j' n₁ hn₁) (fstPt f i j') =
        LN.mul (tP f i j') (constPt (tP f i j') n₁ hn₁) (fstPt f i j') := by
      apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe]
      exact transl_fst LN j' n₁ hn₁
    rw [e1, e2, ← LN.mul_assoc]
    congr 2

    have h3 := LN.mul_natural (𝟙 _) (tP f i j') (tP f i j') (Category.comp_id _) ⟨n₂, hn₂⟩ ⟨n₁, hn₁⟩
    rw [constPt_eq_comp, constPt_eq_comp, ← h3]
    rfl
  · rw [Category.assoc, transl_snd, transl_snd, transl_snd]

theorem transl_one (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) :
    transl LN j' (LN.one (𝟙 _)).1 (LN.one (𝟙 _)).2 = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [transl_fst, Category.id_comp]
    have : constPt (tP f i j') (LN.one (𝟙 _)).1 (LN.one (𝟙 _)).2 = LN.one (tP f i j') := by
      rw [constPt_eq_comp]
      exact LN.one_natural (𝟙 _) (tP f i j') (tP f i j') (Category.comp_id _)
    rw [this, LN.one_mul]
    rfl
  · rw [transl_snd, Category.id_comp]

theorem isIso_transl (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G)
    (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _) : IsIso (transl LN j' n hn) := by
  refine ⟨⟨transl LN j' (LN.inv (𝟙 _) ⟨n, hn⟩).1 (LN.inv (𝟙 _) ⟨n, hn⟩).2, ?_, ?_⟩⟩
  · rw [transl_comp_transl]
    have h : LN.mul (𝟙 _) ⟨(LN.inv (𝟙 _) ⟨n, hn⟩).1, (LN.inv (𝟙 _) ⟨n, hn⟩).2⟩ ⟨n, hn⟩ = LN.one (𝟙 _) :=
      LN.inv_mul_cancel (𝟙 _) ⟨n, hn⟩
    have := transl_one LN j'
    revert this
    rw [← h]
    exact id
  · rw [transl_comp_transl]
    have h : LN.mul (𝟙 _) ⟨n, hn⟩ ⟨(LN.inv (𝟙 _) ⟨n, hn⟩).1, (LN.inv (𝟙 _) ⟨n, hn⟩).2⟩ = LN.one (𝟙 _) :=
      LN.mul_inv_cancel (𝟙 _) ⟨n, hn⟩
    have := transl_one LN j'
    revert this
    rw [← h]
    exact id

theorem ltrans_comp_ltrans (L : RelativeGroupLaw k f) (g₁ : Spec (CommRingCat.of k) ⟶ G) (hg₁ : g₁ ≫ f = 𝟙 _)
    (g₂ : Spec (CommRingCat.of k) ⟶ G) (hg₂ : g₂ ≫ f = 𝟙 _) :
    ltrans L g₁ hg₁ ≫ ltrans L g₂ hg₂ = ltrans L (L.mul (𝟙 _) ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩).1 (L.mul (𝟙 _) ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩).2 := by
  change ltrans L g₁ hg₁ ≫ (L.mul f ⟨f ≫ g₂, by rw [Category.assoc, hg₂, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 =
    (L.mul f ⟨f ≫ (L.mul (𝟙 _) ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩).1, by rw [Category.assoc, (L.mul _ _ _).2, Category.comp_id]⟩
      ⟨𝟙 G, Category.id_comp _⟩).1
  have h := L.mul_natural f f (ltrans L g₁ hg₁) (ltrans_over L g₁ hg₁)
    ⟨f ≫ g₂, by rw [Category.assoc, hg₂, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩
  have h2 := congrArg Subtype.val h
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
  rw [h2]
  have e1 : GoodReductionJacobian.schemeHomOverComp (ltrans L g₁ hg₁) (ltrans_over L g₁ hg₁)
      (⟨f ≫ g₂, by rw [Category.assoc, hg₂, Category.comp_id]⟩ : SchemeHomOver f f) =
      ⟨f ≫ g₂, by rw [Category.assoc, hg₂, Category.comp_id]⟩ := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, ltrans_over]
  have e2 : GoodReductionJacobian.schemeHomOverComp (ltrans L g₁ hg₁) (ltrans_over L g₁ hg₁)
      (⟨𝟙 G, Category.id_comp _⟩ : SchemeHomOver f f) =
      L.mul f ⟨f ≫ g₁, by rw [Category.assoc, hg₁, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩ := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, Category.comp_id]
    rfl
  rw [e1, e2, ← L.mul_assoc]
  congr 2
  have h3 := L.mul_natural (𝟙 _) f f (Category.comp_id _) ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩
  apply Subtype.ext
  exact (congrArg Subtype.val h3).symm

theorem ltrans_one (L : RelativeGroupLaw k f) : ltrans L (L.one (𝟙 _)).1 (L.one (𝟙 _)).2 = 𝟙 G := by
  rw [ltrans]
  have : (⟨f ≫ (L.one (𝟙 _)).1, by rw [Category.assoc, (L.one _).2, Category.comp_id]⟩ : SchemeHomOver f f) = L.one f := by
    have := L.one_natural (𝟙 _) f f (Category.comp_id _)
    rw [← this]
    rfl
  rw [this, L.one_mul]

theorem isIso_ltrans (L : RelativeGroupLaw k f) (g : Spec (CommRingCat.of k) ⟶ G) (hg : g ≫ f = 𝟙 _) :
    IsIso (ltrans L g hg) := by
  refine ⟨⟨ltrans L (L.inv (𝟙 _) ⟨g, hg⟩).1 (L.inv (𝟙 _) ⟨g, hg⟩).2, ?_, ?_⟩⟩
  · rw [ltrans_comp_ltrans]
    have h : L.mul (𝟙 _) ⟨(L.inv (𝟙 _) ⟨g, hg⟩).1, (L.inv (𝟙 _) ⟨g, hg⟩).2⟩ ⟨g, hg⟩ = L.one (𝟙 _) :=
      L.inv_mul_cancel (𝟙 _) ⟨g, hg⟩
    have := ltrans_one L
    revert this
    rw [← h]
    exact id
  · rw [ltrans_comp_ltrans]
    have h : L.mul (𝟙 _) ⟨g, hg⟩ ⟨(L.inv (𝟙 _) ⟨g, hg⟩).1, (L.inv (𝟙 _) ⟨g, hg⟩).2⟩ = L.one (𝟙 _) :=
      L.mul_inv_cancel (𝟙 _) ⟨g, hg⟩
    have := ltrans_one L
    revert this
    rw [← h]
    exact id

end GoodReductionJacobian.RelativeGroupLaw.SpreadEtale
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian"

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc one mul_natural inv one_mul inv_mul_cancel mul actionSource actionFstPoint actionSndPoint action action_def actionFstPoint_coe actionSndPoint_coe"
namespace SpreadEtale
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {N : Scheme.{u}} {i : N ⟶ G} {S' : Scheme.{u}}

theorem main [IsAlgClosed k] (f : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)
    (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (j' : S' ⟶ G) [LocallyOfFiniteType (j' ≫ f)]
    (eS : Spec (CommRingCat.of k) ⟶ S') (heS : eS ≫ j' ≫ f = 𝟙 _)
    (W : (P f i j').Opens)
    (hzW : pullback.lift (LN.one (𝟙 _)).1 eS ((LN.one (𝟙 _)).2.trans heS.symm) (IsLocalRing.closedPoint k) ∈ W)
    (hW : Etale (W.ι ≫ act L i j')) :
    ∃ S₀ : S'.Opens, eS (IsLocalRing.closedPoint k) ∈ S₀ ∧
      Etale ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι ≫ act L i j') := by

  let KP := {n : Spec (CommRingCat.of k) ⟶ N // n ≫ i ≫ f = 𝟙 _}
  let piece : KP → (P f i j').Opens := fun n => (transl LN j' n.1 n.2) ⁻¹ᵁ W
  have exists_opens_agree_mem : ∀ n : KP, Etale ((piece n).ι ≫ act L i j') := by
    intro n
    haveI := isIso_transl LN j' n.1 n.2
    have hn' : (n.1 ≫ i) ≫ f = 𝟙 _ := by rw [Category.assoc]; exact n.2
    haveI := isIso_ltrans L (n.1 ≫ i) hn'
    have hTa := transl_comp_act L LN j' hi n.1 n.2
    have ha : act L i j' = transl LN j' n.1 n.2 ≫ act L i j' ≫ CategoryTheory.inv (ltrans L (n.1 ≫ i) hn') := by
      rw [← Category.assoc, hTa, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have e1 : (piece n).ι ≫ act L i j' =
        ((transl LN j' n.1 n.2) ∣_ W) ≫ (W.ι ≫ act L i j') ≫ CategoryTheory.inv (ltrans L (n.1 ≫ i) hn') := by
      show ((transl LN j' n.1 n.2) ⁻¹ᵁ W).ι ≫ act L i j' = _
      conv_lhs => rw [ha]
      rw [← Category.assoc, ← morphismRestrict_ι]
      simp only [Category.assoc]
    rw [e1]
    infer_instance
  let V : (P f i j').Opens := ⨆ n : KP, piece n
  have hV : Etale (V.ι ≫ act L i j') := by
    rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale) (fun n : KP => V.ι ⁻¹ᵁ piece n)
      (by rw [← Scheme.Hom.preimage_iSup]; exact V.ι_preimage_self)]
    intro n
    rw [← Category.assoc, ← Scheme.Opens.isoOfLE_hom_ι (le_iSup piece n), Category.assoc]
    infer_instance

  let S₀ : S'.Opens := (sec LN j') ⁻¹ᵁ W
  have hsec : eS ≫ sec LN j' = pullback.lift (LN.one (𝟙 _)).1 eS ((LN.one (𝟙 _)).2.trans heS.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, sec_fst, pullback.lift_fst, ← Category.assoc, heS, Category.id_comp]
    · rw [Category.assoc, sec_snd, pullback.lift_snd, Category.comp_id]
  refine ⟨S₀, ?_, ?_⟩
  · show (sec LN j') (eS (IsLocalRing.closedPoint k)) ∈ W
    rw [← Scheme.Hom.comp_apply, hsec]; exact hzW

  have hle : pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀ ≤ V := by
    haveI : JacobsonSpace (P f i j') := LocallyOfFiniteType.jacobsonSpace (tP f i j')
    intro z hz
    by_contra hzV
    obtain ⟨z₀, ⟨hz₀, hz₀V⟩, hz₀c⟩ := nonempty_inter_closedPoints (X := P f i j')
      (Z := ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀ : (P f i j').Opens) : Set (P f i j')) ∩ (V : Set (P f i j'))ᶜ)
      ⟨z, hz, hzV⟩ ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).2.isLocallyClosed.inter V.2.isClosed_compl.isLocallyClosed)
    apply hz₀V

    let ζ := pointOfClosedPoint (tP f i j') z₀ hz₀c
    have hζ : ζ ≫ tP f i j' = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    have hm : (ζ ≫ pullback.fst _ _) ≫ i ≫ f = 𝟙 _ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]; exact hζ
    let mPt : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f) := ⟨ζ ≫ pullback.fst _ _, by simpa using hm⟩
    let nPt := LN.inv (𝟙 _) mPt
    have hn : nPt.1 ≫ i ≫ f = 𝟙 _ := by simpa using nPt.2
    have h1 : LN.mul (𝟙 _) ⟨nPt.1, by simpa using hn⟩ mPt = LN.one (𝟙 _) := by
      rw [show (⟨nPt.1, by simpa using hn⟩ : SchemeHomOver (𝟙 _) (i ≫ f)) = nPt from Subtype.ext rfl]
      exact LN.inv_mul_cancel _ _
    have hT := comp_transl_eq_lift LN j' nPt.1 hn ζ hζ h1

    show z₀ ∈ ((⨆ n : KP, piece n : (P f i j').Opens) : Set (P f i j'))
    refine SetLike.mem_coe.mpr (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨nPt.1, hn⟩, ?_⟩)
    show (transl LN j' nPt.1 hn) z₀ ∈ W
    have hsec' : ζ ≫ pullback.snd _ _ ≫ sec LN j' = ζ ≫ transl LN j' nPt.1 hn := by
      rw [hT]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, sec_fst, pullback.lift_fst, ← Category.assoc, ← Category.assoc,
          show (ζ ≫ pullback.snd (i ≫ f) (j' ≫ f)) ≫ j' ≫ f = 𝟙 _ from hζ, Category.id_comp]
      · rw [Category.assoc, Category.assoc, sec_snd, pullback.lift_snd, Category.comp_id]
    have : (transl LN j' nPt.1 hn) z₀ = (sec LN j') ((pullback.snd (i ≫ f) (j' ≫ f)) z₀) := by
      rw [← pointOfClosedPoint_apply (tP f i j') z₀ hz₀c (IsLocalRing.closedPoint k)]
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hsec']
    rw [this]
    exact hz₀
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc]
  infer_instance

end GoodReductionJacobian.RelativeGroupLaw.SpreadEtale
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S' : Scheme.{u}) (j' : S' ⟶ G) [LocallyOfFiniteType (j' ≫ f)]
    (eS : Spec (CommRingCat.of k) ⟶ S') (heS : eS ≫ j' ≫ f = 𝟙 _)
    (W : (pullback (i ≫ f) (j' ≫ f)).Opens)
    (hzW : pullback.lift (LN.one (𝟙 _)).1 eS ((LN.one (𝟙 _)).2.trans heS.symm) (IsLocalRing.closedPoint k) ∈ W)
    (hW : Etale (W.ι ≫ (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))) :
    ∃ S₀ : S'.Opens, eS (IsLocalRing.closedPoint k) ∈ S₀ ∧
      Etale ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι ≫ (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) :=
  GoodReductionJacobian.RelativeGroupLaw.SpreadEtale.main f L i LN hi j' eS heS W hzW hW

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.GoodReductionJacobian.RelativeGroupLaw.SpreadEtale"
end S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_opens_etale_preimage_snd_action_of_etale_nhds
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S' : Scheme.{u}) (j' : S' ⟶ G) [LocallyOfFiniteType (j' ≫ f)]
    (eS : Spec (CommRingCat.of k) ⟶ S') (heS : eS ≫ j' ≫ f = 𝟙 _)
    (W : (pullback (i ≫ f) (j' ≫ f)).Opens)
    (hzW : pullback.lift (LN.one (𝟙 _)).1 eS ((LN.one (𝟙 _)).2.trans heS.symm) (IsLocalRing.closedPoint k) ∈ W)
    (hW : Etale (W.ι ≫ (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))) :
    ∃ S₀ : S'.Opens, eS (IsLocalRing.closedPoint k) ∈ S₀ ∧
      Etale ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι ≫ (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_etale_preimage_snd_action_of_etale_nhds.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_affine_etale_slice_of_isAlgClosed

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    ∃ (S : Scheme.{u}) (j : S ⟶ G), IsAffine S ∧ Nonempty S ∧ SmoothOfRelativeDimension (g - h) (j ≫ f) ∧
      Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) := by
  obtain ⟨hhg, S', j', eS, heS, hS'aff, hS'sm, hunr⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_affine_formallyUnramified_stalkMap_action_one k f L g i LN h hi
  haveI := hS'aff
  haveI := hS'sm
  haveI : Smooth f := SmoothOfRelativeDimension.smooth g f
  haveI : Smooth (j' ≫ f) := SmoothOfRelativeDimension.smooth (g - h) (j' ≫ f)
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : LocallyOfFiniteType (j' ≫ f) := inferInstance

  haveI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension h) :=
    smoothOfRelativeDimension_isStableUnderBaseChange h
  haveI hsnd : SmoothOfRelativeDimension h (pullback.snd (i ≫ f) (j' ≫ f)) :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension h) _ _ inferInstance
  have hX : SmoothOfRelativeDimension (h + (g - h)) (pullback.snd (i ≫ f) (j' ≫ f) ≫ (j' ≫ f)) := inferInstance
  rw [Nat.add_sub_cancel' hhg] at hX
  haveI := hX
  have hφ : (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ≫ f =
        pullback.snd (i ≫ f) (j' ≫ f) ≫ (j' ≫ f) := by
    rw [Category.assoc, GoodReductionJacobian.RelativeGroupLaw.action_over]
    simp only [GoodReductionJacobian.RelativeGroupLaw.actionSource]
    erw [pullback.lift_snd_assoc]
    simp only [Category.assoc]

  obtain ⟨W, hzW, hW⟩ :=
    AlgebraicGeometry.exists_etale_opensInclusion_comp_of_formallyUnramified_stalkMap_of_smoothOfRelativeDimension
      g (pullback.snd (i ≫ f) (j' ≫ f) ≫ (j' ≫ f)) f _ hφ _ hunr

  obtain ⟨S₀, heS₀, hEt⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_etale_preimage_snd_action_of_etale_nhds
      k f L i LN hi S' j' eS heS W hzW hW

  obtain ⟨_, ⟨S, hSaff, rfl⟩, heSS, hSS₀⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open heS₀ S₀.isOpen
  refine ⟨S, (Scheme.Opens.ι S) ≫ j', hSaff, ⟨⟨_, heSS⟩⟩, ?_, ?_⟩
  · have : SmoothOfRelativeDimension (0 + (g - h)) ((Scheme.Opens.ι S) ≫ (j' ≫ f)) := inferInstance
    rw [Nat.zero_add] at this
    simpa only [Category.assoc] using this
  ·
    let m := pullback.map (i ≫ f) (((Scheme.Opens.ι S) ≫ j') ≫ f) (i ≫ f) (j' ≫ f) (𝟙 N) (Scheme.Opens.ι S) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp)
    have hm : Set.range m ⊆ Set.range (pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      show pullback.snd (i ≫ f) (j' ≫ f) (m x) ∈ S₀
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
      exact hSS₀ (by simp)
    obtain ⟨ι', hι'⟩ : ∃ ι' : pullback (i ≫ f) (((Scheme.Opens.ι S) ≫ j') ≫ f) ⟶ ↑(pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀),
        ι' ≫ (pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι = m :=
      ⟨_, IsOpenImmersion.lift_fac _ _ hm⟩
    haveI : IsOpenImmersion (ι' ≫ (pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι) := by rw [hι']; infer_instance
    haveI : IsOpenImmersion ι' := IsOpenImmersion.of_comp ι' (pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι
    have heq : pullback.map (i ≫ f) (((Scheme.Opens.ι S) ≫ j') ≫ f) (i ≫ f) f (𝟙 N) ((Scheme.Opens.ι S) ≫ j') (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i =
        ι' ≫ ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι ≫
          (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) := by
      rw [← Category.assoc ι', hι']
      simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · erw [pullback.lift_fst]
        simp only [m, Category.assoc]
        erw [pullback.lift_fst, pullback.lift_fst_assoc]
        simp only [Category.comp_id]
      · erw [pullback.lift_snd]
        simp only [m, Category.assoc]
        erw [pullback.lift_snd, pullback.lift_snd_assoc]
        simp only [Category.assoc]
    rw [heq]
    infer_instance
end S_GoodReductionJacobian_RelativeGroupLaw_exists_affine_etale_slice_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_affine_etale_slice_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    ∃ (S : Scheme.{u}) (j : S ⟶ G), IsAffine S ∧ Nonempty S ∧ SmoothOfRelativeDimension (g - h) (j ≫ f) ∧
      Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_affine_etale_slice_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isLocallyNoetherian_of_flat_of_surjective_of_quasiCompact

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace NoethDesc

theorem isNoetherianRing_of_faithfullyFlat (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsNoetherianRing B] : IsNoetherianRing A := by
  have hmono : StrictMono (Ideal.map (algebraMap A B)) :=
    Monotone.strictMono_of_injective (fun I J h => Ideal.map_mono h) Ideal.map_injective_of_faithfullyFlat
  haveI : WellFoundedGT (Ideal B) := isNoetherian_iff'.mp (isNoetherianRing_iff.mp inferInstance)
  haveI : WellFoundedGT (Ideal A) := hmono.wellFoundedGT
  exact isNoetherianRing_iff.mpr (isNoetherian_iff'.mpr inferInstance)

theorem flat_pi {R : Type*} [CommRing R] {ι : Type*} [Finite ι] (S : ι → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Flat R (S i)] : Module.Flat R (Π i, S i) := by
  classical
  haveI := Fintype.ofFinite ι
  haveI : Module.Flat R (DirectSum ι S) := Module.Flat.directSum_iff.mpr inferInstance
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι S).symm

end NoethDesc

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f] [IsLocallyNoetherian X] :
    IsLocallyNoetherian Y := by
  classical
  refine ⟨fun V => ?_⟩

  have hc : IsCompact ((f ⁻¹ᵁ (V : Y.Opens) : X.Opens) : Set X) := f.isCompact_preimage V.2.isCompact
  obtain ⟨s, hs, hsU⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hc
  haveI : Finite s := hs.to_subtype
  have hle : ∀ i : s, ((i : X.affineOpens) : X.Opens) ≤ f ⁻¹ᵁ (V : Y.Opens) := by
    intro i
    rw [hsU]
    exact le_iSup₂ (f := fun (j : X.affineOpens) (_ : j ∈ s) => (j : X.Opens)) i.1 i.2

  let R := Γ(Y, (V : Y.Opens))
  let S : s → Type _ := fun i => Γ(X, ((i : X.affineOpens) : X.Opens))
  let φ : ∀ i : s, R →+* S i := fun i => (f.appLE (V : Y.Opens) ((i : X.affineOpens) : X.Opens) (hle i)).hom
  letI : ∀ i : s, Algebra R (S i) := fun i => (φ i).toAlgebra

  haveI : ∀ i : s, Module.Flat R (S i) := fun i => by
    have hflat : (φ i).Flat :=
      HasRingHomProperty.appLE (P := @AlgebraicGeometry.Flat) f (inferInstance : AlgebraicGeometry.Flat f) V i.1 (hle i)
    exact hflat
  haveI : ∀ i : s, IsNoetherianRing (S i) := fun i => IsLocallyNoetherian.component_noetherian (i : X.affineOpens)

  haveI : Module.Flat R (Π i : s, S i) := NoethDesc.flat_pi S
  haveI : IsNoetherianRing (Π i : s, S i) := inferInstance

  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R (Π i : s, S i))) := by
    intro 𝔭

    let y : Y := V.2.fromSpec.base 𝔭
    obtain ⟨x, hx⟩ := (‹Surjective f›).surj y
    have hxV : x ∈ (f ⁻¹ᵁ (V : Y.Opens) : X.Opens) := by
      show f.base x ∈ (V : Y.Opens)
      rw [hx]
      have hy : y ∈ Set.range V.2.fromSpec.base := ⟨𝔭, rfl⟩
      rw [V.2.range_fromSpec] at hy
      exact hy
    rw [hsU] at hxV
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x ∈ ((i : X.affineOpens) : X.Opens) := by
      simpa only [TopologicalSpace.Opens.mem_iSup, exists_prop] using hxV
    obtain ⟨𝔮, h𝔮⟩ : ∃ 𝔮, (i : X.affineOpens).2.fromSpec.base 𝔮 = x := by
      have : x ∈ Set.range (i : X.affineOpens).2.fromSpec.base := by rw [(i : X.affineOpens).2.range_fromSpec]; exact hxi
      exact this

    have hcomap : PrimeSpectrum.comap (φ ⟨i, hi⟩) 𝔮 = 𝔭 := by
      have hnat := IsAffineOpen.SpecMap_appLE_fromSpec f V.2 (i : X.affineOpens).2 (hle ⟨i, hi⟩)
      have h1 : V.2.fromSpec.base ((Spec.map (f.appLE (V : Y.Opens) ((i : X.affineOpens) : X.Opens) (hle ⟨i, hi⟩))).base 𝔮) =
          V.2.fromSpec.base 𝔭 := by
        have h2 : (Spec.map (f.appLE (V : Y.Opens) ((i : X.affineOpens) : X.Opens) (hle ⟨i, hi⟩)) ≫ V.2.fromSpec) 𝔮 =
            ((i : X.affineOpens).2.fromSpec ≫ f) 𝔮 := by rw [hnat]
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
        show V.2.fromSpec ((Spec.map (f.appLE (V : Y.Opens) ((i : X.affineOpens) : X.Opens) (hle ⟨i, hi⟩))) 𝔮) = V.2.fromSpec 𝔭
        rw [h2]
        show f.base ((i : X.affineOpens).2.fromSpec.base 𝔮) = V.2.fromSpec.base 𝔭
        rw [h𝔮, hx]
      exact V.2.fromSpec.isOpenEmbedding.injective h1
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun i : s => S i) ⟨i, hi⟩) 𝔮, ?_⟩
    rw [← hcomap, ← PrimeSpectrum.comap_comp_apply]
    rfl
  haveI : Module.FaithfullyFlat R (Π i : s, S i) := Module.FaithfullyFlat.of_comap_surjective hsurj
  exact NoethDesc.isNoetherianRing_of_faithfullyFlat R (Π i : s, S i)
end S_AlgebraicGeometry_isLocallyNoetherian_of_flat_of_surjective_of_quasiCompact
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.isLocallyNoetherian_of_flat_of_surjective_of_quasiCompact
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f] [IsLocallyNoetherian X] :
    IsLocallyNoetherian Y := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isLocallyNoetherian_of_flat_of_surjective_of_quasiCompact.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_fppf_quotient_of_sliceQuotient

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace SliceQuotientSaturation

section Points

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) {S : Scheme.{u}} (j : S ⟶ G)

abbrev amap : pullback (i ≫ f) (j ≫ f) ⟶ G :=
  pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i

theorem mul_coe_congr {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of k)} (h : t = t')
    (x y : SchemeHomOver t f) (x' y' : SchemeHomOver t' f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t' x' y').1 := by
  subst h
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  rfl

def auxiliaryPoint {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (n : SchemeHomOver t (i ≫ f)) : SchemeHomOver t f :=
  ⟨n.1 ≫ i, by rw [Category.assoc]; exact n.2⟩

@[scoped simp] theorem inclusionPoint_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (n : SchemeHomOver t (i ≫ f)) :
    (auxiliaryPoint i n).1 = n.1 ≫ i := rfl

theorem inclusionPoint_eq_comp {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (n : SchemeHomOver t (i ≫ f)) :
    auxiliaryPoint i n = NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) := rfl

def pairNS {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (n : SchemeHomOver t (i ≫ f)) (s : T ⟶ S)
    (hs : s ≫ j ≫ f = t) : T ⟶ pullback (i ≫ f) (j ≫ f) :=
  pullback.lift n.1 s (by rw [n.2, hs])

@[scoped simp] theorem pairNS_fst {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (n : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) : pairNS i j n s hs ≫ pullback.fst _ _ = n.1 := pullback.lift_fst _ _ _

@[scoped simp] theorem pairNS_snd {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (n : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) : pairNS i j n s hs ≫ pullback.snd _ _ = s := pullback.lift_snd _ _ _

theorem comp_actionMap {T : Scheme.{u}} (z : T ⟶ pullback (i ≫ f) (j ≫ f)) (t : T ⟶ Spec (CommRingCat.of k))
    (ht : z ≫ pullback.fst _ _ ≫ i ≫ f = t) :
    z ≫ amap L i j =
      (L.mul t (auxiliaryPoint i ⟨z ≫ pullback.fst _ _, ht⟩)
        ⟨z ≫ pullback.snd _ _ ≫ j, by
          rw [Category.assoc, Category.assoc, ← pullback.condition]; exact ht⟩).1 := by

  set m := pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) with hm
  have jSnd_mem_Hom : m ≫ pullback.snd (i ≫ f) f = pullback.snd _ _ ≫ j := by
    rw [hm]; exact pullback.lift_snd _ _ _
  have jFst_mem_Hom : m ≫ pullback.fst (i ≫ f) f = pullback.fst _ _ ≫ 𝟙 N := by
    rw [hm]; exact pullback.lift_fst _ _ _
  have hz : (z ≫ m) ≫ RelativeGroupLaw.actionSource f i = t := by
    show (z ≫ m) ≫ pullback.snd (i ≫ f) f ≫ f = t
    rw [Category.assoc, ← Category.assoc m, jSnd_mem_Hom]
    simp only [Category.assoc]
    rw [← pullback.condition]
    exact ht
  show z ≫ m ≫ L.action i = _
  rw [RelativeGroupLaw.action_def, ← Category.assoc]
  have h1 := congrArg Subtype.val
    (L.mul_natural (RelativeGroupLaw.actionSource f i) t (z ≫ m) hz (L.actionFstPoint i) (L.actionSndPoint i))
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
  rw [h1]
  apply mul_coe_congr L rfl
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.actionFstPoint_coe, inclusionPoint_coe,
      Category.assoc]
    rw [← Category.assoc m, jFst_mem_Hom, Category.comp_id]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.actionSndPoint_coe, Category.assoc]
    rw [jSnd_mem_Hom]

theorem pairLift_actionMap {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (n : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) :
    pairNS i j n s hs ≫ amap L i j = (L.mul t (auxiliaryPoint i n) ⟨s ≫ j, hs⟩).1 := by
  rw [comp_actionMap L i j (pairNS i j n s hs) t (by rw [← Category.assoc, pairNS_fst, n.2])]
  apply mul_coe_congr L rfl
  · simp only [inclusionPoint_coe]; rw [pairNS_fst]
  · show (pairNS i j n s hs ≫ pullback.snd _ _) ≫ j = s ≫ j
    rw [pairNS_snd]

theorem inclusionPoint_mul
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)) :
    auxiliaryPoint i (LN.mul t x y) = L.mul t (auxiliaryPoint i x) (auxiliaryPoint i y) := by
  simp only [inclusionPoint_eq_comp]; exact hi t x y

theorem inclusionPoint_injective [IsClosedImmersion i] {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (x y : SchemeHomOver t (i ≫ f)) (h : auxiliaryPoint i x = auxiliaryPoint i y) : x = y := by
  apply Subtype.ext
  have := congrArg Subtype.val h
  simp only [inclusionPoint_coe] at this
  exact (cancel_mono i).1 this

end Points

section Action

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) {S : Scheme.{u}} (j : S ⟶ G)

theorem comp_action {T : Scheme.{u}} (α : T ⟶ pullback (i ≫ f) f) (t : T ⟶ Spec (CommRingCat.of k))
    (ht : α ≫ pullback.fst _ _ ≫ i ≫ f = t) :
    α ≫ L.action i =
      (L.mul t (auxiliaryPoint i ⟨α ≫ pullback.fst _ _, ht⟩)
        ⟨α ≫ pullback.snd _ _, by rw [Category.assoc, ← pullback.condition]; exact ht⟩).1 := by
  have hz : α ≫ RelativeGroupLaw.actionSource f i = t := by
    show α ≫ pullback.snd (i ≫ f) f ≫ f = t
    rw [← pullback.condition]; exact ht
  rw [RelativeGroupLaw.action_def]
  have h1 := congrArg Subtype.val
    (L.mul_natural (RelativeGroupLaw.actionSource f i) t α hz (L.actionFstPoint i) (L.actionSndPoint i))
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
  rw [h1]
  apply mul_coe_congr L rfl
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.actionFstPoint_coe, inclusionPoint_coe,
      Category.assoc]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.actionSndPoint_coe]

variable (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))

include hi in
theorem inclusionPoint_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) : auxiliaryPoint i (LN.one t) = L.one t := by
  letI := L.pointGroup t
  have h := inclusionPoint_mul L i LN hi t (LN.one t) (LN.one t)
  rw [LN.one_mul] at h

  have h' : auxiliaryPoint i (LN.one t) * auxiliaryPoint i (LN.one t) = auxiliaryPoint i (LN.one t) * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel h'

include hi in
theorem inclusionPoint_inv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (m : SchemeHomOver t (i ≫ f)) :
    auxiliaryPoint i (LN.inv t m) = L.inv t (auxiliaryPoint i m) := by
  letI := L.pointGroup t
  have h := inclusionPoint_mul L i LN hi t (LN.inv t m) m
  rw [LN.inv_mul_cancel, inclusionPoint_one L i LN hi] at h

  exact eq_inv_of_mul_eq_one_left h.symm

include hi in

theorem pairLift_mul_actionMap {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (m n : SchemeHomOver t (i ≫ f))
    (s : T ⟶ S) (hs : s ≫ j ≫ f = t) :
    pairNS i j (LN.mul t m n) s hs ≫ amap L i j =
      (L.mul t (auxiliaryPoint i m) ⟨pairNS i j n s hs ≫ amap L i j, by
        rw [pairLift_actionMap]; exact (L.mul t _ _).2⟩).1 := by
  rw [pairLift_actionMap, inclusionPoint_mul L i LN hi, L.mul_assoc]
  apply mul_coe_congr L rfl _ _ _ _ rfl
  exact (pairLift_actionMap L i j n s hs).symm

omit hi in
theorem actionMap_over_snd : amap L i j ≫ f = pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f := by
  show (pullback.map _ _ _ _ _ _ _ _ _ ≫ L.action i) ≫ f = _
  rw [Category.assoc, RelativeGroupLaw.action_over, RelativeGroupLaw.actionSource, ← Category.assoc,
    pullback.lift_snd, Category.assoc]

omit hi in

theorem eq_pairNS {T : Scheme.{u}} (z : T ⟶ pullback (i ≫ f) (j ≫ f)) (t : T ⟶ Spec (CommRingCat.of k))
    (ht : z ≫ pullback.fst _ _ ≫ i ≫ f = t) :
    z = pairNS i j ⟨z ≫ pullback.fst _ _, ht⟩ (z ≫ pullback.snd _ _)
      (by rw [Category.assoc, ← pullback.condition]; exact ht) := by
  apply pullback.hom_ext
  · rw [pairNS_fst]
  · rw [pairNS_snd]

include LN hi in

theorem action_mem_image_of_snd_mem_image (V : Set ↥S) (x : ↥(pullback (i ≫ f) f))
    (hx : (pullback.snd (i ≫ f) f).base x ∈
      (amap L i j).base '' ((pullback.snd (i ≫ f) (j ≫ f)).base ⁻¹' V)) :
    (L.action i).base x ∈ (amap L i j).base '' ((pullback.snd (i ≫ f) (j ≫ f)).base ⁻¹' V) := by
  obtain ⟨y, hyV, hxy⟩ := hx
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd (i ≫ f) f)
    (g := amap L i j) x y hxy.symm

  let Q := pullback (pullback.snd (i ≫ f) f) (amap L i j)
  let t : Q ⟶ Spec (CommRingCat.of k) := pullback.snd _ _ ≫ pullback.fst _ _ ≫ i ≫ f
  have hm : (pullback.fst _ _ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = t := by
    show (pullback.fst _ _ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f =
      pullback.snd (pullback.snd (i ≫ f) f) (amap L i j) ≫ pullback.fst _ _ ≫ i ≫ f
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc, actionMap_over_snd,
      ← pullback.condition]
  let m : SchemeHomOver t (i ≫ f) := ⟨pullback.fst _ _ ≫ pullback.fst (i ≫ f) f, hm⟩
  let n : SchemeHomOver t (i ≫ f) := ⟨pullback.snd _ _ ≫ pullback.fst (i ≫ f) (j ≫ f), Category.assoc _ _ _⟩
  have hs : (pullback.snd (pullback.snd (i ≫ f) f) (amap L i j) ≫ pullback.snd (i ≫ f) (j ≫ f)) ≫ j ≫ f = t := by
    show _ = pullback.snd (pullback.snd (i ≫ f) f) (amap L i j) ≫ pullback.fst _ _ ≫ i ≫ f
    rw [Category.assoc, ← pullback.condition]
  let μ : Q ⟶ pullback (i ≫ f) (j ≫ f) := pairNS i j (LN.mul t m n) _ hs
  have hμ : μ ≫ amap L i j = pullback.fst _ _ ≫ L.action i := by
    rw [pairLift_mul_actionMap L i LN j hi,
      comp_action L i (pullback.fst (pullback.snd (i ≫ f) f) (amap L i j)) t (by rw [Category.assoc] at hm; exact hm)]
    apply mul_coe_congr L rfl _ _ _ _ rfl
    show pairNS i j n _ hs ≫ amap L i j = pullback.fst _ _ ≫ pullback.snd (i ≫ f) f
    rw [← eq_pairNS i j (pullback.snd _ _) t rfl, pullback.condition]
  refine ⟨μ.base z, ?_, ?_⟩
  · show (μ ≫ pullback.snd (i ≫ f) (j ≫ f)).base z ∈ V
    rw [pairNS_snd]
    show (pullback.snd (i ≫ f) (j ≫ f)).base ((pullback.snd (pullback.snd (i ≫ f) f) (amap L i j)).base z) ∈ V
    rw [hz2]; exact hyV
  · show (μ ≫ amap L i j).base z = _
    rw [hμ, ← hz1]; rfl

include LN hi in

theorem snd_mem_image_of_action_mem_image (V : Set ↥S) (x : ↥(pullback (i ≫ f) f))
    (hx : (L.action i).base x ∈ (amap L i j).base '' ((pullback.snd (i ≫ f) (j ≫ f)).base ⁻¹' V)) :
    (pullback.snd (i ≫ f) f).base x ∈ (amap L i j).base '' ((pullback.snd (i ≫ f) (j ≫ f)).base ⁻¹' V) := by
  obtain ⟨y, hyV, hxy⟩ := hx
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := L.action i)
    (g := amap L i j) x y hxy.symm
  let Q := pullback (L.action i) (amap L i j)
  let t : Q ⟶ Spec (CommRingCat.of k) := pullback.snd _ _ ≫ pullback.fst _ _ ≫ i ≫ f
  have hm : (pullback.fst _ _ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = t := by
    show (pullback.fst _ _ ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f =
      pullback.snd (L.action i) (amap L i j) ≫ pullback.fst _ _ ≫ i ≫ f
    rw [Category.assoc, pullback.condition,
      show pullback.snd (i ≫ f) f ≫ f = L.action i ≫ f from (RelativeGroupLaw.action_over L i).symm,
      ← Category.assoc, pullback.condition, Category.assoc, actionMap_over_snd, ← pullback.condition]
  let m : SchemeHomOver t (i ≫ f) := ⟨pullback.fst _ _ ≫ pullback.fst (i ≫ f) f, hm⟩
  let n : SchemeHomOver t (i ≫ f) := ⟨pullback.snd _ _ ≫ pullback.fst (i ≫ f) (j ≫ f), Category.assoc _ _ _⟩
  have hs : (pullback.snd (L.action i) (amap L i j) ≫ pullback.snd (i ≫ f) (j ≫ f)) ≫ j ≫ f = t := by
    show _ = pullback.snd (L.action i) (amap L i j) ≫ pullback.fst _ _ ≫ i ≫ f
    rw [Category.assoc, ← pullback.condition]
  let μ : Q ⟶ pullback (i ≫ f) (j ≫ f) := pairNS i j (LN.mul t (LN.inv t m) n) _ hs
  have hμ : μ ≫ amap L i j = pullback.fst _ _ ≫ pullback.snd (i ≫ f) f := by
    rw [pairLift_mul_actionMap L i LN j hi, inclusionPoint_inv L i LN hi]
    have hn : pairNS i j n _ hs ≫ amap L i j = pullback.fst _ _ ≫ L.action i := by
      rw [← eq_pairNS i j (pullback.snd _ _) t rfl, pullback.condition]
    have hact := comp_action L i (pullback.fst (L.action i) (amap L i j)) t (by rw [Category.assoc] at hm; exact hm)
    letI := L.pointGroup t

    have key : L.mul t (L.inv t (auxiliaryPoint i m)) ⟨pairNS i j n _ hs ≫ amap L i j, by
        rw [pairLift_actionMap]; exact (L.mul t _ _).2⟩ =
        ⟨pullback.fst _ _ ≫ pullback.snd (i ≫ f) f, by
          rw [Category.assoc, ← pullback.condition, ← Category.assoc]; exact hm⟩ := by
      have e1 : (⟨pairNS i j n _ hs ≫ amap L i j, by rw [pairLift_actionMap]; exact (L.mul t _ _).2⟩ : SchemeHomOver t f) =
          L.mul t (auxiliaryPoint i m) ⟨pullback.fst _ _ ≫ pullback.snd (i ≫ f) f, by
            rw [Category.assoc, ← pullback.condition, ← Category.assoc]; exact hm⟩ := by
        apply Subtype.ext; exact hn.trans hact
      rw [e1]
      show (auxiliaryPoint i m)⁻¹ * (auxiliaryPoint i m * _) = _
      rw [inv_mul_cancel_left]
    exact congrArg Subtype.val key
  refine ⟨μ.base z, ?_, ?_⟩
  · show (μ ≫ pullback.snd (i ≫ f) (j ≫ f)).base z ∈ V
    rw [pairNS_snd]
    show (pullback.snd (i ≫ f) (j ≫ f)).base ((pullback.snd (L.action i) (amap L i j)).base z) ∈ V
    rw [hz2]; exact hyV
  · show (μ ≫ amap L i j).base z = _
    rw [hμ, ← hz1]; rfl

end Action

section Descent

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f))
  (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
  {S : Scheme.{u}} (j : S ⟶ G) (V : S.Opens)

abbrev NV : (pullback (i ≫ f) (j ≫ f)).Opens := pullback.snd (i ≫ f) (j ≫ f) ⁻¹ᵁ V

def ActionImageOpen [UniversallyOpen (amap L i j)] : G.Opens :=
  (amap L i j).isOpenMap.functor.obj (NV (f := f) i j V)

theorem coe_actionImageOpen [UniversallyOpen (amap L i j)] :
    (ActionImageOpen L i j V : Set ↥G) = (amap L i j).base '' ((pullback.snd (i ≫ f) (j ≫ f)).base ⁻¹' (V : Set ↥S)) := rfl

theorem le_preimage_actionImageOpen [UniversallyOpen (amap L i j)] : NV (f := f) i j V ≤ amap L i j ⁻¹ᵁ ActionImageOpen L i j V :=
  fun x hx => Set.mem_image_of_mem _ hx

def cover [UniversallyOpen (amap L i j)] : (NV (f := f) i j V).toScheme ⟶ (ActionImageOpen L i j V).toScheme :=
  (amap L i j).resLE (ActionImageOpen L i j V) (NV (f := f) i j V) (le_preimage_actionImageOpen L i j V)

theorem cover_ι [UniversallyOpen (amap L i j)] :
    cover L i j V ≫ (ActionImageOpen L i j V).ι = (NV (f := f) i j V).ι ≫ amap L i j := Scheme.Hom.resLE_comp_ι _ _

scoped instance cover_surjective [UniversallyOpen (amap L i j)] : Surjective (cover L i j V) := by
  refine ⟨fun u => ?_⟩
  obtain ⟨y0, hy0, hu⟩ := u.2
  have : y0 ∈ Set.range (NV (f := f) i j V).ι.base := by rw [Scheme.Opens.range_ι]; exact hy0
  obtain ⟨y, rfl⟩ := this
  refine ⟨y, ?_⟩
  apply (ActionImageOpen L i j V).ι.isOpenEmbedding.injective
  show ((cover L i j V) ≫ (ActionImageOpen L i j V).ι).base y = _
  rw [cover_ι]
  exact hu

scoped instance cover_flat [UniversallyOpen (amap L i j)] [Flat (amap L i j)] : Flat (cover L i j V) := by
  unfold cover; infer_instance

scoped instance cover_lfp [UniversallyOpen (amap L i j)] [LocallyOfFinitePresentation (amap L i j)] :
    LocallyOfFinitePresentation (cover L i j V) := by
  unfold cover; infer_instance

include LN hi in

theorem actionImageOpen_saturated [IsClosedImmersion i] [UniversallyOpen (amap L i j)] :
    pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V = L.action i ⁻¹ᵁ ActionImageOpen L i j V := by
  apply le_antisymm
  · intro x hx
    exact action_mem_image_of_snd_mem_image L i LN j hi (V : Set ↥S) x hx
  · intro x hx
    exact snd_mem_image_of_action_mem_image L i LN j hi (V : Set ↥S) x hx

include LN in
theorem surjective_if : Surjective (i ≫ f) := by
  refine ⟨fun s => ⟨(LN.one (𝟙 _)).1.base s, ?_⟩⟩
  show ((LN.one (𝟙 _)).1 ≫ i ≫ f).base s = s
  rw [(LN.one (𝟙 _)).2]; rfl

include LN in
theorem nonempty_actionImageOpen [UniversallyOpen (amap L i j)] [Nonempty V.toScheme] : Nonempty (ActionImageOpen L i j V).toScheme := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V.toScheme)
  haveI := surjective_if i LN
  obtain ⟨y, hy⟩ := (pullback.snd (i ≫ f) (j ≫ f)).surjective (V.ι.base v)
  have hyV : y ∈ NV (f := f) i j V := by
    show (pullback.snd (i ≫ f) (j ≫ f)).base y ∈ (V : Set ↥S)
    rw [hy, ← Scheme.Opens.range_ι V]; exact ⟨v, rfl⟩
  exact ⟨⟨(amap L i j).base y, Set.mem_image_of_mem _ hyV⟩⟩

end Descent

section KernelPair

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f))
  (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
  {S : Scheme.{u}} (j : S ⟶ G) (V : S.Opens)

abbrev q₁ : pullback (amap L i j) j ⟶ S := pullback.fst (amap L i j) j ≫ pullback.snd (i ≫ f) (j ≫ f)
abbrev q₂ : pullback (amap L i j) j ⟶ S := pullback.snd (amap L i j) j

omit hi in
theorem actionMap_over_fst : amap L i j ≫ f = pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f := by
  rw [actionMap_over_snd, pullback.condition]

include LN hi in

theorem kernel_pair [IsClosedImmersion i] [UniversallyOpen (amap L i j)]
    (hV : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V) {Y : Scheme.{u}} (π : V.toScheme ⟶ Y)
    (w : (q₁ L i j ∣_ V) ≫ π = (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ π)
    {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ (NV (f := f) i j V).toScheme)
    (h : g₁ ≫ cover L i j V = g₂ ≫ cover L i j V) :
    g₁ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) ≫ π = g₂ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) ≫ π := by

  have hz : (g₁ ≫ (NV (f := f) i j V).ι) ≫ amap L i j = (g₂ ≫ (NV (f := f) i j V).ι) ≫ amap L i j := by
    rw [Category.assoc, Category.assoc, ← cover_ι, ← Category.assoc, h, Category.assoc]

  have ht₁ : (g₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _ ≫ i ≫ f =
      (g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _ ≫ i ≫ f := by
    rw [← actionMap_over_fst, ← Category.assoc, hz, Category.assoc]
  obtain ⟨t, hzt₂⟩ : ∃ t : Z ⟶ Spec (CommRingCat.of k),
      (g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _ ≫ i ≫ f = t := ⟨_, rfl⟩
  have hzt₁ : (g₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _ ≫ i ≫ f = t := ht₁.trans hzt₂

  let n₁ : SchemeHomOver t (i ≫ f) := ⟨(g₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _, by rw [Category.assoc]; exact hzt₁⟩
  let n₂ : SchemeHomOver t (i ≫ f) := ⟨(g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _, by rw [Category.assoc]; exact hzt₂⟩
  have hs₁ : ((g₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j ≫ f = t := by
    rw [Category.assoc, ← pullback.condition]; exact hzt₁
  have hs₂ : ((g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j ≫ f = t := by
    rw [Category.assoc, ← pullback.condition]; exact hzt₂

  have key : L.mul t (auxiliaryPoint i n₁) ⟨((g₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j, by rw [Category.assoc]; exact hs₁⟩ =
      L.mul t (auxiliaryPoint i n₂) ⟨((g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j, by rw [Category.assoc]; exact hs₂⟩ := by
    apply Subtype.ext
    have e₁ := comp_actionMap L i j (g₁ ≫ (NV (f := f) i j V).ι) t hzt₁
    have e₂ := comp_actionMap L i j (g₂ ≫ (NV (f := f) i j V).ι) t hzt₂
    rw [hz] at e₁
    rw [e₁] at e₂

    refine (mul_coe_congr L rfl _ _ _ _ ?_ ?_).trans (e₂.trans (mul_coe_congr L rfl _ _ _ _ ?_ ?_))
    · show ((g₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _) ≫ i = _
      simp only [inclusionPoint_coe, Category.assoc]
    · show (((g₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j) = _
      simp only [Category.assoc]
    · show _ = ((g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _) ≫ i
      simp only [inclusionPoint_coe, Category.assoc]
    · show _ = (((g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j)
      simp only [Category.assoc]

  let r : Z ⟶ pullback (i ≫ f) (j ≫ f) := pairNS i j (LN.mul t (LN.inv t n₂) n₁) _ hs₁
  have hr : r ≫ amap L i j = ((g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j := by
    show pairNS i j (LN.mul t (LN.inv t n₂) n₁) _ hs₁ ≫ amap L i j = _
    rw [pairLift_mul_actionMap L i LN j hi, inclusionPoint_inv L i LN hi]
    letI := L.pointGroup t
    have e1 : (⟨pairNS i j n₁ _ hs₁ ≫ amap L i j, by rw [pairLift_actionMap]; exact (L.mul t _ _).2⟩ : SchemeHomOver t f) =
        L.mul t (auxiliaryPoint i n₂) ⟨((g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j, by rw [Category.assoc]; exact hs₂⟩ := by
      rw [← key]; apply Subtype.ext; exact pairLift_actionMap L i j n₁ _ hs₁
    have e2 : L.mul t (L.inv t (auxiliaryPoint i n₂)) ⟨pairNS i j n₁ _ hs₁ ≫ amap L i j, by rw [pairLift_actionMap]; exact (L.mul t _ _).2⟩ =
        ⟨((g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _) ≫ j, by rw [Category.assoc]; exact hs₂⟩ := by
      rw [e1]
      show (auxiliaryPoint i n₂)⁻¹ * (auxiliaryPoint i n₂ * _) = _
      rw [inv_mul_cancel_left]
    exact congrArg Subtype.val e2
  let ρ : Z ⟶ pullback (amap L i j) j := pullback.lift r _ hr
  have hρ₁ : ρ ≫ q₁ L i j = (g₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _ := by
    show ρ ≫ pullback.fst _ _ ≫ pullback.snd _ _ = _
    rw [← Category.assoc, pullback.lift_fst]
    exact pairNS_snd i j _ _ hs₁
  have hρ₂ : ρ ≫ q₂ L i j = (g₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _ := pullback.lift_snd _ _ _

  have hρV : Set.range ρ.base ⊆ Set.range (q₁ L i j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    show (ρ ≫ q₁ L i j).base z ∈ (V : Set ↥S)
    rw [hρ₁]
    show (pullback.snd (i ≫ f) (j ≫ f)).base ((NV (f := f) i j V).ι.base (g₁.base z)) ∈ (V : Set ↥S)
    have : (NV (f := f) i j V).ι.base (g₁.base z) ∈ NV (f := f) i j V := by
      rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨_, rfl⟩
    exact this
  let ρ' : Z ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme := IsOpenImmersion.lift (q₁ L i j ⁻¹ᵁ V).ι ρ hρV
  have hρ' : ρ' ≫ (q₁ L i j ⁻¹ᵁ V).ι = ρ := IsOpenImmersion.lift_fac _ _ _

  have A : ρ' ≫ (q₁ L i j ∣_ V) = g₁ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hρ', hρ₁, Category.assoc,
      Category.assoc, morphismRestrict_ι]
  have B : ρ' ≫ ((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V) =
      g₂ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc (Iso.hom _),
      Scheme.isoOfEq_hom_ι, ← Category.assoc, hρ', hρ₂, Category.assoc, Category.assoc, morphismRestrict_ι]
  calc g₁ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) ≫ π = ρ' ≫ (q₁ L i j ∣_ V) ≫ π := by
        rw [← Category.assoc, ← A, Category.assoc]
    _ = ρ' ≫ (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ π := by rw [w]
    _ = g₂ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) ≫ π := by
        rw [← Category.assoc, B, Category.assoc]

end KernelPair

section Generic

theorem quasiCompact_of_comp_surjective {X U Y : Scheme.{u}} (c : X ⟶ U) [Surjective c] (p : U ⟶ Y)
    [QuasiCompact (c ≫ p)] : QuasiCompact p := by
  refine ⟨fun W hW hWc => ?_⟩
  have h := QuasiCompact.isCompact_preimage (f := c ≫ p) W hW hWc
  have : p.base ⁻¹' W = c.base '' ((c ≫ p).base ⁻¹' W) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, Set.image_preimage_eq_of_subset]
    rw [Set.range_eq_univ.mpr c.surjective]; exact Set.subset_univ _
  rw [this]
  exact h.image c.continuous

theorem surjective_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f] (U : Y.Opens) :
    Surjective (f ∣_ U) := by
  refine ⟨fun u => ?_⟩
  obtain ⟨x, hx⟩ := f.surjective (U.ι.base u)
  have hxU : x ∈ f ⁻¹ᵁ U := by
    show f.base x ∈ (U : Set ↥Y); rw [hx, ← Scheme.Opens.range_ι U]; exact ⟨u, rfl⟩
  have : x ∈ Set.range (f ⁻¹ᵁ U).ι.base := by rw [Scheme.Opens.range_ι]; exact hxU
  obtain ⟨x', rfl⟩ := this
  refine ⟨x', U.ι.isOpenEmbedding.injective ?_⟩
  show ((f ∣_ U) ≫ U.ι).base x' = _
  rw [morphismRestrict_ι]; exact hx

end Generic

section Quotient

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
  (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
  {S : Scheme.{u}} (j : S ⟶ G) (V : S.Opens)
  [UniversallyOpen (amap L i j)] [Flat (amap L i j)] [LocallyOfFinitePresentation (amap L i j)]
  (hV : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V) {Y : Scheme.{u}} (π : V.toScheme ⟶ Y)
  (w : (q₁ L i j ∣_ V) ≫ π = (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ π)

def descendedQuotientMap : (ActionImageOpen L i j V).toScheme ⟶ Y :=
  EffectiveEpi.desc (cover L i j V) ((pullback.snd (i ≫ f) (j ≫ f) ∣_ V) ≫ π)
    (fun g₁ g₂ h => kernel_pair L i LN hi j V hV π w g₁ g₂ h)

theorem cover_descendedQuotientMap : cover L i j V ≫ descendedQuotientMap L i LN hi j V hV π w = (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) ≫ π :=
  EffectiveEpi.fac (cover L i j V) _ (fun g₁ g₂ h => kernel_pair L i LN hi j V hV π w g₁ g₂ h)

include LN in
theorem surjective_descendedQuotientMap [Surjective π] : Surjective (descendedQuotientMap L i LN hi j V hV π w) := by
  haveI := surjective_if i LN
  haveI := surjective_morphismRestrict (pullback.snd (i ≫ f) (j ≫ f)) V
  haveI : Surjective (cover L i j V ≫ descendedQuotientMap L i LN hi j V hV π w) := by rw [cover_descendedQuotientMap]; infer_instance
  exact Surjective.of_comp (cover L i j V) _

theorem flat_descendedQuotientMap [Flat (i ≫ f)] [Flat π] : Flat (descendedQuotientMap L i LN hi j V hV π w) := by
  haveI : Flat (cover L i j V ≫ descendedQuotientMap L i LN hi j V hV π w) := by rw [cover_descendedQuotientMap]; infer_instance
  exact AlgebraicGeometry.Flat.of_comp_of_flat_of_surjective (cover L i j V) _

theorem quasiCompact_descendedQuotientMap [QuasiCompact (i ≫ f)] [QuasiCompact π] : QuasiCompact (descendedQuotientMap L i LN hi j V hV π w) := by
  haveI : QuasiCompact (cover L i j V ≫ descendedQuotientMap L i LN hi j V hV π w) := by rw [cover_descendedQuotientMap]; infer_instance
  exact quasiCompact_of_comp_surjective (cover L i j V) _

def yK (hcoeq : IsColimit (Cofork.ofπ π w)) : Y ⟶ Spec (CommRingCat.of k) :=
  (Cofork.IsColimit.desc' hcoeq (V.ι ≫ j ≫ f) (by
    have e : pullback.fst (amap L i j) j ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f = pullback.snd (amap L i j) j ≫ j ≫ f := by
      rw [← actionMap_over_snd, ← Category.assoc, pullback.condition, Category.assoc]
    have h1 : (q₁ L i j ∣_ V) ≫ V.ι ≫ j ≫ f = (q₁ L i j ⁻¹ᵁ V).ι ≫ pullback.snd (amap L i j) j ≫ j ≫ f := by
      rw [← Category.assoc, morphismRestrict_ι]
      simp only [Category.assoc]
      rw [e]
    have h2 : (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ V.ι ≫ j ≫ f =
        (q₁ L i j ⁻¹ᵁ V).ι ≫ pullback.snd (amap L i j) j ≫ j ≫ f := by
      have h3 : ((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V) ≫ V.ι = (q₁ L i j ⁻¹ᵁ V).ι ≫ q₂ L i j := by
        rw [morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
      rw [Category.assoc, ← Category.assoc (q₂ L i j ∣_ V), ← Category.assoc ((pullback (amap L i j) j).isoOfEq hV).hom, h3,
        Category.assoc]
    rw [h1, h2])).1

theorem quotientMap_comp_descStructureMap (hcoeq : IsColimit (Cofork.ofπ π w)) : π ≫ yK L i j V hV π w hcoeq = V.ι ≫ j ≫ f :=
  (Cofork.IsColimit.desc' hcoeq (V.ι ≫ j ≫ f) _).2

theorem descendedQuotientMap_comp_structureMap (hcoeq : IsColimit (Cofork.ofπ π w)) :
    descendedQuotientMap L i LN hi j V hV π w ≫ yK L i j V hV π w hcoeq = (ActionImageOpen L i j V).ι ≫ f := by
  rw [← cancel_epi (cover L i j V), ← Category.assoc, cover_descendedQuotientMap, Category.assoc, quotientMap_comp_descStructureMap, ← Category.assoc,
    morphismRestrict_ι, Category.assoc, ← actionMap_over_snd, ← Category.assoc, ← cover_ι L i j V, Category.assoc]

omit [IsClosedImmersion i] in
theorem isLocallyNoetherian_Y [IsAffine S] [LocallyOfFiniteType (j ≫ f)] [Flat π] [Surjective π] [QuasiCompact π] :
    IsLocallyNoetherian Y := by
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (j ≫ f)
  exact AlgebraicGeometry.isLocallyNoetherian_of_flat_of_surjective_of_quasiCompact π

theorem locallyOfFinitePresentation_descendedQuotientMap (hcoeq : IsColimit (Cofork.ofπ π w)) [LocallyOfFiniteType f]
    [IsAffine S] [LocallyOfFiniteType (j ≫ f)] [Flat π] [Surjective π] [QuasiCompact π] :
    LocallyOfFinitePresentation (descendedQuotientMap L i LN hi j V hV π w) := by
  haveI : LocallyOfFiniteType (descendedQuotientMap L i LN hi j V hV π w ≫ yK L i j V hV π w hcoeq) := by
    rw [descendedQuotientMap_comp_structureMap]; infer_instance
  haveI : LocallyOfFiniteType (descendedQuotientMap L i LN hi j V hV π w) := locallyOfFiniteType_of_comp _ (yK L i j V hV π w hcoeq)
  haveI := isLocallyNoetherian_Y (f := f) j V π
  exact AlgebraicGeometry.locallyOfFinitePresentation_of_comp_eq_of_isLocallyNoetherian
    (descendedQuotientMap L i LN hi j V hV π w) (𝟙 Y) (descendedQuotientMap L i LN hi j V hV π w) (Category.comp_id _)

end Quotient

section Square

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
  (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
  {S : Scheme.{u}} (j : S ⟶ G) (V : S.Opens)

include hi in

theorem exists_translate {Q : Scheme.{u}} (α : Q ⟶ pullback (i ≫ f) f)
    (β : Q ⟶ (NV (f := f) i j V).toScheme)
    (hαβ : α ≫ pullback.snd (i ≫ f) f = β ≫ (NV (f := f) i j V).ι ≫ amap L i j) :
    ∃ μ : Q ⟶ (NV (f := f) i j V).toScheme,
      μ ≫ (NV (f := f) i j V).ι ≫ amap L i j = α ≫ L.action i ∧
      μ ≫ (NV (f := f) i j V).ι ≫ pullback.snd (i ≫ f) (j ≫ f) =
        β ≫ (NV (f := f) i j V).ι ≫ pullback.snd (i ≫ f) (j ≫ f) := by
  obtain ⟨t, ht⟩ : ∃ t : Q ⟶ Spec (CommRingCat.of k),
      (β ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _ ≫ i ≫ f = t := ⟨_, rfl⟩
  have hm : (α ≫ pullback.fst (i ≫ f) f) ≫ i ≫ f = t := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hαβ, Category.assoc, Category.assoc, actionMap_over_fst,
      ← Category.assoc]
    exact ht
  let m : SchemeHomOver t (i ≫ f) := ⟨α ≫ pullback.fst (i ≫ f) f, hm⟩
  let n : SchemeHomOver t (i ≫ f) := ⟨(β ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _, by rw [Category.assoc]; exact ht⟩
  have hs : ((β ≫ (NV (f := f) i j V).ι) ≫ pullback.snd (i ≫ f) (j ≫ f)) ≫ j ≫ f = t := by
    rw [Category.assoc, ← pullback.condition]; exact ht
  let μ₀ : Q ⟶ pullback (i ≫ f) (j ≫ f) := pairNS i j (LN.mul t m n) _ hs
  have hμ₀ : μ₀ ≫ amap L i j = α ≫ L.action i := by
    show pairNS i j (LN.mul t m n) _ hs ≫ amap L i j = _
    rw [pairLift_mul_actionMap L i LN j hi, comp_action L i α t (by rw [Category.assoc] at hm; exact hm)]
    apply mul_coe_congr L rfl _ _ _ _ rfl
    show pairNS i j n _ hs ≫ amap L i j = α ≫ pullback.snd (i ≫ f) f
    rw [← eq_pairNS i j (β ≫ (NV (f := f) i j V).ι) t ht, Category.assoc, hαβ]
  have hμ₀snd : μ₀ ≫ pullback.snd (i ≫ f) (j ≫ f) = (β ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _ :=
    pairNS_snd i j _ _ hs
  have hrange : Set.range μ₀.base ⊆ Set.range (NV (f := f) i j V).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨q, rfl⟩
    show (μ₀ ≫ pullback.snd (i ≫ f) (j ≫ f)).base q ∈ (V : Set ↥S)
    rw [hμ₀snd]
    show (pullback.snd (i ≫ f) (j ≫ f)).base ((NV (f := f) i j V).ι.base (β.base q)) ∈ (V : Set ↥S)
    have : (NV (f := f) i j V).ι.base (β.base q) ∈ NV (f := f) i j V := by
      rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨_, rfl⟩
    exact this
  refine ⟨IsOpenImmersion.lift (NV (f := f) i j V).ι μ₀ hrange, ?_, ?_⟩
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, hμ₀]
  · rw [← Category.assoc, IsOpenImmersion.lift_fac, hμ₀snd, Category.assoc]

variable [UniversallyOpen (amap L i j)] [Flat (amap L i j)] [LocallyOfFinitePresentation (amap L i j)]
  (hV : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V) {Y : Scheme.{u}} (π : V.toScheme ⟶ Y)
  (w : (q₁ L i j ∣_ V) ≫ π = (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ π)

include LN hi in

theorem square (hU : pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V = L.action i ⁻¹ᵁ ActionImageOpen L i j V) :
    (pullback.snd (i ≫ f) f ∣_ ActionImageOpen L i j V) ≫ descendedQuotientMap L i LN hi j V hV π w =
      (((pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ ActionImageOpen L i j V)) ≫ descendedQuotientMap L i LN hi j V hV π w := by
  let P₁ := pullback.snd (i ≫ f) f ∣_ ActionImageOpen L i j V
  let ν := pullback.fst P₁ (cover L i j V)
  haveI : Epi ν := by
    haveI : EffectiveEpi ν := inferInstance
    infer_instance
  rw [← cancel_epi ν]

  have hαβ : (ν ≫ (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).ι) ≫ pullback.snd (i ≫ f) f =
      pullback.snd P₁ (cover L i j V) ≫ (NV (f := f) i j V).ι ≫ amap L i j := by
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, pullback.condition, Category.assoc, cover_ι]
  obtain ⟨μ, hμa, hμb⟩ := exists_translate L i LN hi j V (ν ≫ (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).ι)
    (pullback.snd P₁ (cover L i j V)) hαβ
  have hμcover : μ ≫ cover L i j V = ν ≫ ((pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ ActionImageOpen L i j V) := by
    rw [← cancel_mono (ActionImageOpen L i j V).ι, Category.assoc, cover_ι, hμa]
    simp only [Category.assoc]
    rw [morphismRestrict_ι, ← Category.assoc (Iso.hom _), Scheme.isoOfEq_hom_ι]
  have hμsnd : μ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) = pullback.snd P₁ (cover L i j V) ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, Category.assoc, morphismRestrict_ι]
    exact hμb
  calc ν ≫ P₁ ≫ descendedQuotientMap L i LN hi j V hV π w
      = (pullback.snd P₁ (cover L i j V) ≫ cover L i j V) ≫ descendedQuotientMap L i LN hi j V hV π w := by
        rw [← Category.assoc, pullback.condition]
    _ = pullback.snd P₁ (cover L i j V) ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) ≫ π := by
        rw [Category.assoc, cover_descendedQuotientMap]
    _ = μ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V) ≫ π := by rw [← Category.assoc, ← hμsnd, Category.assoc]
    _ = μ ≫ cover L i j V ≫ descendedQuotientMap L i LN hi j V hV π w := by rw [cover_descendedQuotientMap]
    _ = ν ≫ (((pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ ActionImageOpen L i j V)) ≫ descendedQuotientMap L i LN hi j V hV π w := by
        rw [← Category.assoc, hμcover]; simp only [Category.assoc]

end Square

section Effective

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
  (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
  {S : Scheme.{u}} (j : S ⟶ G) (V : S.Opens)
  [UniversallyOpen (amap L i j)] [Flat (amap L i j)] [LocallyOfFinitePresentation (amap L i j)]

abbrev P₁ : (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).toScheme ⟶ (ActionImageOpen L i j V).toScheme :=
  pullback.snd (i ≫ f) f ∣_ ActionImageOpen L i j V

abbrev P₂ (hU : pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V = L.action i ⁻¹ᵁ ActionImageOpen L i j V) :
    (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).toScheme ⟶ (ActionImageOpen L i j V).toScheme :=
  ((pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ ActionImageOpen L i j V)

omit [Flat (amap L i j)] [LocallyOfFinitePresentation (amap L i j)] in
theorem P₁_ι : P₁ L i j V ≫ (ActionImageOpen L i j V).ι = (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).ι ≫ pullback.snd (i ≫ f) f :=
  morphismRestrict_ι _ _

omit [Flat (amap L i j)] [LocallyOfFinitePresentation (amap L i j)] in
theorem P₂_ι (hU : pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V = L.action i ⁻¹ᵁ ActionImageOpen L i j V) :
    P₂ L i j V hU ≫ (ActionImageOpen L i j V).ι = (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).ι ≫ L.action i := by
  show (((pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ ActionImageOpen L i j V)) ≫ (ActionImageOpen L i j V).ι = _
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]

include hi in
omit [UniversallyOpen (amap L i j)] [Flat (amap L i j)] [LocallyOfFinitePresentation (amap L i j)] in

theorem eq_of_snd_eq_of_action_eq {T : Scheme.{u}} (a b : T ⟶ pullback (i ≫ f) f)
    (h₁ : a ≫ pullback.snd (i ≫ f) f = b ≫ pullback.snd (i ≫ f) f) (h₂ : a ≫ L.action i = b ≫ L.action i) :
    a = b := by
  obtain ⟨t, hta⟩ : ∃ t : T ⟶ Spec (CommRingCat.of k), a ≫ pullback.fst (i ≫ f) f ≫ i ≫ f = t := ⟨_, rfl⟩
  have htb : b ≫ pullback.fst (i ≫ f) f ≫ i ≫ f = t := by
    rw [pullback.condition, ← Category.assoc, ← h₁, Category.assoc, ← pullback.condition]; exact hta
  have ea := comp_action L i a t hta
  have eb := comp_action L i b t htb
  rw [h₂, eb] at ea

  letI := L.pointGroup t
  have hg : (⟨b ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc, ← pullback.condition]; exact htb⟩ : SchemeHomOver t f) =
      ⟨a ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc, ← pullback.condition]; exact hta⟩ := Subtype.ext h₁.symm
  have key : auxiliaryPoint i ⟨b ≫ pullback.fst (i ≫ f) f, htb⟩ = auxiliaryPoint i ⟨a ≫ pullback.fst (i ≫ f) f, hta⟩ := by
    have := Subtype.ext ea
    rw [hg] at this
    exact mul_right_cancel this
  have hm := congrArg Subtype.val (inclusionPoint_injective i _ _ key)
  apply pullback.hom_ext
  · exact hm.symm
  · exact h₁

include LN hi in

theorem exists_section (hV : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V) {Y : Scheme.{u}} (π : V.toScheme ⟶ Y)
    (w : (q₁ L i j ∣_ V) ≫ π = (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ π)
    (hRπ : IsPullback (q₁ L i j ∣_ V) (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) π π)
    (hU : pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V = L.action i ⁻¹ᵁ ActionImageOpen L i j V)
    {C : Scheme.{u}} (c₁ c₂ : C ⟶ (NV (f := f) i j V).toScheme)
    (hc : c₁ ≫ cover L i j V ≫ descendedQuotientMap L i LN hi j V hV π w = c₂ ≫ cover L i j V ≫ descendedQuotientMap L i LN hi j V hV π w) :
    ∃ s : C ⟶ (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).toScheme,
      s ≫ P₁ L i j V = c₁ ≫ cover L i j V ∧ s ≫ P₂ L i j V hU = c₂ ≫ cover L i j V := by

  have h12 : (c₁ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V)) ≫ π = (c₂ ≫ (pullback.snd (i ≫ f) (j ≫ f) ∣_ V)) ≫ π := by
    rw [Category.assoc, Category.assoc, ← cover_descendedQuotientMap L i LN hi j V hV π w]; exact hc
  let ρ : C ⟶ pullback (amap L i j) j := hRπ.lift _ _ h12 ≫ (q₁ L i j ⁻¹ᵁ V).ι
  have hρ₁ : ρ ≫ q₁ L i j = (c₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd (i ≫ f) (j ≫ f) := by
    show (hRπ.lift _ _ h12 ≫ (q₁ L i j ⁻¹ᵁ V).ι) ≫ q₁ L i j = _
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hRπ.lift_fst, Category.assoc, morphismRestrict_ι,
      Category.assoc]
  have hρ₂ : ρ ≫ q₂ L i j = (c₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd (i ≫ f) (j ≫ f) := by
    have hι : (q₁ L i j ⁻¹ᵁ V).ι ≫ q₂ L i j = (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ V.ι := by
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
    show (hRπ.lift _ _ h12 ≫ (q₁ L i j ⁻¹ᵁ V).ι) ≫ q₂ L i j = _
    rw [Category.assoc, hι, ← Category.assoc, hRπ.lift_snd, Category.assoc, morphismRestrict_ι, Category.assoc]

  obtain ⟨t, ht₁⟩ : ∃ t : C ⟶ Spec (CommRingCat.of k),
      (c₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _ ≫ i ≫ f = t := ⟨_, rfl⟩
  have eRS : q₁ L i j ≫ j ≫ f = q₂ L i j ≫ j ≫ f := by
    show (pullback.fst (amap L i j) j ≫ pullback.snd (i ≫ f) (j ≫ f)) ≫ j ≫ f = pullback.snd (amap L i j) j ≫ j ≫ f
    rw [Category.assoc, ← actionMap_over_snd, ← Category.assoc, pullback.condition, Category.assoc]
  have ht₂ : (c₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _ ≫ i ≫ f = t := by
    rw [pullback.condition, ← Category.assoc, ← hρ₂, Category.assoc, ← eRS, ← Category.assoc, hρ₁, Category.assoc,
      ← pullback.condition]
    exact ht₁
  have ht'' : (ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.fst _ _ ≫ i ≫ f = t := by
    rw [pullback.condition, Category.assoc, ← Category.assoc (pullback.fst (amap L i j) j),
      show (pullback.fst (amap L i j) j ≫ pullback.snd (i ≫ f) (j ≫ f)) = q₁ L i j from rfl, ← Category.assoc, hρ₁,
      Category.assoc, ← pullback.condition]
    exact ht₁
  let n : SchemeHomOver t (i ≫ f) := ⟨(c₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _, by rw [Category.assoc]; exact ht₁⟩
  let n' : SchemeHomOver t (i ≫ f) := ⟨(c₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.fst _ _, by rw [Category.assoc]; exact ht₂⟩
  let n'' : SchemeHomOver t (i ≫ f) := ⟨(ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.fst _ _, by rw [Category.assoc]; exact ht''⟩
  let jv : SchemeHomOver t f := ⟨(c₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j, by
    simp only [Category.assoc]; rw [← pullback.condition]; simpa only [Category.assoc] using ht₁⟩
  let jv' : SchemeHomOver t f := ⟨(c₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j, by
    simp only [Category.assoc]; rw [← pullback.condition]; simpa only [Category.assoc] using ht₂⟩
  letI := L.pointGroup t

  have rel : L.mul t (auxiliaryPoint i n'') jv = jv' := by
    apply Subtype.ext
    have e1 := comp_actionMap L i j (ρ ≫ pullback.fst (amap L i j) j) t ht''
    have e2 : (ρ ≫ pullback.fst (amap L i j) j) ≫ amap L i j = (c₂ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd _ _ ≫ j := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, show ρ ≫ pullback.snd (amap L i j) j = _ from hρ₂,
        Category.assoc]
    rw [e2] at e1
    refine (mul_coe_congr L rfl _ _ _ _ rfl ?_).trans e1.symm
    show (c₁ ≫ (NV (f := f) i j V).ι) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j = (ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.snd _ _ ≫ j
    rw [← Category.assoc (ρ ≫ _), Category.assoc ρ, show pullback.fst (amap L i j) j ≫ pullback.snd (i ≫ f) (j ≫ f) = q₁ L i j from rfl,
      hρ₁]
    simp only [Category.assoc]

  have hc₁ : (c₁ ≫ (NV (f := f) i j V).ι) ≫ amap L i j = (L.mul t (auxiliaryPoint i n) jv).1 := by
    rw [comp_actionMap L i j _ t ht₁]
  have hc₂ : (c₂ ≫ (NV (f := f) i j V).ι) ≫ amap L i j = (L.mul t (auxiliaryPoint i n') jv').1 := by
    rw [comp_actionMap L i j _ t ht₂]

  let m : SchemeHomOver t (i ≫ f) := LN.mul t (LN.mul t n' n'') (LN.inv t n)
  have hmg : m.1 ≫ i ≫ f = (L.mul t (auxiliaryPoint i n) jv).1 ≫ f := by rw [m.2, (L.mul t _ _).2]
  let s₀ : C ⟶ pullback (i ≫ f) f := pullback.lift m.1 (L.mul t (auxiliaryPoint i n) jv).1 hmg
  have hs₀snd : s₀ ≫ pullback.snd (i ≫ f) f = (c₁ ≫ (NV (f := f) i j V).ι) ≫ amap L i j := by
    rw [hc₁]; exact pullback.lift_snd _ _ _
  have hs₀act : s₀ ≫ L.action i = (c₂ ≫ (NV (f := f) i j V).ι) ≫ amap L i j := by
    rw [hc₂, comp_action L i s₀ t (by rw [← Category.assoc, pullback.lift_fst]; exact m.2)]
    have e3 : L.mul t (auxiliaryPoint i ⟨s₀ ≫ pullback.fst (i ≫ f) f, by rw [← Category.assoc, pullback.lift_fst]; exact m.2⟩)
        ⟨s₀ ≫ pullback.snd (i ≫ f) f, by rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.lift_fst]; exact m.2⟩ =
        L.mul t (auxiliaryPoint i m) (L.mul t (auxiliaryPoint i n) jv) := by
      apply Subtype.ext; apply mul_coe_congr L rfl
      · simp only [inclusionPoint_coe]; rw [pullback.lift_fst]
      · exact pullback.lift_snd _ _ _
    rw [congrArg Subtype.val e3]
    congr 1
    show L.mul t (auxiliaryPoint i (LN.mul t (LN.mul t n' n'') (LN.inv t n))) (L.mul t (auxiliaryPoint i n) jv) = L.mul t (auxiliaryPoint i n') jv'
    rw [← rel, inclusionPoint_mul L i LN hi, inclusionPoint_mul L i LN hi, inclusionPoint_inv L i LN hi]
    show auxiliaryPoint i n' * auxiliaryPoint i n'' * (auxiliaryPoint i n)⁻¹ * (auxiliaryPoint i n * jv) = auxiliaryPoint i n' * (auxiliaryPoint i n'' * jv)
    rw [mul_assoc, inv_mul_cancel_left, mul_assoc]

  have hrange : Set.range s₀.base ⊆ Set.range (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    show (s₀ ≫ pullback.snd (i ≫ f) f).base z ∈ (ActionImageOpen L i j V : Set ↥G)
    rw [hs₀snd, Category.assoc, ← cover_ι, ← Category.assoc]
    show (ActionImageOpen L i j V).ι.base ((c₁ ≫ cover L i j V).base z) ∈ (ActionImageOpen L i j V : Set ↥G)
    rw [← Scheme.Opens.range_ι (ActionImageOpen L i j V)]; exact ⟨_, rfl⟩
  refine ⟨IsOpenImmersion.lift _ s₀ hrange, ?_, ?_⟩
  · rw [← cancel_mono (ActionImageOpen L i j V).ι, Category.assoc, P₁_ι, ← Category.assoc, IsOpenImmersion.lift_fac, hs₀snd]
    simp only [Category.assoc, cover_ι]
  · rw [← cancel_mono (ActionImageOpen L i j V).ι, Category.assoc, P₂_ι, ← Category.assoc, IsOpenImmersion.lift_fac, hs₀act]
    simp only [Category.assoc, cover_ι]

end Effective

section Effective2

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
  (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
  {S : Scheme.{u}} (j : S ⟶ G) (V : S.Opens)
  [UniversallyOpen (amap L i j)] [Flat (amap L i j)] [LocallyOfFinitePresentation (amap L i j)]
  (hV : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V) {Y : Scheme.{u}} (π : V.toScheme ⟶ Y)
  (w : (q₁ L i j ∣_ V) ≫ π = (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ π)
  (hRπ : IsPullback (q₁ L i j ∣_ V) (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) π π)
  (hU : pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V = L.action i ⁻¹ᵁ ActionImageOpen L i j V)

include LN hi hRπ in

theorem effective :
    IsPullback (P₁ L i j V) (P₂ L i j V hU) (descendedQuotientMap L i LN hi j V hV π w) (descendedQuotientMap L i LN hi j V hV π w) := by
  have sq : P₁ L i j V ≫ descendedQuotientMap L i LN hi j V hV π w = P₂ L i j V hU ≫ descendedQuotientMap L i LN hi j V hV π w :=
    square L i LN hi j V hV π w hU
  let κ := pullback.lift (P₁ L i j V) (P₂ L i j V hU) sq
  have hκ₁ : κ ≫ pullback.fst _ _ = P₁ L i j V := pullback.lift_fst _ _ _
  have hκ₂ : κ ≫ pullback.snd _ _ = P₂ L i j V hU := pullback.lift_snd _ _ _

  haveI : Mono κ := ⟨fun {T} a b h => by
    have h1 : a ≫ P₁ L i j V = b ≫ P₁ L i j V := by rw [← hκ₁, ← Category.assoc, h, Category.assoc]
    have h2 : a ≫ P₂ L i j V hU = b ≫ P₂ L i j V hU := by rw [← hκ₂, ← Category.assoc, h, Category.assoc]
    rw [← cancel_mono (pullback.snd (i ≫ f) f ⁻¹ᵁ ActionImageOpen L i j V).ι]
    apply eq_of_snd_eq_of_action_eq L i LN hi
    · rw [Category.assoc, Category.assoc, ← P₁_ι, ← Category.assoc, h1, Category.assoc]
    · rw [Category.assoc, Category.assoc, ← P₂_ι L i j V hU, ← Category.assoc, h2, Category.assoc]⟩

  let pp := descendedQuotientMap L i LN hi j V hV π w
  let d₁ := pullback.fst (pullback.fst pp pp) (cover L i j V)
  let e₁ := pullback.fst (d₁ ≫ pullback.snd pp pp) (cover L i j V)
  let cc := e₁ ≫ d₁
  let c₁ := e₁ ≫ pullback.snd (pullback.fst pp pp) (cover L i j V)
  let c₂ := pullback.snd (d₁ ≫ pullback.snd pp pp) (cover L i j V)
  have hcc₁ : cc ≫ pullback.fst pp pp = c₁ ≫ cover L i j V := by
    show (e₁ ≫ d₁) ≫ pullback.fst pp pp = (e₁ ≫ pullback.snd (pullback.fst pp pp) (cover L i j V)) ≫ cover L i j V
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hcc₂ : cc ≫ pullback.snd pp pp = c₂ ≫ cover L i j V := by
    show (e₁ ≫ d₁) ≫ pullback.snd pp pp = _
    rw [Category.assoc]; exact pullback.condition
  have hc : c₁ ≫ cover L i j V ≫ pp = c₂ ≫ cover L i j V ≫ pp := by
    rw [← Category.assoc, ← hcc₁, Category.assoc, pullback.condition, ← Category.assoc, hcc₂, Category.assoc]
  obtain ⟨s, hs₁, hs₂⟩ := exists_section L i LN hi j V hV π w hRπ hU c₁ c₂ hc
  have hsκ : s ≫ κ = cc := by
    apply pullback.hom_ext
    · rw [Category.assoc, hκ₁, hs₁, hcc₁]
    · rw [Category.assoc, hκ₂, hs₂, hcc₂]

  have hsplit : IsSplitEpi (pullback.fst cc κ) :=
    IsSplitEpi.mk' ⟨pullback.lift (𝟙 _) s (by rw [Category.id_comp, hsκ]), pullback.lift_fst _ _ _⟩
  have hiso : IsIso (pullback.fst cc κ) := isIso_of_mono_of_isSplitEpi _

  have hQ : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) cc :=
    ⟨⟨(inferInstance : Surjective (e₁ ≫ d₁)), (inferInstance : Flat (e₁ ≫ d₁))⟩,
      (inferInstance : LocallyOfFinitePresentation (e₁ ≫ d₁))⟩
  haveI hκ : IsIso κ := (MorphismProperty.isomorphisms.iff κ).1
    (MorphismProperty.of_pullback_fst_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) hQ ((MorphismProperty.isomorphisms.iff _).2 hiso))
  exact IsPullback.of_iso_pullback ⟨sq⟩ (asIso κ) hκ₁ hκ₂

end Effective2

end SliceQuotientSaturation
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_fppf_quotient_of_sliceQuotient.SliceQuotientSaturation"

open SliceQuotientSaturation in
theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (V : S.Opens) (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V = (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ V) [Nonempty (V.toScheme)]
    {Y : Scheme.{u}} (π : V.toScheme ⟶ Y) (w : ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ≫ π = (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ≫ π)
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    (hRπ : IsPullback ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) π π) (hcoeq : IsColimit (Cofork.ofπ π w)) :
    ∃ (U : G.Opens) (hU : CategoryTheory.Limits.pullback.snd (i ≫ f) f ⁻¹ᵁ U = L.action i ⁻¹ᵁ U),
      Nonempty (U.toScheme) ∧
      ∃ (Y : Scheme.{u}) (p : (U).toScheme ⟶ Y),
        (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U) ≫ p =
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) ≫ p ∧
        Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
        IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U)
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) p p := by
  haveI := hEt
  haveI : Smooth (amap L i j) := inferInstance
  haveI : Flat (amap L i j) := instFlatOfSmooth _
  haveI : LocallyOfFinitePresentation (amap L i j) := inferInstance
  haveI : UniversallyOpen (amap L i j) := inferInstance
  haveI : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth h _
  haveI : Flat (i ≫ f) := inferInstance
  haveI : QuasiCompact (i ≫ f) := inferInstance
  haveI : Smooth f := SmoothOfRelativeDimension.smooth g f
  haveI : LocallyOfFinitePresentation f := inferInstance
  haveI : LocallyOfFiniteType f := inferInstance
  have hU := actionImageOpen_saturated L i LN hi j V
  refine ⟨ActionImageOpen L i j V, hU, nonempty_actionImageOpen L i LN j V, Y, descendedQuotientMap L i LN hi j V hV π w,
    square L i LN hi j V hV π w hU, flat_descendedQuotientMap L i LN hi j V hV π w,
    locallyOfFinitePresentation_descendedQuotientMap L i LN hi j V hV π w hcoeq, quasiCompact_descendedQuotientMap L i LN hi j V hV π w,
    surjective_descendedQuotientMap L i LN hi j V hV π w, effective L i LN hi j V hV π w hRπ hU⟩
end
end S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_fppf_quotient_of_sliceQuotient
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_opens_saturated_fppf_quotient_of_sliceQuotient
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (V : S.Opens) (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V = (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ V) [Nonempty (V.toScheme)]
    {Y : Scheme.{u}} (π : V.toScheme ⟶ Y) (w : ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ≫ π = (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ≫ π)
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    (hRπ : IsPullback ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) π π) (hcoeq : IsColimit (Cofork.ofπ π w)) :
    ∃ (U : G.Opens) (hU : CategoryTheory.Limits.pullback.snd (i ≫ f) f ⁻¹ᵁ U = L.action i ⁻¹ᵁ U),
      Nonempty (U.toScheme) ∧
      ∃ (Y : Scheme.{u}) (p : (U).toScheme ⟶ Y),
        (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U) ≫ p =
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) ≫ p ∧
        Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
        IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U)
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) p p := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_fppf_quotient_of_sliceQuotient.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_fppf_quotient_of_isClosedImmersion_of_isAlgClosed

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    ∃ (U : G.Opens) (hU : CategoryTheory.Limits.pullback.snd (i ≫ f) f ⁻¹ᵁ U = L.action i ⁻¹ᵁ U),
      Nonempty (U.toScheme) ∧
      ∃ (Y : Scheme.{u}) (p : (U).toScheme ⟶ Y),
        (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U) ≫ p =
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) ≫ p ∧
        Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
        IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U)
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) p p := by
  obtain ⟨S, j, hSaff, hSne, hSsm, hEt⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_affine_etale_slice_of_isAlgClosed k f L g i LN h hi
  haveI := hSaff; haveI := hSne; haveI := hSsm
  haveI : Smooth (j ≫ f) := SmoothOfRelativeDimension.smooth (g - h) (j ≫ f)
  haveI : LocallyOfFiniteType (j ≫ f) := inferInstance
  obtain ⟨V, hV, hVne, hf1, hfl1, hlfp1, hf2, hfl2, hlfp2, hmono, hequiv, isAffineOpen_coverInter⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_saturated_finiteLocallyFree_sliceRelation_of_etale
      k f L g i LN h hi S j hEt
  haveI := hVne; haveI := hf1; haveI := hfl1; haveI := hlfp1; haveI := hf2; haveI := hfl2; haveI := hlfp2
  obtain ⟨Y, π, w, hπf, hπfl, hπlfp, hπsurj, hRπ, ⟨hcoeq⟩⟩ :=
    AlgebraicGeometry.Scheme.exists_quotient_of_finiteLocallyFree_equivalenceRelation _ _ hmono hequiv isAffineOpen_coverInter
  haveI := hπf; haveI := hπfl; haveI := hπlfp; haveI := hπsurj
  exact GoodReductionJacobian.RelativeGroupLaw.exists_opens_saturated_fppf_quotient_of_sliceQuotient
    k f L g i LN h hi S j hEt V hV π w hRπ hcoeq
end S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_fppf_quotient_of_isClosedImmersion_of_isAlgClosed
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_opens_saturated_fppf_quotient_of_isClosedImmersion_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :
    ∃ (U : G.Opens) (hU : CategoryTheory.Limits.pullback.snd (i ≫ f) f ⁻¹ᵁ U = L.action i ⁻¹ᵁ U),
      Nonempty (U.toScheme) ∧
      ∃ (Y : Scheme.{u}) (p : (U).toScheme ⟶ Y),
        (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U) ≫ p =
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) ≫ p ∧
        Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ Surjective p ∧
        IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f ∣_ U)
          (((CategoryTheory.Limits.pullback (i ≫ f) f).isoOfEq hU).hom ≫ (L.action i ∣_ U)) p p := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_fppf_quotient_of_isClosedImmersion_of_isAlgClosed.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_fppf_quotient_isPullback_action_of_isClosedImmersion

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
      (n : SchemeHomOver t (i ≫ f)), ∃ n' : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
            (L.inv t x)) :
    ∃ (Q : Scheme.{u}) (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q)
      (w : CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ q = L.action i ≫ q),
      q ≫ fQ = f ∧ IsSeparated fQ ∧ QuasiCompact fQ ∧
      Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q ∧
      IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) q q ∧
      Nonempty (IsColimit (Cofork.ofπ q w)) := by
  classical
  obtain ⟨hst, -, -, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.action_shear_and_equivalence_of_isClosedImmersion L i LN hi
  obtain ⟨U, hU, hne, hloc⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_saturated_fppf_quotient_of_isClosedImmersion_of_isAlgClosed k f L g i LN h hi
  haveI := hne
  haveI : Smooth f := SmoothOfRelativeDimension.smooth g f
  have cover :=
    GoodReductionJacobian.RelativeGroupLaw.forall_exists_opens_saturated_fppf_quotient_of_isAlgClosed k f L i U hU hloc
  choose W hW hxW hlocW using cover
  obtain ⟨Q, q, w, hflat, hlfp, hqc, hsurj, hR, ⟨hcoeq⟩⟩ :=
    AlgebraicGeometry.Scheme.exists_fppf_quotient_of_forall_exists_quotient_restrict (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) W hxW hW hlocW

  let fQ : Q ⟶ Spec (CommRingCat.of k) := hcoeq.desc (Cofork.ofπ f hst.symm)
  have hq : q ≫ fQ = f := hcoeq.fac (Cofork.ofπ f hst.symm) Limits.WalkingParallelPair.one
  haveI := hflat; haveI := hlfp; haveI := hqc; haveI := hsurj
  obtain ⟨hsep, hqc'⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.isSeparated_and_quasiCompact_of_isPullback_action_of_surjective k f L i fQ q hq hR
  exact ⟨Q, fQ, q, w, hq, hsep, hqc', hflat, hlfp, hsurj, hR, ⟨hcoeq⟩⟩
end S_GoodReductionJacobian_RelativeGroupLaw_exists_fppf_quotient_isPullback_action_of_isClosedImmersion
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_fppf_quotient_isPullback_action_of_isClosedImmersion
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
      (n : SchemeHomOver t (i ≫ f)), ∃ n' : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
            (L.inv t x)) :
    ∃ (Q : Scheme.{u}) (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q)
      (w : CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ q = L.action i ≫ q),
      q ≫ fQ = f ∧ IsSeparated fQ ∧ QuasiCompact fQ ∧
      Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q ∧
      IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) q q ∧
      Nonempty (IsColimit (Cofork.ofπ q w)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_fppf_quotient_isPullback_action_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
      (n : SchemeHomOver t (i ≫ f)), ∃ n' : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
            (L.inv t x)) :
    ∃ (Q : Scheme.{u}) (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
      (q : SchemeHomOver f fQ),
      IsSeparated fQ ∧ QuasiCompact fQ ∧ SmoothOfRelativeDimension (g - h) fQ ∧ h ≤ g ∧
      SmoothOfRelativeDimension h q.1 ∧ Surjective q.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
          LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q)) ∧
      (L.IsCommutative → LQ.IsCommutative) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
          ∃ y : SchemeHomOver t (i ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) := by
  obtain ⟨Q, fQ, q, w, hq, hsep, hqc, hflat, hlfp, hsurj, hR, ⟨hcoeq⟩⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_fppf_quotient_isPullback_action_of_isClosedImmersion
      k f L g i LN h hi hnormal
  haveI := hflat; haveI := hlfp; haveI := hsurj; haveI := hsep
  haveI hqqc : QuasiCompact q := by
    have : QuasiCompact (q ≫ fQ) := by rw [hq]; infer_instance
    exact QuasiCompact.of_comp q fQ
  let q' : SchemeHomOver f fQ := ⟨q, hq⟩
  obtain ⟨LQ, hhom, hcomm, hker⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_relativeGroupLaw_quotient_of_isPullback_action_of_surjective
      L i LN hi hnormal q' w hR hcoeq
  haveI : Nonempty N := ⟨(LN.one (𝟙 _)).1.base (IsLocalRing.closedPoint k)⟩
  obtain ⟨hqs, hQs, hle⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.smoothOfRelativeDimension_of_isPullback_action_of_surjective
      k f L g i h fQ q hq hR
  exact ⟨Q, fQ, LQ, q', hsep, hqc, hQs, hle, hqs, hsurj, hhom, hcomm, hker⟩

end S_GoodReductionJacobian_RelativeGroupLaw_exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.actionSndPoint_coe GoodReductionJacobian.RelativeGroupLaw.actionFstPoint_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (hnormal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
      (n : SchemeHomOver t (i ≫ f)), ∃ n' : SchemeHomOver t (i ≫ f),
        NeronModelInfra.schemeHomOverComp n' (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (L.mul t x (NeronModelInfra.schemeHomOverComp n (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
            (L.inv t x)) :
    ∃ (Q : Scheme.{u}) (fQ : Q ⟶ Spec (CommRingCat.of k)) (LQ : RelativeGroupLaw k fQ)
      (q : SchemeHomOver f fQ),
      IsSeparated fQ ∧ QuasiCompact fQ ∧ SmoothOfRelativeDimension (g - h) fQ ∧ h ≤ g ∧
      SmoothOfRelativeDimension h q.1 ∧ Surjective q.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
          LQ.mul t (NeronModelInfra.schemeHomOverComp x q) (NeronModelInfra.schemeHomOverComp y q)) ∧
      (L.IsCommutative → LQ.IsCommutative) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp x q = LQ.one t ↔
          ∃ y : SchemeHomOver t (i ≫ f),
            NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = x) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_quotient_smoothOfRelativeDimension_sub_of_isClosedImmersion_of_isAlgClosed.solution
end
