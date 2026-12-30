import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianSliceRelationSwap
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_etale_isSeparated_quasiCompact_pullback_snd_action_slice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) :
    Etale (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∧
    IsSeparated (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∧
    QuasiCompact (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) := by
  haveI := hEt

  have haf : (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ≫ f =
        CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f := by
    have h1 : L.action i ≫ f = CategoryTheory.Limits.pullback.snd (i ≫ f) f ≫ f := L.action_over i
    rw [Category.assoc, h1, ← Category.assoc, pullback.lift_snd, Category.assoc]
  have : IsAffineHom (j ≫ f) := isAffineHom_of_isAffine _
  have hqc : QuasiCompact ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ≫ f) := by
    rw [haf]; infer_instance
  have hsep : IsSeparated ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ≫ f) := by
    rw [haf]; infer_instance
  have : QuasiCompact (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) :=
    .of_comp _ f
  have : IsSeparated (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) :=
    .of_comp _ f
  exact ⟨inferInstance, inferInstance, inferInstance⟩
end S_GoodReductionJacobian_RelativeGroupLaw_etale_isSeparated_quasiCompact_pullback_snd_action_slice
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.etale_isSeparated_quasiCompact_pullback_snd_action_slice
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) :
    Etale (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∧
    IsSeparated (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∧
    QuasiCompact (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_etale_isSeparated_quasiCompact_pullback_snd_action_slice.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace ActionMapFiniteLocus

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

section Translations

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) {S : Scheme.{u}} (j : S ⟶ G)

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

omit LN in
theorem actionMap_over_snd : amap L i j ≫ f = pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f := by
  show (pullback.map _ _ _ _ _ _ _ _ _ ≫ L.action i) ≫ f = _
  rw [Category.assoc, RelativeGroupLaw.action_over, RelativeGroupLaw.actionSource, ← Category.assoc,
    pullback.lift_snd, Category.assoc]

omit LN in
theorem actionMap_over_fst : amap L i j ≫ f = pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f := by
  rw [actionMap_over_snd, pullback.condition]

end Translations

section Generic

variable {k : Type u} [Field k] {H : Scheme.{u}} {g : H ⟶ Spec (CommRingCat.of k)} (M : RelativeGroupLaw k g)

def cst (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) : SchemeHomOver g g :=
  GoodReductionJacobian.schemeHomOverComp g (Category.comp_id g) P

@[scoped simp] theorem cst_coe (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) : (cst P).1 = g ≫ P.1 := rfl

def tautologicalPoint : SchemeHomOver g g := ⟨𝟙 H, Category.id_comp _⟩

@[scoped simp] theorem tautologicalPoint_coe : (tautologicalPoint : SchemeHomOver g g).1 = 𝟙 H := rfl

private def _root_.ActionMapFiniteLocus.trans (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) : H ⟶ H := (M.mul g (cst P) tautologicalPoint).1

p2m_export "ActionMapFiniteLocus" "trans"
theorem trans_over (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) : trans M P ≫ g = g := (M.mul g (cst P) tautologicalPoint).2

theorem comp_trans (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ H) (hx : x ≫ g = t) :
    x ≫ trans M P = (M.mul t ⟨t ≫ P.1, by rw [Category.assoc, P.2, Category.comp_id]⟩ ⟨x, hx⟩).1 := by
  have h := congrArg Subtype.val (M.mul_natural g t x hx (cst P) tautologicalPoint)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
  unfold trans
  rw [h]
  apply mul_coe_congr M rfl
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, cst_coe, ← Category.assoc, hx]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, tautologicalPoint_coe, Category.comp_id]

theorem cst_mul (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    M.mul g (cst Q) (cst P) = cst (M.mul (𝟙 _) Q P) := by
  unfold cst
  exact (M.mul_natural (𝟙 _) g g (Category.comp_id g) Q P).symm

theorem cst_one : cst (M.one (𝟙 (Spec (CommRingCat.of k)))) = (M.one g : SchemeHomOver g g) := by
  unfold cst
  exact M.one_natural (𝟙 _) g g (Category.comp_id g)

theorem trans_trans (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    trans M P ≫ trans M Q = trans M (M.mul (𝟙 _) Q P) := by
  rw [comp_trans M Q g (trans M P) (trans_over M P)]
  have hP : (⟨trans M P, trans_over M P⟩ : SchemeHomOver g g) = M.mul g (cst P) tautologicalPoint := Subtype.ext rfl
  have hQ : (⟨g ≫ Q.1, by rw [Category.assoc, Q.2, Category.comp_id]⟩ : SchemeHomOver g g) = cst Q := Subtype.ext rfl
  rw [hP, hQ, ← M.mul_assoc, cst_mul]
  rfl

theorem trans_one : trans M (M.one (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 H := by
  unfold trans
  rw [cst_one, M.one_mul]
  rfl

theorem trans_inv_comp (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    trans M P ≫ trans M (M.inv (𝟙 _) P) = 𝟙 H := by
  rw [trans_trans, M.inv_mul_cancel, trans_one]

theorem trans_comp_inv (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) :
    trans M (M.inv (𝟙 _) P) ≫ trans M P = 𝟙 H := by
  rw [trans_trans, M.mul_inv_cancel, trans_one]

def transIso (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) : H ≅ H where
  hom := trans M P
  inv := trans M (M.inv (𝟙 _) P)
  hom_inv_id := trans_inv_comp M P
  inv_hom_id := trans_comp_inv M P

scoped instance isIso_trans (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g) : IsIso (trans M P) :=
  (transIso M P).isIso_hom

end Generic

section Equivariance

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) (LN : RelativeGroupLaw k (i ≫ f)) {S : Scheme.{u}} (j : S ⟶ G)

variable (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))

def transNS (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)) :
    pullback (i ≫ f) (j ≫ f) ⟶ pullback (i ≫ f) (j ≫ f) :=
  pullback.map (i ≫ f) (j ≫ f) (i ≫ f) (j ≫ f) (trans LN Q) (𝟙 S) (𝟙 _)
    (by rw [Category.comp_id, trans_over]) (by rw [Category.comp_id, Category.id_comp])

scoped instance isIso_transNS (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)) : IsIso (transNS i LN j Q) := by
  unfold transNS
  infer_instance

theorem transNS_fst (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)) :
    transNS i LN j Q ≫ pullback.fst _ _ = pullback.fst _ _ ≫ trans LN Q := pullback.lift_fst _ _ _

theorem transNS_snd (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)) :
    transNS i LN j Q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ 𝟙 S := pullback.lift_snd _ _ _

include hi in

theorem amap_comp_translation (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)) :
    amap L i j ≫ trans L (auxiliaryPoint i Q) = transNS i LN j Q ≫ amap L i j := by

  have ht' : transNS i LN j Q ≫ pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f = pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f := by
    rw [← Category.assoc, transNS_fst, Category.assoc, trans_over]
  rw [comp_actionMap L i j (transNS i LN j Q) _ ht',
    comp_trans L (auxiliaryPoint i Q) (pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f) (amap L i j) (actionMap_over_fst L i j)]

  have ha : (⟨amap L i j, actionMap_over_fst L i j⟩ : SchemeHomOver (pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f) f) =
      L.mul _ (auxiliaryPoint i ⟨pullback.fst (i ≫ f) (j ≫ f), rfl⟩)
        ⟨pullback.snd (i ≫ f) (j ≫ f) ≫ j, by rw [Category.assoc, ← pullback.condition]⟩ := by
    apply Subtype.ext
    have := comp_actionMap L i j (𝟙 _) (pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f) (by rw [Category.id_comp])
    rw [Category.id_comp] at this
    change amap L i j = _
    rw [this]
    apply mul_coe_congr L rfl
    · simp only [inclusionPoint_coe, Category.id_comp]
    · show 𝟙 _ ≫ pullback.snd _ _ ≫ j = pullback.snd _ _ ≫ j
      rw [Category.id_comp]

  have hN : (auxiliaryPoint i ⟨transNS i LN j Q ≫ pullback.fst (i ≫ f) (j ≫ f), ht'⟩ :
      SchemeHomOver (pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f) f) =
      L.mul _ ⟨(pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f) ≫ (auxiliaryPoint i Q).1, by
          rw [Category.assoc, (auxiliaryPoint i Q).2, Category.comp_id]⟩
        (auxiliaryPoint i ⟨pullback.fst (i ≫ f) (j ≫ f), rfl⟩) := by
    have h1 : (⟨transNS i LN j Q ≫ pullback.fst (i ≫ f) (j ≫ f), ht'⟩ :
        SchemeHomOver (pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f) (i ≫ f)) =
        LN.mul _ ⟨(pullback.fst (i ≫ f) (j ≫ f) ≫ i ≫ f) ≫ Q.1, by rw [Category.assoc, Q.2, Category.comp_id]⟩
          ⟨pullback.fst (i ≫ f) (j ≫ f), rfl⟩ := by
      apply Subtype.ext
      show transNS i LN j Q ≫ pullback.fst (i ≫ f) (j ≫ f) = _
      rw [transNS_fst, comp_trans LN Q _ _ rfl]
    rw [h1, inclusionPoint_mul L i LN hi]
    congr 1
  rw [ha, hN, L.mul_assoc]
  apply mul_coe_congr L rfl _ _ _ _ rfl
  apply mul_coe_congr L rfl _ _ _ _ rfl
  show pullback.snd (i ≫ f) (j ≫ f) ≫ j = transNS i LN j Q ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j
  rw [← Category.assoc, transNS_snd, Category.comp_id]

omit LN hi in
theorem preimage_mono' {X Y : Scheme.{u}} (a : X ⟶ Y) {U V : Y.Opens} (h : U ≤ V) :
    a ⁻¹ᵁ U ≤ a ⁻¹ᵁ V := fun _ hx => h hx

omit LN hi in
theorem isFinite_restrict_congr {X Y : Scheme.{u}} {a b : X ⟶ Y} (e : a = b) (W : Y.Opens) (h : IsFinite (a ∣_ W)) :
    IsFinite (b ∣_ W) := by
  subst e; exact h

include hi in

theorem isFinite_restrict_preimage_trans (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f))
    (W : G.Opens) (hW : IsFinite (amap L i j ∣_ W)) :
    IsFinite (amap L i j ∣_ (trans L (auxiliaryPoint i Q) ⁻¹ᵁ W)) := by
  haveI := hW
  haveI : IsFinite (transNS i LN j Q) := MorphismProperty.of_isIso @IsFinite _
  have h1 : IsFinite ((transNS i LN j Q ≫ amap L i j) ∣_ W) := by
    rw [morphismRestrict_comp]
    exact MorphismProperty.comp_mem @IsFinite _ _ (IsZariskiLocalAtTarget.restrict (P := @IsFinite) ‹IsFinite (transNS i LN j Q)› _) hW
  have h2 : IsFinite ((amap L i j ≫ trans L (auxiliaryPoint i Q)) ∣_ W) :=
    isFinite_restrict_congr (amap_comp_translation L i LN j hi Q).symm W h1
  rw [morphismRestrict_comp] at h2
  exact (MorphismProperty.cancel_right_of_respectsIso @IsFinite _ _).1 h2

end Equivariance

end ActionMapFiniteLocus
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable.ActionMapFiniteLocus"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable.ActionMapFiniteLocus"

open ActionMapFiniteLocus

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
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) :
    ∃ U : G.Opens,
      IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ U) ∧
      (∀ W : G.Opens, IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ W) → W ≤ U) ∧
      (∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
        (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U = U) := by

  refine ⟨sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)}, ?_, fun W hW => le_sSup hW, ?_⟩
  ·
    apply IsZariskiLocalAtTarget.of_iSup_eq_top
      (fun W : {W : G.Opens // IsFinite (amap L i j ∣_ W)} =>
        (sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)}).ι ⁻¹ᵁ W.1)
    · rw [← Scheme.Hom.preimage_iSup]
      have hs : (⨆ W : {W : G.Opens // IsFinite (amap L i j ∣_ W)}, W.1) =
          sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)} := (sSup_eq_iSup' _).symm
      rw [hs]
      exact Scheme.Opens.ι_preimage_self _
    · rintro ⟨W, hW⟩
      haveI := hW
      have hle : W ≤ sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)} := le_sSup hW
      have heq : (sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)}).ι ''ᵁ
          ((sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)}).ι ⁻¹ᵁ W) = W := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
        exact hle
      have h : IsFinite (amap L i j ∣_ ((sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)}).ι ''ᵁ
          ((sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)}).ι ⁻¹ᵁ W))) := by rw [heq]; exact hW
      exact (MorphismProperty.arrow_mk_iso_iff @IsFinite (morphismRestrictRestrict _ _ _)).2 h
  ·
    intro n hn
    have key : ∀ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f)),
        trans L (auxiliaryPoint i Q) ⁻¹ᵁ sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)} ≤
          sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)} := by
      intro Q
      rw [sSup_eq_iSup', Scheme.Hom.preimage_iSup]
      refine iSup_le fun W => ?_
      rw [← sSup_eq_iSup']
      exact le_sSup (isFinite_restrict_preimage_trans L i LN j hi Q W.1 W.2)
    have htr : (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 =
        trans L (auxiliaryPoint i ⟨n, hn⟩) := rfl
    rw [htr]
    apply le_antisymm (key ⟨n, hn⟩)

    have hinv := key (LN.inv (𝟙 _) ⟨n, hn⟩)
    have hcomp : trans L (auxiliaryPoint i ⟨n, hn⟩) ≫ trans L (auxiliaryPoint i (LN.inv (𝟙 _) ⟨n, hn⟩)) = 𝟙 G := by
      rw [inclusionPoint_inv L i LN hi, trans_inv_comp]
    calc sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)}
        = (trans L (auxiliaryPoint i ⟨n, hn⟩) ≫ trans L (auxiliaryPoint i (LN.inv (𝟙 _) ⟨n, hn⟩))) ⁻¹ᵁ
            sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)} := by rw [hcomp]; rfl
      _ = trans L (auxiliaryPoint i ⟨n, hn⟩) ⁻¹ᵁ (trans L (auxiliaryPoint i (LN.inv (𝟙 _) ⟨n, hn⟩)) ⁻¹ᵁ
            sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)}) := rfl
      _ ≤ trans L (auxiliaryPoint i ⟨n, hn⟩) ⁻¹ᵁ sSup {W : G.Opens | IsFinite (amap L i j ∣_ W)} :=
            preimage_mono' _ hinv
end S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) :
    ∃ U : G.Opens,
      IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ U) ∧
      (∀ W : G.Opens, IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ W) → W ≤ U) ∧
      (∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
        (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U = U) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_preimage_eq_preimage_and_isFinite_pullback_snd_action_slice_of_stable

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace SliceSatFin29

theorem comp_base_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).base x = g.base (f.base x) := rfl

theorem opens_eq_of_forall_isClosed_iff {X : Type u} [TopologicalSpace X] [JacobsonSpace X]
    {O₁ O₂ : TopologicalSpace.Opens X}
    (h : ∀ x : X, IsClosed ({x} : Set X) → (x ∈ O₁ ↔ x ∈ O₂)) : O₁ = O₂ := by
  have key : ∀ {P Q : TopologicalSpace.Opens X},
      (∀ x : X, IsClosed ({x} : Set X) → x ∈ P → x ∈ Q) → P ≤ Q := by
    intro P Q hPQ x hxP
    by_contra hxQ
    obtain ⟨y, ⟨hyP, hyQ⟩, hycl⟩ :=
      nonempty_inter_closedPoints (Z := (P : Set X) ∩ (Q : Set X)ᶜ) ⟨x, hxP, hxQ⟩
        (P.2.isLocallyClosed.inter Q.2.isClosed_compl.isLocallyClosed)
    exact hyQ (hPQ y hycl hyP)
  exact le_antisymm (key fun x hx => (h x hx).1) (key fun x hx => (h x hx).2)

theorem pullback_snd_congr (P : MorphismProperty Scheme.{u}) {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    {g g' : Y ⟶ Z} (e : g = g') (h : P (pullback.snd f g)) : P (pullback.snd f g') := by
  subst e; exact h

theorem morphismRestrict_pullback_snd (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    [P.IsStableUnderBaseChange] {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (U : Z.Opens)
    (hf : P (f ∣_ U)) : P (pullback.snd f g ∣_ (g ⁻¹ᵁ U)) := by
  have h1 : P (pullback.snd f U.ι) := by
    delta morphismRestrict at hf
    rwa [P.cancel_left_of_respectsIso] at hf
  have h2 : P (pullback.snd (pullback.snd f U.ι) (g ∣_ U)) := P.pullback_snd _ _ h1
  rw [← pullbackLeftPullbackSndIso_hom_snd f U.ι (g ∣_ U), P.cancel_left_of_respectsIso] at h2
  have h3 : P (pullback.snd f ((g ⁻¹ᵁ U).ι ≫ g)) := pullback_snd_congr P f (morphismRestrict_ι g U) h2
  delta morphismRestrict
  rw [P.cancel_left_of_respectsIso]
  rw [← pullbackLeftPullbackSndIso_hom_snd f g (g ⁻¹ᵁ U).ι, P.cancel_left_of_respectsIso]
  exact h3

section GroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem mul_val_congr {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of k)} (e : t = t')
    (x y : SchemeHomOver t f) (x' y' : SchemeHomOver t' f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t' x' y').1 := by
  subst e
  obtain ⟨x, _⟩ := x; obtain ⟨x', _⟩ := x'; obtain ⟨y, _⟩ := y; obtain ⟨y', _⟩ := y'
  simp only at hx hy
  subst hx; subst hy
  rfl

theorem comp_translation {N : Scheme.{u}} (i : N ⟶ G) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ G) (hx : x ≫ f = t) :
    x ≫ (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 =
      (L.mul t ⟨t ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨x, hx⟩).1 := by
  have h := congrArg Subtype.val
    (L.mul_natural f t x hx ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩
      ⟨𝟙 G, Category.id_comp _⟩)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
  rw [h]
  apply mul_val_congr L rfl
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, hx]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.comp_id]

noncomputable abbrev amap {N S : Scheme.{u}} (i : N ⟶ G) (j : S ⟶ G) : pullback (i ≫ f) (j ≫ f) ⟶ G :=
  CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i

theorem comp_action {N S : Scheme.{u}} (i : N ⟶ G) (j : S ⟶ G) {T : Scheme.{u}}
    (ζ : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) (j ≫ f)) :
    ζ ≫ amap L i j =
      (L.mul (ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f)
        ⟨ζ ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f) ≫ i, by
          simp only [Category.assoc]; rw [CategoryTheory.Limits.pullback.condition]⟩
        ⟨ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j, by simp only [Category.assoc]⟩).1 := by
  have hfst : CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
      CategoryTheory.Limits.pullback.fst (i ≫ f) f = CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f) ≫ 𝟙 N :=
    CategoryTheory.Limits.pullback.lift_fst _ _ _
  have hsnd : CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
      CategoryTheory.Limits.pullback.snd (i ≫ f) f = CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j :=
    CategoryTheory.Limits.pullback.lift_snd _ _ _
  show ζ ≫ (_ ≫ L.action i) = _
  rw [← Category.assoc, L.action_def]
  have h := congrArg Subtype.val
    (L.mul_natural (RelativeGroupLaw.actionSource f i) _
      (ζ ≫ CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)) rfl
      (L.actionFstPoint i) (L.actionSndPoint i))
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
  rw [h]
  apply mul_val_congr L
  · simp only [RelativeGroupLaw.actionSource, Category.assoc, reassoc_of% hsnd]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.actionFstPoint_coe, Category.assoc,
      reassoc_of% hfst]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.actionSndPoint_coe, Category.assoc,
      hsnd]

theorem actionMap_over_snd {N S : Scheme.{u}} (i : N ⟶ G) (j : S ⟶ G) :
    amap L i j ≫ f = CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f := by
  show (CategoryTheory.Limits.pullback.map _ _ _ _ _ _ _ _ _ ≫ L.action i) ≫ f = _
  rw [Category.assoc, RelativeGroupLaw.action_over, RelativeGroupLaw.actionSource, ← Category.assoc,
    CategoryTheory.Limits.pullback.lift_snd, Category.assoc]

theorem preimage_fst_snd_eq_preimage_snd [IsAlgClosed k] {N S : Scheme.{u}} (i : N ⟶ G) (j : S ⟶ G)
    [LocallyOfFiniteType (j ≫ f)] (hEt : Etale (amap L i j)) (U : G.Opens)
    (hHeckePieceStable : ∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
      (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩
        ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U = U) :
    (pullback.fst (amap L i j) j ≫ pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ (j ⁻¹ᵁ U) =
      (pullback.snd (amap L i j) j) ⁻¹ᵁ (j ⁻¹ᵁ U) := by
  haveI := hEt
  haveI : LocallyOfFiniteType (amap L i j) := inferInstance
  haveI : JacobsonSpace ↥(pullback (amap L i j) j) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd (amap L i j) j ≫ j ≫ f)
  apply opens_eq_of_forall_isClosed_iff
  intro z hz
  set ρ := pointOfClosedPoint (pullback.snd (amap L i j) j ≫ j ≫ f) z hz with hρ
  have hρq : ρ ≫ pullback.snd (amap L i j) j ≫ j ≫ f = 𝟙 _ := pointOfClosedPoint_comp _ z hz
  have hρpt : ρ.base (IsLocalRing.closedPoint k) = z := pointOfClosedPoint_apply _ z hz _
  have hp2 : ρ ≫ pullback.snd (amap L i j) j ≫ j = (ρ ≫ pullback.fst (amap L i j) j) ≫ amap L i j := by
    rw [Category.assoc, pullback.condition]
  have hζq : (ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f = 𝟙 _ := by
    rw [← actionMap_over_snd L i j, ← Category.assoc, ← hp2, Category.assoc]
    exact hρq
  have hn : ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.fst (i ≫ f) (j ≫ f)) ≫ i ≫ f = 𝟙 _ := by
    rw [Category.assoc, pullback.condition]; exact hζq
  have hx : ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j) ≫ f = 𝟙 _ := by
    simpa only [Category.assoc] using hζq
  have h1 := comp_action L i j (ρ ≫ pullback.fst (amap L i j) j)
  have h2 := comp_translation L i ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.fst (i ≫ f) (j ≫ f)) hn (𝟙 _)
    ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j) hx
  have h12 : (ρ ≫ pullback.fst (amap L i j) j) ≫ amap L i j =
      ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j) ≫
        (L.mul f ⟨f ≫ ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.fst (i ≫ f) (j ≫ f)) ≫ i, by
            rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 := by
    rw [h1, h2]
    apply mul_val_congr L hζq
    · simp only [Category.id_comp, Category.assoc]
    · rfl
  have hstab := hHeckePieceStable ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.fst (i ≫ f) (j ≫ f)) hn
  rw [← hρpt]
  change ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j).base (IsLocalRing.closedPoint k) ∈
      (U : Set G) ↔ (ρ ≫ pullback.snd (amap L i j) j ≫ j).base (IsLocalRing.closedPoint k) ∈ (U : Set G)
  rw [hp2, h12, comp_base_apply _ (L.mul f _ _).1]
  constructor
  · intro hmem
    have hpre : ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j).base
        (IsLocalRing.closedPoint k) ∈
        (L.mul f ⟨f ≫ ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.fst (i ≫ f) (j ≫ f)) ≫ i, by
            rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U := by
      rw [hstab]; exact hmem
    exact hpre
  · intro hmem
    have hpre : ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.snd (i ≫ f) (j ≫ f) ≫ j).base
        (IsLocalRing.closedPoint k) ∈
        (L.mul f ⟨f ≫ ((ρ ≫ pullback.fst (amap L i j) j) ≫ pullback.fst (i ≫ f) (j ≫ f)) ≫ i, by
            rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U := hmem
    rw [hstab] at hpre
    exact hpre

end GroupLaw

end SliceSatFin29

open SliceSatFin29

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
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (U : G.Opens) (hUfin : IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ U))
    (hHeckePieceStable : ∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
      (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U = U) :
    (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ (j ⁻¹ᵁ U) =
        (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ (j ⁻¹ᵁ U) ∧
      IsFinite ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ (j ⁻¹ᵁ U)) :=
  ⟨preimage_fst_snd_eq_preimage_snd L i j hEt U hHeckePieceStable,
    morphismRestrict_pullback_snd @IsFinite _ j U hUfin⟩
end S_GoodReductionJacobian_RelativeGroupLaw_preimage_eq_preimage_and_isFinite_pullback_snd_action_slice_of_stable
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.preimage_eq_preimage_and_isFinite_pullback_snd_action_slice_of_stable
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (U : G.Opens) (hUfin : IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ U))
    (hHeckePieceStable : ∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
      (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U = U) :
    (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ (j ⁻¹ᵁ U) =
        (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ (j ⁻¹ᵁ U) ∧
      IsFinite ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ (j ⁻¹ᵁ U)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_preimage_eq_preimage_and_isFinite_pullback_snd_action_slice_of_stable.solution
end
section
namespace FermatProofs.S_Algebra_QuasiFinite_exists_not_mem_finite_awayMap_of_mem_minimalPrimes

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace QuasiFiniteGenericFiniteness

p2m_open "Polynomial AlgebraicGeometry.Polynomial TensorProduct"

theorem isIntegral_of_isLocalRing_of_forall_isNilpotent
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    [Algebra.QuasiFinite R S]
    (h : ∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x) : Algebra.IsIntegral R S := by
  classical
  set I : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S) with hI

  let e : (IsLocalRing.maximalIdeal R).Fiber S ≃ₐ[R] S ⧸ I :=
    (Algebra.TensorProduct.congr (.symm <| .ofBijective _
      (Ideal.bijective_algebraMap_quotient_residueField (IsLocalRing.maximalIdeal R))) .refl).trans <|
    (Algebra.TensorProduct.comm _ _ _).trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (IsLocalRing.maximalIdeal R)).symm.restrictScalars R)
  haveI : Module.Finite R (S ⧸ I) :=
    haveI : Module.Finite R ((IsLocalRing.maximalIdeal R).Fiber S) :=
      .trans (IsLocalRing.maximalIdeal R).ResidueField _
    .of_surjective e.toLinearMap e.surjective
  have hInil : I ≤ nilradical S := by
    rw [hI, Ideal.map_le_iff_le_comap]
    intro x hx
    exact mem_nilradical.mpr ((h x hx).map (algebraMap R S))
  refine ⟨fun x => ?_⟩
  obtain ⟨F, hFm, hF⟩ : IsIntegral R (Ideal.Quotient.mkₐ R I x) := Algebra.IsIntegral.isIntegral _
  have hx : aeval x F ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, ← aeval_algHom_apply,
      aeval_def]
    exact hF
  obtain ⟨n, hn⟩ := mem_nilradical.mp (hInil hx)
  exact ⟨F ^ n, hFm.pow n, by rw [← aeval_def, map_pow, hn]⟩

theorem exists_not_mem_isIntegral_smul
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.QuasiFinite R A]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (a : A) :
    ∃ t : R, t ∉ p ∧ IsIntegral R (t • a) := by
  classical
  haveI hpI : p.IsPrime := hp.1.1
  let Rp := Localization.AtPrime p
  let S := Rp ⊗[R] A

  have hnil : ∀ x ∈ IsLocalRing.maximalIdeal Rp, IsNilpotent x := by
    intro x hx
    have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Rp) p ⊥ hp
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Rp, ← hrad, Ideal.map_bot,
      Ideal.mem_radical_iff] at hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa using hn⟩
  haveI : Algebra.IsIntegral Rp S := isIntegral_of_isLocalRing_of_forall_isNilpotent hnil
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl
    (Rₘ := Rp) ((1 : Rp) ⊗ₜ[R] a : S) (Algebra.IsIntegral.isIntegral _)
  obtain ⟨G, hGm, hG⟩ := hm
  have h1 : (m • ((1 : Rp) ⊗ₜ[R] a) : S) = Algebra.TensorProduct.includeRight ((m : R) • a) := by
    rw [Algebra.TensorProduct.includeRight_apply, Submonoid.smul_def, TensorProduct.tmul_smul]
  have h2 : (TensorProduct.mk R Rp A 1) (aeval ((m : R) • a) G) = 0 := by
    rw [TensorProduct.mk_apply, ← Algebra.TensorProduct.includeRight_apply, ← aeval_algHom_apply,
      ← h1, aeval_def]
    exact hG
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl (TensorProduct.mk R Rp A 1)).mp h2
  refine ⟨s * m, fun h => (hpI.mem_or_mem h).elim s.2 m.2, ?_⟩
  have h3 : aeval ((m : R) • a) (C (s : R) * G) = 0 := by
    rw [map_mul, aeval_C, ← Algebra.smul_def, ← Submonoid.smul_def]
    exact hs
  have := isIntegral_leadingCoeff_smul (C (s : R) * G) ((m : R) • a) h3
  rwa [leadingCoeff_mul_monic hGm, leadingCoeff_C, smul_smul] at this

theorem finite_awayMap_of_forall_isIntegral_smul
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (gens : Finset A) (hgens : Algebra.adjoin R (gens : Set A) = ⊤)
    (t : A → R) (ht : ∀ a ∈ gens, IsIntegral R (t a • a)) :
    (Localization.awayMap (algebraMap R A) (∏ a ∈ gens, t a)).Finite := by
  classical
  set r : R := ∏ a ∈ gens, t a with hr
  let Rr := Localization.Away r
  let Ar := Localization.Away (algebraMap R A r)
  let φ : Rr →+* Ar := Localization.awayMap (algebraMap R A) r
  letI : Algebra Rr Ar := φ.toAlgebra
  haveI : IsScalarTower R Rr Ar := IsScalarTower.of_algebraMap_eq fun x => by
    rw [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply R A Ar]
    exact (IsLocalization.map_eq _ x).symm
  haveI : Algebra.FiniteType R A := ⟨⟨gens, hgens⟩⟩
  have hft : φ.FiniteType :=
    RingHom.localization_away_map_finiteType R A Rr Ar (algebraMap R A) r
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let ψ : A →ₐ[R] Ar := IsScalarTower.toAlgHom R A Ar
  have exists_vl_eq_add_of_le_jacobson : IsUnit (algebraMap R Rr r) := IsLocalization.Away.algebraMap_isUnit r

  have hgen : ∀ a ∈ gens, IsIntegral Rr (ψ a) := by
    intro a ha
    have hu : IsUnit (algebraMap R Rr (t a)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem t ha)) exists_vl_eq_add_of_le_jacobson
    obtain ⟨u, hu'⟩ := hu
    have h1 : IsIntegral Rr (algebraMap Rr Ar (algebraMap R Rr (t a)) * ψ a) := by
      have := (ht a ha).map ψ
      rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R Rr Ar] at this
      exact this.tower_top
    have h2 : ψ a = algebraMap Rr Ar ↑u⁻¹ * (algebraMap Rr Ar (algebraMap R Rr (t a)) * ψ a) := by
      rw [← mul_assoc, ← map_mul, ← hu', Units.inv_mul, map_one, one_mul]
    rw [h2]
    exact isIntegral_algebraMap.mul h1

  have hA : ∀ a : A, IsIntegral Rr (ψ a) := by
    have hle : Algebra.adjoin R (ψ '' (gens : Set A)) ≤
        (integralClosure Rr Ar).restrictScalars R := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (Subalgebra.mem_restrictScalars R).mpr (hgen a ha)
    intro a
    have ha : ψ a ∈ Algebra.adjoin R (ψ '' (gens : Set A)) := by
      rw [← AlgHom.map_adjoin, hgens]
      exact Subalgebra.mem_map.mpr ⟨a, Algebra.mem_top, rfl⟩
    exact (Subalgebra.mem_restrictScalars R).mp (hle ha)

  have hint : φ.IsIntegral := by
    intro x
    change IsIntegral Rr x
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (algebraMap R A r)) x
    change _root_.IsIntegral Rr (IsLocalization.mk' Ar a s)
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
    have hu : IsUnit (algebraMap R Rr (r ^ n)) := by rw [map_pow]; exact exists_vl_eq_add_of_le_jacobson.pow n
    obtain ⟨u, hu'⟩ := hu
    have hx : IsLocalization.mk' Ar a s * algebraMap Rr Ar ↑u = ψ a := by
      rw [hu', ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R A Ar, map_pow, hn]
      exact IsLocalization.mk'_spec Ar a s
    have key : IsIntegral Rr (IsLocalization.mk' Ar a s * algebraMap Rr Ar ↑u) := by
      rw [hx]; exact hA a
    have : IsLocalization.mk' Ar a s =
        algebraMap Rr Ar ↑u⁻¹ * (IsLocalization.mk' Ar a s * algebraMap Rr Ar ↑u) := by
      rw [mul_comm (IsLocalization.mk' Ar a s), ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
        one_mul]
    rw [this]
    exact isIntegral_algebraMap.mul key
  exact hint.to_finite hft

end QuasiFiniteGenericFiniteness

theorem solution
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A] [Algebra.QuasiFinite R A]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ (Localization.awayMap (algebraMap R A) r).Finite := by
  classical
  haveI hpI : p.IsPrime := hp.1.1
  obtain ⟨gens, hgens⟩ := ‹Algebra.FiniteType R A›
  choose t ht hti using fun a : A => QuasiFiniteGenericFiniteness.exists_not_mem_isIntegral_smul p hp a
  refine ⟨∏ a ∈ gens, t a, ?_, QuasiFiniteGenericFiniteness.finite_awayMap_of_forall_isIntegral_smul gens hgens t
    fun a _ => hti a⟩
  rw [hpI.prod_mem_iff]
  simpa using fun a (_ : a ∈ gens) => ht a
end S_Algebra_QuasiFinite_exists_not_mem_finite_awayMap_of_mem_minimalPrimes
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem Algebra.QuasiFinite.exists_not_mem_finite_awayMap_of_mem_minimalPrimes
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A] [Algebra.QuasiFinite R A]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ (Localization.awayMap (algebraMap R A) r).Finite := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_QuasiFinite_exists_not_mem_finite_awayMap_of_mem_minimalPrimes.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_LocallyQuasiFinite_exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_LocallyQuasiFinite_exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsZariskiLocalAtTarget.restrict Surjective morphismRestrict_comp IsClosedImmersion.of_isPreimmersion IsProper Scheme.Hom.isoOpensRange_inv_comp morphismRestrict_ι Scheme.Opens.range_ι Scheme.Hom LocallyQuasiFinite morphismRestrictRestrict IsFinite Scheme.Hom.image_preimage_eq_opensRange_inf QuasiCompact IsAffine IsZariskiLocalAtTarget LocallyOfFiniteType Spec Spec.map Scheme Spec.map_surjective QuasiCompact.compactSpace_of_compactSpace IsOpenImmersion SpecMapRestrictBasicOpenIso IsClosedImmersion IsSeparated HasRingHomProperty.Spec_iff IsProper.of_comp IsFinite.SpecMap_iff Scheme.Opens morphismRestrictEq nonempty_isColimit_binaryCofanMk_of_isCompl HasRingHomProperty Scheme.Opens.opensRange_ι Scheme.Hom.comp_apply"
p2m_open "AlgebraicGeometry"

theorem isFinite_ι_of_isClosed {X : Scheme.{u}} (W : X.Opens) (hW : IsClosed (W : Set X)) : IsFinite W.ι := by
  haveI : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion W.ι (by rw [Scheme.Opens.range_ι]; exact hW)
  infer_instance

namespace IsFinite p2m_export "AlgebraicGeometry.IsFinite" "of_comp SpecMap_iff" end IsFinite
p2m_open_scoped "AlgebraicGeometry.IsFinite" in

theorem IsFinite.of_forall_isClosed_of_iSup_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ} (U : Fin n → X.Opens)
    (hU : ⨆ i, U i = ⊤) (hcl : ∀ i, IsClosed ((U i : Set X))) (hfin : ∀ i, IsFinite ((U i).ι ≫ f)) :
    IsFinite f := by
  induction n generalizing X with
  | zero =>
    haveI : IsEmpty X := ⟨fun x => by
      have hx : x ∈ (⊤ : X.Opens) := trivial
      rw [← hU, TopologicalSpace.Opens.mem_iSup] at hx
      obtain ⟨i, -⟩ := hx
      exact Fin.elim0 i⟩
    infer_instance
  | succ n ih =>

    let V : X.Opens := U 0
    let W : X.Opens := ⟨(V : Set X)ᶜ, (hcl 0).isOpen_compl⟩
    have hWcl : IsClosed (W : Set X) := by
      show IsClosed (V : Set X)ᶜ
      exact (U 0).2.isClosed_compl
    have hVW : IsCompl V.ι.opensRange W.ι.opensRange := by
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
      refine IsCompl.of_eq ?_ ?_
      · apply TopologicalSpace.Opens.ext
        rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot]
        exact Set.inter_compl_self _
      · apply TopologicalSpace.Opens.ext
        rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
        exact Set.union_compl_self _
    obtain ⟨hc⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl V.ι W.ι hVW

    haveI hV : IsFinite (V.ι ≫ f) := hfin 0
    haveI hW : IsFinite (W.ι ≫ f) := by
      haveI : IsFinite W.ι := isFinite_ι_of_isClosed W hWcl
      refine ih (W.ι ≫ f) (fun i => W.ι ⁻¹ᵁ U i.succ) ?_ ?_ ?_
      ·
        refine top_le_iff.mp fun w _ => ?_
        have hw : W.ι.base w ∈ (⊤ : X.Opens) := trivial
        rw [← hU, TopologicalSpace.Opens.mem_iSup] at hw
        obtain ⟨i, hi⟩ := hw
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exfalso
          have : W.ι.base w ∈ (W : Set X) := by rw [← Scheme.Opens.range_ι W]; exact ⟨w, rfl⟩
          exact this hi
        · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hi⟩
      · intro i
        exact (hcl i.succ).preimage W.ι.continuous
      · intro i
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
        haveI := hfin i.succ
        infer_instance

    let e := hc.coconePointUniqueUpToIso (coprodIsCoprod (V : Scheme.{u}) (W : Scheme.{u}))
    have hVι : V.ι ≫ e.hom = coprod.inl := by
      have h__af := (hc.comp_coconePointUniqueUpToIso_hom (coprodIsCoprod (V : Scheme.{u}) (W : Scheme.{u})) ⟨WalkingPair.left⟩)
      simp at h__af
      exact h__af
    have hWι : W.ι ≫ e.hom = coprod.inr := by
      have h__af := (hc.comp_coconePointUniqueUpToIso_hom (coprodIsCoprod (V : Scheme.{u}) (W : Scheme.{u})) ⟨WalkingPair.right⟩)
      simp at h__af
      exact h__af
    have hdesc : e.inv ≫ f = coprod.desc (V.ι ≫ f) (W.ι ≫ f) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← hVι]; erw [Category.assoc, e.hom_inv_id_assoc]
      · rw [coprod.inr_desc, ← hWι]; erw [Category.assoc, e.hom_inv_id_assoc]
    have h1 : IsFinite (coprod.desc (V.ι ≫ f) (W.ι ≫ f)) := inferInstance
    have h2 : IsFinite (e.hom : X ⟶ (V : Scheme.{u}) ⨿ (W : Scheme.{u})) := inferInstance
    have h3 : IsFinite ((e.hom : X ⟶ (V : Scheme.{u}) ⨿ (W : Scheme.{u})) ≫ coprod.desc (V.ι ≫ f) (W.ι ≫ f)) :=
      MorphismProperty.comp_mem @IsFinite _ _ h2 h1
    rw [← hdesc, e.hom_inv_id_assoc] at h3
    exact h3

end AlgebraicGeometry

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_LocallyQuasiFinite_exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsZariskiLocalAtTarget.restrict Surjective morphismRestrict_comp IsClosedImmersion.of_isPreimmersion IsProper Scheme.Hom.isoOpensRange_inv_comp morphismRestrict_ι Scheme.Opens.range_ι Scheme.Hom LocallyQuasiFinite morphismRestrictRestrict IsFinite Scheme.Hom.image_preimage_eq_opensRange_inf QuasiCompact IsAffine IsZariskiLocalAtTarget LocallyOfFiniteType Spec Spec.map Scheme Spec.map_surjective QuasiCompact.compactSpace_of_compactSpace IsOpenImmersion SpecMapRestrictBasicOpenIso IsClosedImmersion IsSeparated HasRingHomProperty.Spec_iff IsProper.of_comp IsFinite.SpecMap_iff Scheme.Opens morphismRestrictEq nonempty_isColimit_binaryCofanMk_of_isCompl HasRingHomProperty Scheme.Opens.opensRange_ι Scheme.Hom.comp_apply"
namespace GenericFinitenessLocal
p2m_open "AlgebraicGeometry"

theorem exists_isFinite_restrict_chart {R : Type u} [CommRing R] {A : CommRingCat.{u}}
    (φ : CommRingCat.of R ⟶ A) (hft : φ.hom.FiniteType) (hqf : φ.hom.QuasiFinite)
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ ∀ s : R, IsFinite (Spec.map φ ∣_ PrimeSpectrum.basicOpen (r * s)) := by
  let D : R → (Spec (CommRingCat.of R)).Opens := fun t => PrimeSpectrum.basicOpen t
  algebraize [φ.hom]
  obtain ⟨r, hr, hfin⟩ := Algebra.QuasiFinite.exists_not_mem_finite_awayMap_of_mem_minimalPrimes (A := A) p hp
  refine ⟨r, hr, fun s => ?_⟩

  have h1 : IsFinite (Spec.map φ ∣_ PrimeSpectrum.basicOpen r) := by
    refine (MorphismProperty.arrow_mk_iso_iff @IsFinite (SpecMapRestrictBasicOpenIso φ r)).mpr ?_
    exact (IsFinite.SpecMap_iff _).mpr hfin

  have hle : PrimeSpectrum.basicOpen (r * s) ≤ PrimeSpectrum.basicOpen r := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
  have h2 := IsZariskiLocalAtTarget.restrict h1 ((D r).ι ⁻¹ᵁ D (r * s))
  have h3 := (MorphismProperty.arrow_mk_iso_iff @IsFinite
    (morphismRestrictRestrict (Spec.map φ) (D r) ((D r).ι ⁻¹ᵁ D (r * s)))).mp h2
  have heq : (D r).ι ''ᵁ ((D r).ι ⁻¹ᵁ D (r * s)) = D (r * s) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hle
  exact (MorphismProperty.arrow_mk_iso_iff @IsFinite (morphismRestrictEq (Spec.map φ) heq)).mp h3

theorem main {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [IsSeparated f] [QuasiCompact f]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ IsFinite (f ∣_ PrimeSpectrum.basicOpen r) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  have hA : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun i => by
    show IsAffine (X.affineCover.X _); infer_instance

  let c : ∀ i : 𝒰.I₀, Spec (Γ(𝒰.X i, ⊤)) ⟶ X := fun i => (𝒰.X i).isoSpec.inv ≫ 𝒰.f i
  have hc : ∀ i, IsOpenImmersion (c i) := fun i => inferInstance
  have comp_eq_chart : ∀ i : 𝒰.I₀, ∃ r : R, r ∉ p ∧ ∀ s : R, IsFinite ((c i ≫ f) ∣_ PrimeSpectrum.basicOpen (r * s)) := by
    intro i
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (c i ≫ f)
    have hft : φ.hom.FiniteType := by
      have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
      exact HasRingHomProperty.Spec_iff.mp this
    have hqf : φ.hom.QuasiFinite := by
      have : LocallyQuasiFinite (Spec.map φ) := by rw [hφ]; infer_instance
      exact HasRingHomProperty.Spec_iff.mp this
    obtain ⟨r, hr, h⟩ := exists_isFinite_restrict_chart φ hft hqf p hp
    exact ⟨r, hr, fun s => by have := h s; rwa [hφ] at this⟩
  choose rr hrr hfinr using comp_eq_chart
  have hprime : p.IsPrime := hp.1.1
  refine ⟨∏ i, rr i, (hprime.prod_mem_iff.not.mpr (by simpa using hrr)), ?_⟩
  set r := ∏ i, rr i with hr
  set V : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen r

  let h : ∀ i : 𝒰.I₀, ((c i) ⁻¹ᵁ (f ⁻¹ᵁ V)).toScheme ⟶ (f ⁻¹ᵁ V).toScheme := fun i => (c i) ∣_ (f ⁻¹ᵁ V)
  have hfin : ∀ i, IsFinite (h i ≫ f ∣_ V) := by
    intro i
    rw [← morphismRestrict_comp]
    have : r = rr i * ∏ j ∈ Finset.univ.erase i, rr j := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [show V = PrimeSpectrum.basicOpen (rr i * ∏ j ∈ Finset.univ.erase i, rr j) by rw [← this]]
    exact hfinr i _

  have hclosed : ∀ i, IsClosed (Set.range (h i)) := by
    intro i
    have : IsProper (h i) := IsProper.of_comp (h i) (f ∣_ V)
    exact (h i).isClosedMap.isClosed_range

  let U : 𝒰.I₀ → (f ⁻¹ᵁ V).toScheme.Opens := fun i => (h i).opensRange
  have hcov : ⨆ i, U i = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    set j := 𝒰.idx ((f ⁻¹ᵁ V).ι x) with hj
    obtain ⟨y, hy⟩ : ∃ y, 𝒰.f j y = (f ⁻¹ᵁ V).ι x := 𝒰.covers ((f ⁻¹ᵁ V).ι x)
    have hy' : c j ((𝒰.X j).isoSpec.hom y) = (f ⁻¹ᵁ V).ι x := by
      calc c j ((𝒰.X j).isoSpec.hom y) = ((𝒰.X j).isoSpec.hom ≫ c j) y := (Scheme.Hom.comp_apply _ _ _).symm
        _ = (𝒰.f j) y := by simp only [c, Iso.hom_inv_id_assoc]
        _ = (f ⁻¹ᵁ V).ι x := hy
    have hyV : (𝒰.X j).isoSpec.hom y ∈ (c j) ⁻¹ᵁ (f ⁻¹ᵁ V) := by
      show c j _ ∈ f ⁻¹ᵁ V
      rw [hy']; exact x.2
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨j, ⟨⟨_, hyV⟩, ?_⟩⟩
    apply (f ⁻¹ᵁ V).ι.injective
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    simpa using hy'
  have hUfin : ∀ i, IsFinite ((U i).ι ≫ f ∣_ V) := by
    intro i
    rw [← Scheme.Hom.isoOpensRange_inv_comp (h i), Category.assoc]
    infer_instance

  let e := (Fintype.equivFin 𝒰.I₀).symm
  refine IsFinite.of_forall_isClosed_of_iSup_eq_top (f ∣_ V) (U ∘ e) ?_ (fun k => hclosed (e k))
    (fun k => hUfin (e k))
  rw [← hcov]
  exact (Function.Surjective.iSup_comp e.surjective U)

end AlgebraicGeometry.GenericFinitenessLocal

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [IsSeparated f] [QuasiCompact f]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ IsFinite (f ∣_ PrimeSpectrum.basicOpen r) :=
  AlgebraicGeometry.GenericFinitenessLocal.main f p hp
end S_AlgebraicGeometry_LocallyQuasiFinite_exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.LocallyQuasiFinite.exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [IsSeparated f] [QuasiCompact f]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ IsFinite (f ∣_ PrimeSpectrum.basicOpen r) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_LocallyQuasiFinite_exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_LocallyQuasiFinite_exists_isFinite_morphismRestrict_of_irreducibleSpace

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [IsSeparated f] [QuasiCompact f] [IrreducibleSpace Y] :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ IsFinite (f ∣_ U) := by
  classical

  let η : Y := genericPoint Y
  obtain ⟨V₀, hV₀, hηV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top η)
  let V : Y.Opens := V₀
  have hV : IsAffineOpen V := hV₀
  have hηV : η ∈ V := hηV
  let e := hV.isoSpec
  let g : (f ⁻¹ᵁ V).toScheme ⟶ Spec (CommRingCat.of Γ(Y, V)) := (f ∣_ V) ≫ e.hom

  let p : PrimeSpectrum Γ(Y, V) := e.hom.base ⟨η, hηV⟩
  have hpmin : p.asIdeal ∈ minimalPrimes Γ(Y, V) := by
    rw [minimalPrimes_eq_minimals]
    refine ⟨p.isPrime, fun q hq hqp => ?_⟩

    let y : V := e.inv.base ⟨q, hq⟩
    have h1 : (⟨η, hηV⟩ : V) ⤳ y := by
      rw [← Topology.IsInducing.subtypeVal.specializes_iff]
      exact genericPoint_specializes _
    have h2 : p ⤳ e.hom.base y := h1.map e.hom.continuous
    have h3 : e.hom.base y = ⟨q, hq⟩ := by
      show (e.inv ≫ e.hom).base ⟨q, hq⟩ = _
      rw [e.inv_hom_id]; rfl
    rw [h3, ← PrimeSpectrum.le_iff_specializes] at h2
    exact h2
  haveI : IsSeparated g := inferInstance
  obtain ⟨r, hrp, hfin⟩ :=
    AlgebraicGeometry.LocallyQuasiFinite.exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes
      g p.asIdeal hpmin

  let W : V.toScheme.Opens := e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen r
  refine ⟨V.ι ''ᵁ W, ⟨η, ?_⟩, ?_⟩
  · refine ⟨⟨η, hηV⟩, ?_, rfl⟩
    show p ∈ PrimeSpectrum.basicOpen r
    exact hrp
  ·
    have h1 : IsFinite ((f ∣_ V) ∣_ W) := by
      have hc : g ∣_ PrimeSpectrum.basicOpen r = ((f ∣_ V) ∣_ W) ≫ (e.hom ∣_ PrimeSpectrum.basicOpen r) :=
        morphismRestrict_comp _ _ _
      rw [hc] at hfin
      exact (MorphismProperty.cancel_right_of_respectsIso @IsFinite ((f ∣_ V) ∣_ W)
        (e.hom ∣_ PrimeSpectrum.basicOpen r)).mp hfin
    exact ((MorphismProperty.arrow_mk_iso_iff @IsFinite (morphismRestrictRestrict f V W)).mp h1)
end S_AlgebraicGeometry_LocallyQuasiFinite_exists_isFinite_morphismRestrict_of_irreducibleSpace
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.LocallyQuasiFinite.exists_isFinite_morphismRestrict_of_irreducibleSpace
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [IsSeparated f] [QuasiCompact f] [IrreducibleSpace Y] :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ IsFinite (f ∣_ U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_LocallyQuasiFinite_exists_isFinite_morphismRestrict_of_irreducibleSpace.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_base_mem_of_forall_isFinite_morphismRestrict_le_of_stable

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace SliceNonempty29

theorem ringHom_quasiFinite_of_etale {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    (h : φ.Etale) : φ.QuasiFinite := by
  letI := φ.toAlgebra
  have : Algebra.Etale R S := h
  exact (inferInstance : Algebra.QuasiFinite R S)

theorem comp_base_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).base x = g.base (f.base x) := rfl

theorem locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (a : X ⟶ Y) [Etale a] :
    LocallyQuasiFinite a := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  exact ringHom_quasiFinite_of_etale (HasRingHomProperty.appLE @Etale a inferInstance U V e)

theorem exists_isOpen_irreducible_subset {α : Type u} [TopologicalSpace α] [TopologicalSpace.NoetherianSpace α]
    {O : Set α} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ W : Set α, IsOpen W ∧ W.Nonempty ∧ IsIrreducible W ∧ W ⊆ O := by
  haveI : Nonempty O := hne.to_subtype
  obtain ⟨o, ho, hone, hoZ⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      (irreducibleComponent (Classical.arbitrary O)) (irreducibleComponent_mem_irreducibleComponents _)
  refine ⟨Subtype.val '' o, hO.isOpenMap_subtype_val o ho, hone.image _, ?_, ?_⟩
  · refine IsIrreducible.image ?_ Subtype.val continuous_subtype_val.continuousOn
    exact ⟨hone, (isIrreducible_irreducibleComponent.2).open_subset ho hoZ⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2

section GroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem mul_val_congr {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of k)} (e : t = t')
    (x y : SchemeHomOver t f) (x' y' : SchemeHomOver t' f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t' x' y').1 := by
  subst e
  obtain ⟨x, _⟩ := x; obtain ⟨x', _⟩ := x'; obtain ⟨y, _⟩ := y; obtain ⟨y', _⟩ := y'
  simp only at hx hy
  subst hx; subst hy
  rfl

theorem comp_translation {N : Scheme.{u}} (i : N ⟶ G) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ G) (hx : x ≫ f = t) :
    x ≫ (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 =
      (L.mul t ⟨t ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨x, hx⟩).1 := by
  have h := congrArg Subtype.val
    (L.mul_natural f t x hx ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩
      ⟨𝟙 G, Category.id_comp _⟩)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
  rw [h]
  apply mul_val_congr L rfl
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, hx]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.comp_id]

theorem comp_action {N S : Scheme.{u}} (i : N ⟶ G) (j : S ⟶ G) {T : Scheme.{u}}
    (ζ : T ⟶ CategoryTheory.Limits.pullback (i ≫ f) (j ≫ f)) :
    ζ ≫ (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) =
      (L.mul (ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f)
        ⟨ζ ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f) ≫ i, by
          simp only [Category.assoc]; rw [CategoryTheory.Limits.pullback.condition]⟩
        ⟨ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j, by simp only [Category.assoc]⟩).1 := by
  have hfst : CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
      CategoryTheory.Limits.pullback.fst (i ≫ f) f = CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f) ≫ 𝟙 N :=
    CategoryTheory.Limits.pullback.lift_fst _ _ _
  have hsnd : CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫
      CategoryTheory.Limits.pullback.snd (i ≫ f) f = CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j :=
    CategoryTheory.Limits.pullback.lift_snd _ _ _
  rw [← Category.assoc, L.action_def]
  have h := congrArg Subtype.val
    (L.mul_natural (RelativeGroupLaw.actionSource f i) _
      (ζ ≫ CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)) rfl
      (L.actionFstPoint i) (L.actionSndPoint i))
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
  rw [h]
  apply mul_val_congr L
  · simp only [RelativeGroupLaw.actionSource, Category.assoc, reassoc_of% hsnd]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.actionFstPoint_coe, Category.assoc,
      reassoc_of% hfst]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, RelativeGroupLaw.actionSndPoint_coe, Category.assoc,
      hsnd]

end GroupLaw

end SliceNonempty29

open SliceNonempty29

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
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (U : G.Opens) (hU : ∀ W : G.Opens, IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ W) → W ≤ U)
    (hHeckePieceStable : ∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
      (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U = U) :
    ∃ s : S, j.base s ∈ U := by
  haveI := hEt
  haveI : Smooth f := SmoothOfRelativeDimension.smooth g f

  have haf : (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ≫ f =
      CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f := by
    rw [Category.assoc, L.action_over, RelativeGroupLaw.actionSource, ← Category.assoc,
      CategoryTheory.Limits.pullback.lift_snd, Category.assoc]
  haveI : LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f) := inferInstance
  haveI hsep : IsSeparated (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) := by
    have : IsSeparated ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ≫ f) := by rw [haf]; infer_instance
    exact IsSeparated.of_comp _ f
  haveI hqc : QuasiCompact (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) := by
    have : QuasiCompact ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ≫ f) := by rw [haf]; infer_instance
    exact QuasiCompact.of_comp _ f
  haveI hlqf : LocallyQuasiFinite (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) := locallyQuasiFinite_of_etale _

  have key : ∀ z : ↥(CategoryTheory.Limits.pullback (i ≫ f) (j ≫ f)), IsClosed {z} →
      ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)).base z ∈ U → ∃ s : S, j.base s ∈ U := by
    intro z hz hzU
    set ζ := pointOfClosedPoint (CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f) z hz with hζ
    have hζq : ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f = 𝟙 _ :=
      pointOfClosedPoint_comp _ z hz
    have hn : (ζ ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f)) ≫ i ≫ f = 𝟙 _ := by
      rw [Category.assoc, CategoryTheory.Limits.pullback.condition]; exact hζq
    have hx : (ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j) ≫ f = 𝟙 _ := by
      simpa only [Category.assoc] using hζq
    have h1 := comp_action L i j ζ
    have h2 := comp_translation L i (ζ ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f)) hn (𝟙 _)
      (ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j) hx
    have h12 : ζ ≫ (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) =
        (ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j) ≫
          (L.mul f ⟨f ≫ (ζ ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f)) ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 := by
      rw [h1, h2]
      apply mul_val_congr L hζq
      · simp only [Category.id_comp, Category.assoc]
      · rfl
    have hζpt : ζ.base (IsLocalRing.closedPoint k) = z := pointOfClosedPoint_apply _ z hz _
    have hmem : ((L.mul f ⟨f ≫ (ζ ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f)) ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1).base
        ((ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j).base (IsLocalRing.closedPoint k)) ∈ U := by
      rw [← comp_base_apply, ← h12, comp_base_apply, hζpt]
      exact hzU
    have hstab := hHeckePieceStable (ζ ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f)) hn
    have hpre : (ζ ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j).base (IsLocalRing.closedPoint k) ∈
        (L.mul f ⟨f ≫ (ζ ≫ CategoryTheory.Limits.pullback.fst (i ≫ f) (j ≫ f)) ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U := hmem
    rw [hstab] at hpre
    refine ⟨(CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)).base (ζ.base (IsLocalRing.closedPoint k)), ?_⟩
    simpa only [comp_base_apply] using hpre

  have hopen : IsOpenMap ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)).base := Scheme.Hom.isOpenMap _
  obtain ⟨e⟩ : Nonempty (Spec (CommRingCat.of k) ⟶ N) := ⟨(LN.one (𝟙 _)).1⟩
  haveI hNS : Nonempty ↥(CategoryTheory.Limits.pullback (i ≫ f) (j ≫ f)) := by
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := i ≫ f) (g := j ≫ f)
      (e.base (IsLocalRing.closedPoint k)) (Classical.arbitrary S) (Subsingleton.elim _ _)
    exact ⟨z⟩
  haveI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian G := {}
  haveI : TopologicalSpace.NoetherianSpace G := inferInstance
  obtain ⟨W, hWo, hWne, hWirr, hWIm⟩ := exists_isOpen_irreducible_subset (α := G)
    hopen.isOpen_range (Set.range_nonempty _)

  let Y₁ : G.Opens := ⟨W, hWo⟩
  haveI : IrreducibleSpace Y₁.toScheme := isIrreducible_iff_irreducibleSpace.mp hWirr
  obtain ⟨U₁, hU₁ne, hU₁fin⟩ :=
    AlgebraicGeometry.LocallyQuasiFinite.exists_isFinite_morphismRestrict_of_irreducibleSpace
      ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ Y₁)
  have hW₁fin : IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ (Y₁.ι ''ᵁ U₁)) :=
    (MorphismProperty.arrow_mk_iso_iff @IsFinite (morphismRestrictRestrict _ Y₁ U₁)).1 hU₁fin
  have hW₁U : Y₁.ι ''ᵁ U₁ ≤ U := hU _ hW₁fin

  obtain ⟨u₁, hu₁⟩ := hU₁ne
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)).base z₀ = Y₁.ι.base u₁ := hWIm u₁.2
  haveI : JacobsonSpace ↥(CategoryTheory.Limits.pullback (i ≫ f) (j ≫ f)) :=
    LocallyOfFiniteType.jacobsonSpace (CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f) ≫ j ≫ f)
  have hz₀mem : z₀ ∈ (((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) ⁻¹ᵁ (Y₁.ι ''ᵁ U₁) : Set _) := by
    show ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)).base z₀ ∈ Y₁.ι ''ᵁ U₁
    rw [hz₀]; exact ⟨u₁, hu₁, rfl⟩
  obtain ⟨z, hzW, hzcl⟩ := nonempty_inter_closedPoints ⟨z₀, hz₀mem⟩
    (((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) ⁻¹ᵁ (Y₁.ι ''ᵁ U₁)).2.isLocallyClosed
  exact key z hzcl (hW₁U hzW)
end S_GoodReductionJacobian_RelativeGroupLaw_exists_base_mem_of_forall_isFinite_morphismRestrict_le_of_stable
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_base_mem_of_forall_isFinite_morphismRestrict_le_of_stable
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (U : G.Opens) (hU : ∀ W : G.Opens, IsFinite ((CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) ∣_ W) → W ≤ U)
    (hHeckePieceStable : ∀ (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _),
      (L.mul f ⟨f ≫ n ≫ i, by rw [Category.assoc, Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1 ⁻¹ᵁ U = U) :
    ∃ s : S, j.base s ∈ U := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_base_mem_of_forall_isFinite_morphismRestrict_le_of_stable.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_pullback_action_slice_mono_and_equivalence_of_preimage_eq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace SliceEquivalenceRelation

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

end Action

section Rel

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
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

variable (hV : q₁ L i j ⁻¹ᵁ V = q₂ L i j ⁻¹ᵁ V)

abbrev r₂ : (q₁ L i j ⁻¹ᵁ V).toScheme ⟶ V.toScheme :=
  ((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)

omit hi in
theorem r₁_ι : (q₁ L i j ∣_ V) ≫ V.ι = (q₁ L i j ⁻¹ᵁ V).ι ≫ q₁ L i j := morphismRestrict_ι _ _

omit hi in
theorem r₂_ι : r₂ L i j V hV ≫ V.ι = (q₁ L i j ⁻¹ᵁ V).ι ≫ q₂ L i j := by
  show (((pullback (amap L i j) j).isoOfEq hV).hom ≫ (q₂ L i j ∣_ V)) ≫ V.ι = _
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]

include LN hi in

theorem rel_of_point {T : Scheme.{u}} (φ : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme) (t : T ⟶ Spec (CommRingCat.of k))
    (ht : (φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j ≫ f = t) :
    ∃ (n : SchemeHomOver t (i ≫ f)),
      n.1 = ((φ ≫ (q₁ L i j ⁻¹ᵁ V).ι) ≫ pullback.fst (amap L i j) j) ≫ pullback.fst (i ≫ f) (j ≫ f) ∧
      (L.mul t (auxiliaryPoint i n) ⟨(φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht⟩).1 =
        (φ ≫ r₂ L i j V hV) ≫ V.ι ≫ j := by
  have hs : (φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι = ((φ ≫ (q₁ L i j ⁻¹ᵁ V).ι) ≫ pullback.fst (amap L i j) j) ≫ pullback.snd (i ≫ f) (j ≫ f) := by
    rw [Category.assoc, r₁_ι]; simp only [Category.assoc]
  have hs' : (φ ≫ r₂ L i j V hV) ≫ V.ι = (φ ≫ (q₁ L i j ⁻¹ᵁ V).ι) ≫ pullback.snd (amap L i j) j := by
    rw [Category.assoc, r₂_ι, Category.assoc]
  have htz : ((φ ≫ (q₁ L i j ⁻¹ᵁ V).ι) ≫ pullback.fst (amap L i j) j) ≫ pullback.fst _ _ ≫ i ≫ f = t := by
    rw [pullback.condition, ← Category.assoc, ← hs, Category.assoc]; exact ht
  refine ⟨⟨((φ ≫ (q₁ L i j ⁻¹ᵁ V).ι) ≫ pullback.fst (amap L i j) j) ≫ pullback.fst (i ≫ f) (j ≫ f), by rw [Category.assoc]; exact htz⟩, rfl, ?_⟩
  have e := comp_actionMap L i j ((φ ≫ (q₁ L i j ⁻¹ᵁ V).ι) ≫ pullback.fst (amap L i j) j) t htz
  rw [Category.assoc, pullback.condition, ← Category.assoc] at e

  rw [← Category.assoc (φ ≫ r₂ L i j V hV) V.ι j, hs']
  refine (mul_coe_congr L rfl _ _ _ _ rfl ?_).trans e.symm
  show (φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j = _
  rw [← Category.assoc, hs, Category.assoc]

include LN hi in

theorem exists_point {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (n : SchemeHomOver t (i ≫ f))
    (s s' : T ⟶ V.toScheme) (hs : (s ≫ V.ι) ≫ j ≫ f = t)
    (hrel : (L.mul t (auxiliaryPoint i n) ⟨(s ≫ V.ι) ≫ j, by rw [Category.assoc]; exact hs⟩).1 = (s' ≫ V.ι) ≫ j) :
    ∃ φ : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme, φ ≫ (q₁ L i j ∣_ V) = s ∧ φ ≫ r₂ L i j V hV = s' := by
  let r : T ⟶ pullback (i ≫ f) (j ≫ f) := pairNS i j n (s ≫ V.ι) hs
  have hr : r ≫ amap L i j = (s' ≫ V.ι) ≫ j := by
    show pairNS i j n (s ≫ V.ι) hs ≫ amap L i j = _
    rw [pairLift_actionMap]; exact hrel
  let ρ : T ⟶ pullback (amap L i j) j := pullback.lift r (s' ≫ V.ι) hr
  have hρ₁ : ρ ≫ q₁ L i j = s ≫ V.ι := by
    show ρ ≫ pullback.fst _ _ ≫ pullback.snd _ _ = _
    rw [← Category.assoc, pullback.lift_fst]; exact pairNS_snd i j _ _ hs
  have hρ₂ : ρ ≫ q₂ L i j = s' ≫ V.ι := pullback.lift_snd _ _ _
  have hρV : Set.range ρ.base ⊆ Set.range (q₁ L i j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    show (ρ ≫ q₁ L i j).base z ∈ (V : Set ↥S)
    rw [hρ₁]
    show V.ι.base (s.base z) ∈ (V : Set ↥S)
    rw [← Scheme.Opens.range_ι V]; exact ⟨_, rfl⟩
  refine ⟨IsOpenImmersion.lift _ ρ hρV, ?_, ?_⟩
  · rw [← cancel_mono V.ι, Category.assoc, r₁_ι, ← Category.assoc, IsOpenImmersion.lift_fac, hρ₁]
  · rw [← cancel_mono V.ι, Category.assoc, r₂_ι, ← Category.assoc, IsOpenImmersion.lift_fac, hρ₂]

omit hi in
theorem eRS : q₁ L i j ≫ j ≫ f = q₂ L i j ≫ j ≫ f := by
  show (pullback.fst (amap L i j) j ≫ pullback.snd (i ≫ f) (j ≫ f)) ≫ j ≫ f = pullback.snd (amap L i j) j ≫ j ≫ f
  rw [Category.assoc, ← actionMap_over_snd, ← Category.assoc, pullback.condition, Category.assoc]

omit hi in

theorem legs_over {T : Scheme.{u}} (φ : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme) :
    (φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j ≫ f = (φ ≫ r₂ L i j V hV) ≫ V.ι ≫ j ≫ f := by
  have l : (φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j ≫ f = φ ≫ (q₁ L i j ⁻¹ᵁ V).ι ≫ q₁ L i j ≫ j ≫ f := by
    rw [Category.assoc, ← Category.assoc (q₁ L i j ∣_ V) V.ι, r₁_ι, Category.assoc]
  have r : (φ ≫ r₂ L i j V hV) ≫ V.ι ≫ j ≫ f = φ ≫ (q₁ L i j ⁻¹ᵁ V).ι ≫ q₂ L i j ≫ j ≫ f := by
    rw [Category.assoc, ← Category.assoc (r₂ L i j V hV) V.ι, r₂_ι, Category.assoc]
  rw [l, r, eRS]

include LN hi in

theorem mono {T : Scheme.{u}} (x y : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme)
    (h₁ : x ≫ (q₁ L i j ∣_ V) = y ≫ (q₁ L i j ∣_ V)) (h₂ : x ≫ r₂ L i j V hV = y ≫ r₂ L i j V hV) : x = y := by
  obtain ⟨t, ht⟩ : ∃ t : T ⟶ Spec (CommRingCat.of k), (x ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j ≫ f = t := ⟨_, rfl⟩
  have ht' : (y ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j ≫ f = t := by rw [← h₁]; exact ht
  obtain ⟨nx, hnx, relx⟩ := rel_of_point L i LN hi j V hV x t ht
  obtain ⟨ny, hny, rely⟩ := rel_of_point L i LN hi j V hV y t ht'
  letI := L.pointGroup t
  have hj : (⟨(x ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht⟩ : SchemeHomOver t f) =
      ⟨(y ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht'⟩ :=
    Subtype.ext (by show (x ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j = (y ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j; rw [h₁])
  have key : auxiliaryPoint i nx = auxiliaryPoint i ny := by
    have e : L.mul t (auxiliaryPoint i nx) ⟨(x ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht⟩ =
        L.mul t (auxiliaryPoint i ny) ⟨(y ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht'⟩ :=
      Subtype.ext (by rw [relx, rely, h₂])
    rw [hj] at e
    exact mul_right_cancel e
  have hn := congrArg Subtype.val (inclusionPoint_injective i _ _ key)
  rw [hnx, hny] at hn
  have h₁' : (x ≫ (q₁ L i j ∣_ V)) ≫ V.ι = (y ≫ (q₁ L i j ∣_ V)) ≫ V.ι := by rw [h₁]
  rw [Category.assoc, r₁_ι, Category.assoc, r₁_ι] at h₁'
  have h₂' : (x ≫ r₂ L i j V hV) ≫ V.ι = (y ≫ r₂ L i j V hV) ≫ V.ι := by rw [h₂]
  rw [Category.assoc, r₂_ι, Category.assoc, r₂_ι] at h₂'

  rw [← cancel_mono (q₁ L i j ⁻¹ᵁ V).ι]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc] using hn
    · simpa only [Category.assoc] using h₁'
  · simpa only [Category.assoc] using h₂'

include LN hi in

theorem equivalence (T : Scheme.{u}) :
    _root_.Equivalence fun x y : T ⟶ V.toScheme =>
      ∃ φ : T ⟶ (q₁ L i j ⁻¹ᵁ V).toScheme, φ ≫ (q₁ L i j ∣_ V) = x ∧ φ ≫ r₂ L i j V hV = y := by
  refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
  ·
    obtain ⟨t, ht⟩ : ∃ t : T ⟶ Spec (CommRingCat.of k), (x ≫ V.ι) ≫ j ≫ f = t := ⟨_, rfl⟩
    refine exists_point L i LN hi j V hV t (LN.one t) x x ht ?_
    rw [inclusionPoint_one L i LN hi, L.one_mul]
  ·
    obtain ⟨φ, rfl, rfl⟩ := hxy
    obtain ⟨t, ht⟩ : ∃ t : T ⟶ Spec (CommRingCat.of k), ((φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι) ≫ j ≫ f = t := ⟨_, rfl⟩
    obtain ⟨n, -, rel⟩ := rel_of_point L i LN hi j V hV φ t (by simpa only [Category.assoc] using ht)
    have ht' : ((φ ≫ r₂ L i j V hV) ≫ V.ι) ≫ j ≫ f = t := by
      rw [Category.assoc, ← legs_over L i j V hV φ]; simpa only [Category.assoc] using ht
    refine exists_point L i LN hi j V hV t (LN.inv t n) _ _ ht' ?_
    letI := L.pointGroup t
    rw [inclusionPoint_inv L i LN hi]
    have e : (⟨(φ ≫ r₂ L i j V hV) ≫ V.ι ≫ j, by rw [Category.assoc] at ht'; rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht'⟩ : SchemeHomOver t f) =
        L.mul t (auxiliaryPoint i n) ⟨(φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht⟩ :=
      Subtype.ext rel.symm
    have e2 : L.mul t (L.inv t (auxiliaryPoint i n)) ⟨((φ ≫ r₂ L i j V hV) ≫ V.ι) ≫ j, by rw [Category.assoc]; exact ht'⟩ =
        ⟨(φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht⟩ := by
      have : (⟨((φ ≫ r₂ L i j V hV) ≫ V.ι) ≫ j, by rw [Category.assoc]; exact ht'⟩ : SchemeHomOver t f) =
          ⟨(φ ≫ r₂ L i j V hV) ≫ V.ι ≫ j, by rw [Category.assoc] at ht'; rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht'⟩ :=
        Subtype.ext (Category.assoc _ _ _)
      rw [this, e]
      show (auxiliaryPoint i n)⁻¹ * (auxiliaryPoint i n * _) = _
      rw [inv_mul_cancel_left]
    rw [congrArg Subtype.val e2]
    exact Category.assoc _ _ _
  ·
    obtain ⟨φ, rfl, rfl⟩ := hxy
    obtain ⟨ψ, hψ, rfl⟩ := hyz
    obtain ⟨t, ht⟩ : ∃ t : T ⟶ Spec (CommRingCat.of k), ((φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι) ≫ j ≫ f = t := ⟨_, rfl⟩
    obtain ⟨n, -, rel⟩ := rel_of_point L i LN hi j V hV φ t (by simpa only [Category.assoc] using ht)
    have htψ : (ψ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j ≫ f = t := by
      rw [hψ, ← legs_over L i j V hV φ]; simpa only [Category.assoc] using ht
    obtain ⟨n', -, rel'⟩ := rel_of_point L i LN hi j V hV ψ t htψ
    refine exists_point L i LN hi j V hV t (LN.mul t n' n) _ _ (by simpa only [Category.assoc] using ht) ?_
    letI := L.pointGroup t
    rw [inclusionPoint_mul L i LN hi, L.mul_assoc]
    have e1 : L.mul t (auxiliaryPoint i n) ⟨(φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht⟩ =
        ⟨(ψ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using htψ⟩ := by
      apply Subtype.ext; rw [rel]; show (φ ≫ r₂ L i j V hV) ≫ V.ι ≫ j = (ψ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j; rw [hψ]
    have e0 : (⟨((φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι) ≫ j, by rw [Category.assoc]; simpa only [Category.assoc] using ht⟩ : SchemeHomOver t f) =
        ⟨(φ ≫ (q₁ L i j ∣_ V)) ≫ V.ι ≫ j, by rw [Category.assoc, Category.assoc]; simpa only [Category.assoc] using ht⟩ :=
      Subtype.ext (Category.assoc _ _ _)
    rw [e0, e1, rel']
    exact Category.assoc _ _ _

end Rel

end SliceEquivalenceRelation
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_pullback_action_slice_mono_and_equivalence_of_preimage_eq.SliceEquivalenceRelation"

open SliceEquivalenceRelation in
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
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (V : S.Opens)
    (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V = (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ V) :
    (∀ {T : Scheme.{u}} (x y : T ⟶ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme),
        x ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) = y ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) → x ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) = y ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) → x = y) ∧
      (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ V.toScheme =>
        ∃ φ : T ⟶ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme, φ ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) = x ∧ φ ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) = y) := by
  refine ⟨fun x y h₁ h₂ => SliceEquivalenceRelation.mono L i LN hi j V hV x y h₁ h₂, fun T => SliceEquivalenceRelation.equivalence L i LN hi j V hV T⟩
end
end S_GoodReductionJacobian_RelativeGroupLaw_pullback_action_slice_mono_and_equivalence_of_preimage_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.pullback_action_slice_mono_and_equivalence_of_preimage_eq
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (V : S.Opens)
    (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V = (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ V) :
    (∀ {T : Scheme.{u}} (x y : T ⟶ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme),
        x ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) = y ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) → x ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) = y ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) → x = y) ∧
      (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ V.toScheme =>
        ∃ φ : T ⟶ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme, φ ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) = x ∧ φ ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) = y) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_pullback_action_slice_mono_and_equivalence_of_preimage_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isAffineOpen_subset_of_finite_of_isAffine

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace PrimeIdealOfBasicOpen

lemma not_mem_primeIdealOf_iff {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hx : x ∈ V)
    (r : Γ(X, V)) : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔ x ∈ X.basicOpen r := by
  rw [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
      ← hV.fromSpec_preimage_basicOpen, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
      IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec]
  rfl

end PrimeIdealOfBasicOpen

open PrimeIdealOfBasicOpen in
theorem solution
    {X : Scheme.{u}} [IsAffine X] (V : X.Opens) (F : Set V.toScheme) (hF : F.Finite) :
    ∃ W : (V.toScheme).Opens, IsAffineOpen W ∧ F ⊆ (W : Set V.toScheme) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨⊥, isAffineOpen_bot _, Set.empty_subset _⟩
  have hT : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  have key : ∀ (x : X) (r : Γ(X, ⊤)),
      r ∉ (hT.primeIdealOf ⟨x, trivial⟩).asIdeal ↔ x ∈ X.basicOpen r :=
    fun x r => not_mem_primeIdealOf_iff hT trivial r

  have hg : ∀ v : V.toScheme, ∃ r : Γ(X, ⊤), X.basicOpen r ≤ V ∧ v.1 ∈ X.basicOpen r :=
    fun v => hT.exists_basicOpen_le ⟨v.1, v.2⟩ trivial
  choose g hgV hgv using hg
  let I : Ideal Γ(X, ⊤) := Ideal.span (Set.range g)

  have hIV : ∀ r ∈ I, X.basicOpen r ≤ V := by
    intro r hr x hx
    by_contra hxV
    have : I ≤ (hT.primeIdealOf ⟨x, trivial⟩).asIdeal := by
      apply Ideal.span_le.mpr
      rintro _ ⟨v, rfl⟩
      by_contra h
      exact hxV (hgV v ((key x (g v)).mp h))
    exact (key x r).mpr hx (this hr)

  have havoid : ¬ ((I : Set Γ(X, ⊤)) ⊆ ⋃ v ∈ (hF.toFinset : Set V.toScheme),
      ((hT.primeIdealOf ⟨v.1, trivial⟩).asIdeal : Set Γ(X, ⊤))) := by
    rw [Ideal.subset_union_prime v₀ v₀ (fun v _ _ _ => (hT.primeIdealOf ⟨v.1, trivial⟩).isPrime)]
    rintro ⟨v, -, hle⟩
    exact (key v.1 (g v)).mpr (hgv v) (hle (Ideal.subset_span ⟨v, rfl⟩))
  rw [Set.not_subset] at havoid
  obtain ⟨r, hrI, hr⟩ := havoid
  refine ⟨V.ι ⁻¹ᵁ X.basicOpen r, ?_, ?_⟩
  · rw [← V.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr (hIV r hrI)]
    exact hT.basicOpen r
  · intro v hv
    show V.ι v ∈ X.basicOpen r
    rw [Scheme.Opens.ι_apply]
    exact (key v.1 r).mp (fun h => hr (Set.mem_biUnion (Finset.mem_coe.mpr (hF.mem_toFinset.mpr hv)) h))
end S_AlgebraicGeometry_exists_isAffineOpen_subset_of_finite_of_isAffine
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_isAffineOpen_subset_of_finite_of_isAffine
    {X : Scheme.{u}} [IsAffine X] (V : X.Opens) (F : Set V.toScheme) (hF : F.Finite) :
    ∃ W : (V.toScheme).Opens, IsAffineOpen W ∧ F ⊆ (W : Set V.toScheme) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isAffineOpen_subset_of_finite_of_isAffine.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_locallyOfFinitePresentation_pullback_action_slice_of_preimage_eq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (V : S.Opens)
    (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V = (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ V)
    (hfin : IsFinite ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) :
    IsFinite ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧ Flat ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧ LocallyOfFinitePresentation ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧
      IsFinite (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧ Flat (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧ LocallyOfFinitePresentation (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) := by
  haveI := hEt

  obtain ⟨σ, hσ₁, hσ₂⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_iso_pullback_action_slice_swap k f L g i LN h hi S j hEt

  revert hV
  generalize hφ : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f
      (𝟙 N) j (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫
      CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) = φ
  intro hV
  have hφ' : φ = σ.hom ≫ CategoryTheory.Limits.pullback.snd _ j := by rw [← hφ, hσ₁]
  subst hφ'

  have hfl : Flat (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f
      (𝟙 N) j (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) :=
    inferInstance
  have hlfp : LocallyOfFinitePresentation (CategoryTheory.Limits.pullback.snd
      (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f
      (𝟙 N) j (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) :=
    inferInstance
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [morphismRestrict_comp, MorphismProperty.cancel_left_of_respectsIso @IsFinite]
    exact hfin
  · rw [morphismRestrict_comp, MorphismProperty.cancel_left_of_respectsIso @Flat]
    infer_instance
  · rw [morphismRestrict_comp, MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation]
    infer_instance
  · rw [MorphismProperty.cancel_left_of_respectsIso @IsFinite]
    exact hfin
  · rw [MorphismProperty.cancel_left_of_respectsIso @Flat]
    infer_instance
  · rw [MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation]
    infer_instance
end S_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_locallyOfFinitePresentation_pullback_action_slice_of_preimage_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isFinite_flat_locallyOfFinitePresentation_pullback_action_slice_of_preimage_eq
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
    (V : S.Opens)
    (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V = (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ V)
    (hfin : IsFinite ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) :
    IsFinite ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧ Flat ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧ LocallyOfFinitePresentation ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧
      IsFinite (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧ Flat (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧ LocallyOfFinitePresentation (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_locallyOfFinitePresentation_pullback_action_slice_of_preimage_eq.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_finiteLocallyFree_sliceRelation_of_etale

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
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) :
    ∃ (V : S.Opens) (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V = (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ V),
      Nonempty (V.toScheme) ∧
      IsFinite ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧ Flat ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧ LocallyOfFinitePresentation ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧
      IsFinite (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧ Flat (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧ LocallyOfFinitePresentation (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧
      (∀ {T : Scheme.{u}} (x y : T ⟶ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme),
        x ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) = y ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) → x ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) = y ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) → x = y) ∧
      (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ V.toScheme =>
        ∃ φ : T ⟶ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme, φ ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) = x ∧ φ ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) = y) ∧
      (∀ x : V.toScheme, ∃ U : (V.toScheme).Opens, IsAffineOpen U ∧
        ∀ r : ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme, ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V).base r = x → (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)).base r ∈ U) := by

  obtain ⟨U, hUfin, hUmax, hHeckePieceStable⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_opens_isFinite_morphismRestrict_action_slice_maximal_stable
      k f L g i LN h hi S j hEt

  obtain ⟨s, hs⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_base_mem_of_forall_isFinite_morphismRestrict_le_of_stable
      k f L g i LN h hi S j hEt U hUmax hHeckePieceStable

  obtain ⟨hV, hfin⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.preimage_eq_preimage_and_isFinite_pullback_snd_action_slice_of_stable
      k f L g i LN h hi S j hEt U hUfin hHeckePieceStable

  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.isFinite_flat_locallyOfFinitePresentation_pullback_action_slice_of_preimage_eq
      k f L g i LN h hi S j hEt (j ⁻¹ᵁ U) hV hfin

  obtain ⟨hmono, hequiv⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.pullback_action_slice_mono_and_equivalence_of_preimage_eq
      k f L g i LN h hi S j hEt (j ⁻¹ᵁ U) hV
  refine ⟨j ⁻¹ᵁ U, hV, ⟨⟨s, hs⟩⟩, h₁, h₂, h₃, h₄, h₅, h₆, hmono, hequiv, ?_⟩

  intro x
  haveI := h₁
  obtain ⟨W, hW, hFW⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_subset_of_finite_of_isAffine (X := S) (j ⁻¹ᵁ U)
      ((fun r => (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ (j ⁻¹ᵁ U))).base r) ''
        (((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ (j ⁻¹ᵁ U)).base ⁻¹' {x}))
      ((((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ (j ⁻¹ᵁ U)).finite_preimage_singleton x).image _)
  exact ⟨W, hW, fun r hr => hFW ⟨r, hr, rfl⟩⟩
end S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_finiteLocallyFree_sliceRelation_of_etale
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_opens_saturated_finiteLocallyFree_sliceRelation_of_etale
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S : Scheme.{u}) (j : S ⟶ G) [IsAffine S] [Nonempty S] [LocallyOfFiniteType (j ≫ f)]
    (hEt : Etale (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i)) :
    ∃ (V : S.Opens) (hV : (CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V = (CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ⁻¹ᵁ V),
      Nonempty (V.toScheme) ∧
      IsFinite ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧ Flat ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧ LocallyOfFinitePresentation ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) ∧
      IsFinite (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧ Flat (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧ LocallyOfFinitePresentation (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) ∧
      (∀ {T : Scheme.{u}} (x y : T ⟶ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme),
        x ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) = y ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) → x ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) = y ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) → x = y) ∧
      (∀ T : Scheme.{u}, _root_.Equivalence fun x y : T ⟶ V.toScheme =>
        ∃ φ : T ⟶ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme, φ ≫ ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V) = x ∧ φ ≫ (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)) = y) ∧
      (∀ x : V.toScheme, ∃ U : (V.toScheme).Opens, IsAffineOpen U ∧
        ∀ r : ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ⁻¹ᵁ V).toScheme, ((CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j ≫ CategoryTheory.Limits.pullback.snd (i ≫ f) (j ≫ f)) ∣_ V).base r = x → (((CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j).isoOfEq hV).hom ≫ ((CategoryTheory.Limits.pullback.snd (CategoryTheory.Limits.pullback.map (i ≫ f) (j ≫ f) (i ≫ f) f (𝟙 N) j (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i) j) ∣_ V)).base r ∈ U) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_saturated_finiteLocallyFree_sliceRelation_of_etale.solution
end
