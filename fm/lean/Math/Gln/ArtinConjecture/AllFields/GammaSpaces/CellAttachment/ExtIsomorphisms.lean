import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.Triangles
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Criteria
import Gln.ArtinConjecture.AllFields.GammaSpaces.Delooping.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

open FiniteProjectiveDimension Pretriangulated
open ComplexShape (embeddingDownNat)

section
variable {A : Type 1} [Category.{0} A] [Abelian A] {K L K' L' : ChainComplex A ℕ}
local notation "ε" => embeddingDownNat

structure Raised (K L : ChainComplex A ℕ) where
  e (i : ℕ) : K.X i ≅ L.X (i + 1)
  comm (i : ℕ) : (e (i + 1)).hom ≫ L.d (i + 1 + 1) (i + 1) = K.d (i + 1) i ≫ (e i).hom
  zero : IsZero (L.X 0)

namespace Raised
variable (r : Raised K L)

def f (n : ℤ) : (K.extend ε).X n ⟶ (L.extend ε).X (n + -1) :=
  if h : n ≤ 0 then (K.extendXIso ε (i := n.natAbs) (show -_ = n by omega) ≪≫ (n.negOnePow • r.e _) ≪≫
    (L.extendXIso ε (show -_ = n + -1 by omega)).symm).hom else 0

lemma f_eq {n : ℤ} (i : ℕ) (h : -(i : ℤ) = n) :
    r.f n = (K.extendXIso ε h ≪≫ (n.negOnePow • r.e i) ≪≫ (L.extendXIso ε (show -_ = n + -1 by omega)).symm).hom := by
  obtain rfl : i = n.natAbs := by omega
  exact dif_pos (by omega)

include r in
lemma isZero {n : ℤ} (h : 0 < n) : IsZero ((L.extend ε).X (n + -1)) := by
  by_cases h : n = 1
  exacts [r.zero.of_iso (L.extendXIso ε (show -_ = n + -1 by omega)), L.isZero_extend_X _ _ fun i => show -_ ≠ n + -1 by omega]

lemma f_comm (n : ℤ) : r.f n ≫ (-(L.extend ε).d (n + -1) (n + 1 + -1)) = (K.extend ε).d n (n + 1) ≫ r.f (n + 1) := by
  by_cases h : 0 < n + 1
  · exact (r.isZero h).eq_of_tgt _ _
  obtain ⟨i, hi⟩ : ∃ i : ℕ, -(i : ℤ) = n + 1 := ⟨(n + 1).natAbs, by omega⟩
  rw [r.f_eq i hi, r.f_eq (i + 1) (by omega), K.extend_d_eq ε (i := i + 1) (j := i) (show -_ = n by omega) hi,
    L.extend_d_eq ε (i := i + 1 + 1) (j := i + 1) (show -_ = n + -1 by omega) (show -_ = n + 1 + -1 by omega)]
  simp [Int.negOnePow_succ, reassoc_of% r.comm i]

instance (n : ℤ) : IsIso (r.f n) := by
  by_cases h : 0 < n
  · exact (K.isZero_extend_X ε _ fun i => show -_ ≠ n by omega).isIso (r.isZero h) _
  · rw [r.f_eq n.natAbs (by omega)]; infer_instance

def iso : K.extend ε ≅ (shiftFunctor (CochainComplex A ℤ) (-1 : ℤ)).obj (L.extend ε) :=
  Hom.isoOfComponents (fun n => (asIso (r.f n) :)) (by rintro n _ rfl; exact (congrArg (r.f n ≫ ·) (neg_one_zsmul _)).trans (r.f_comm n))

lemma f_natural (r' : Raised K' L') (u : K ⟶ K') (v : L ⟶ L') (w : ∀ i, u.f i ≫ (r'.e i).hom = (r.e i).hom ≫ v.f (i + 1)) (n : ℤ) :
    (extendMap u ε).f n ≫ r'.f n = r.f n ≫ (extendMap v ε).f (n + -1) := by
  by_cases h : 0 < n
  · exact (r'.isZero h).eq_of_tgt _ _
  obtain ⟨i, hi⟩ : ∃ i : ℕ, -(i : ℤ) = n := ⟨n.natAbs, by omega⟩
  rw [r.f_eq i hi, r'.f_eq i hi, extendMap_f u ε (i := i) hi, extendMap_f v ε (i := i + 1) (show -_ = n + -1 by omega)]
  simp [reassoc_of% w i]
end Raised

variable [HasDerivedCategory.{1} A] {X Y Z X' Y' : DerivedCategory A} {φ : X ⟶ Y} {ψ : Y ⟶ Z} {t : Bool} {j : ℤ}

def IsIsoAtDegree (t : Bool) (φ : X ⟶ Y) (j : ℤ) : Prop := bif t then ∀ M, Bij φ (sg j M) else IsIso ((DerivedCategory.homologyFunctor A j).map φ)

lemma at_iso (φ : X ⟶ Y) [IsIso φ] : IsIsoAtDegree t φ j := by
  cases t
  exacts [Functor.map_isIso _ φ, fun M => (asIso φ).symm.homFromEquiv.bijective]

lemma IsIsoAtDegree.left (h : IsIsoAtDegree t φ j) : IsIsoAtDegree t (φ ≫ ψ) j ↔ IsIsoAtDegree t ψ j := by
  cases t <;> simp only [IsIsoAtDegree, cond_true, cond_false, Bij, FiniteProjectiveDimension.comp_eq, Functor.map_comp] at *
  exacts [isIso_comp_left_iff _ _, forall_congr' fun M => (h M).of_comp_iff' _]

lemma IsIsoAtDegree.right (h : IsIsoAtDegree t ψ j) : IsIsoAtDegree t (φ ≫ ψ) j ↔ IsIsoAtDegree t φ j := by
  cases t <;> simp only [IsIsoAtDegree, cond_true, cond_false, Bij, FiniteProjectiveDimension.comp_eq, Functor.map_comp] at *
  exacts [isIso_comp_right_iff _ _, forall_congr' fun M => Function.Bijective.of_comp_iff _ (h M)]

lemma at_congr {φ' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (w : φ ≫ b = a ≫ φ') (_ : IsIso a) (_ : IsIso b) : IsIsoAtDegree t φ j ↔ IsIsoAtDegree t φ' j := by
  rw [← (at_iso b).right, w, (at_iso a).left]

lemma at_shift (φ : X ⟶ Y) : IsIsoAtDegree t (φ⟦(-1 : ℤ)⟧') (j + 1) ↔ IsIsoAtDegree t φ j := by
  cases t
  exacts [NatIso.isIso_map_iff ((DerivedCategory.homologyFunctor A 0).shiftIso (-1) (j + 1) j (by omega)) φ,
    forall_congr' fun M => bij_shift (singleShiftIso _ _ _ (by omega) M)]

lemma Raised.at (r : Raised K L) (r' : Raised K' L') (u : K ⟶ K') (v : L ⟶ L') (w : ∀ i, u.f i ≫ (r'.e i).hom = (r.e i).hom ≫ v.f (i + 1)) :
    IsIsoAtDegree t (FiniteProjectiveDimension₂.der.map u) (j + 1) ↔ IsIsoAtDegree t (FiniteProjectiveDimension₂.der.map v) j := by
  have h : extendMap u ε ≫ r'.iso.hom = r.iso.hom ≫ (shiftFunctor (CochainComplex A ℤ) (-1 : ℤ)).map (extendMap v ε) :=
    HomologicalComplex.hom_ext _ _ (r.f_natural r' u v w)
  have h₁ := at_congr (t := t) (j := j + 1) (DerivedCategory.Q.map_commSq ⟨h⟩).w inferInstance inferInstance
  have h₂ := at_congr (t := t) (j := j + 1) ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).hom.naturality (extendMap v ε)) inferInstance inferInstance
  exact h₁.trans (h₂.trans (at_shift (FiniteProjectiveDimension₂.der.map v)))

lemma at_false (u : K ⟶ L) : IsIsoAtDegree false (FiniteProjectiveDimension₂.der.map u) j ↔ ∀ i : ℕ, -(i : ℤ) = j → QuasiIsoAt u i := by
  refine ((NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors A j) (extendMap u ε)).trans
    (quasiIsoAt_iff_isIso_homologyMap (extendMap u ε) j).symm).trans ⟨fun h i e => (quasiIsoAt_extendMap_iff u ε e).1 h, fun h => ?_⟩
  by_cases! e : ∃ i : ℕ, -(i : ℤ) = j
  · exact e.elim fun i e => (quasiIsoAt_extendMap_iff u ε e).2 (h i e)
  · exact (quasiIsoAt_iff_exactAt _ _ (K.extend_exactAt ε j e)).2 (L.extend_exactAt ε j e)

lemma at_true (h : ∀ i, j - 1 ≤ i → IsIsoAtDegree false φ i) : IsIsoAtDegree true φ j := by
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle φ
  have hZ : Z.IsLE (j - 2) := (DerivedCategory.isLE_iff _ _).2 fun i hi =>
    (DerivedCategory.HomologySequence.exact₃ _ hT i (i + 1) rfl).isZero_X₂
      ((DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT i).1 (@IsIso.epi_of_iso _ _ _ _ _ (h i (by omega))))
      ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT i _ rfl).1 (@IsIso.mono_of_iso _ _ _ _ _ (h (i + 1) (by omega))))
  intro M
  have z {W : DerivedCategory A} {i : ℤ} (h : W.IsLE i) (hi : i < j) (v : W ⟶ sg j M) : v = 0 :=
    DerivedCategory.TStructure.t.zero_of_isLE_of_isGE v i j hi h (inferInstanceAs (((DerivedCategory.singleFunctor A j).obj M).IsGE j))
  refine Bij.mk (fun u hu => ?_) fun u => ?_
  · obtain ⟨v, hv⟩ := Triangle.yoneda_exact₂ _ hT u hu
    exact hv.trans ((congrArg (g ≫ ·) (z hZ (by omega) v)).trans comp_zero)
  · exact (Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) u
      (z (DerivedCategory.TStructure.t.isLE_shift Z (j - 2) (-1) (j - 1) (by omega)) (by omega) _)).imp fun _ h => h.symm

lemma exists_cochain (u : K ⟶ L) (hu : ∀ i, Mono (u.f i)) (hP : ∀ i, Projective (cokernel (u.f i))) {n : ℕ}
    (h : ∀ j : ℤ, -n - 1 ≤ j → j ≤ -n → IsIsoAtDegree true (FiniteProjectiveDimension₂.der.map u) j) {M : A} (a : L.X (n + 1) ⟶ M) (h₁ : u.f _ ≫ a = 0)
    (h₂ : L.d (n + 2) _ ≫ a = 0) : ∃ b, L.d (n + 1) n ≫ b = a := by
  have := mono_of_mono_f u hu
  obtain ⟨N, π, w, hS⟩ : ∃ (N : _) (π : L ⟶ N) (w : _), (ShortComplex.mk u π w).ShortExact :=
    ⟨_, _, cokernel.condition u, { exact := ShortComplex.exact_cokernel u }⟩
  have hi (i) := hS.map_of_exact (eval _ _ i)
  have hN (i) : Projective (N.X i) := (hP i).of_iso ((colimit.isColimit _).coconePointUniqueUpToIso (hi i).gIsCokernel)
  have hT := DerivedCategory.triangleOfSES_distinguished (S := .mk (extendMap u ε) (extendMap π ε) (by rw [← extendMap_comp, w, extendMap_zero]))
    (shortExact_of_degreewise_shortExact _ fun j => by
      by_cases! e : ∃ i, embeddingDownNat.f i = j
      · obtain ⟨i, e⟩ := e
        have h {K L : ChainComplex A ℕ} (u : K ⟶ L) : (K.extendXIso ε e).inv ≫ (extendMap u ε).f j = u.f i ≫ (L.extendXIso ε e).inv := by
          simp [extendMap_f u ε e]
        exact ShortComplex.shortExact_of_iso (by
          exact ShortComplex.isoMk (K.extendXIso ε e).symm (L.extendXIso ε e).symm (N.extendXIso ε e).symm (h u) (h π)) (hi i)
      · exact .mk' (ShortComplex.exact_of_isZero_X₂ _ (L.isZero_extend_X ε j e)) ((K.isZero_extend_X ε j e).mono _)
          ((N.isZero_extend_X ε j e).epi _))
  obtain ⟨a, rfl⟩ : ∃ a' : N.X (n + 1) ⟶ M, π.f _ ≫ a' = a := ⟨_, (CokernelCofork.IsColimit.desc' (hi (n + 1)).gIsCokernel a h₁).2⟩
  have : Epi (π.f (n + 2)) := (hi _).epi_g
  obtain ⟨b, rfl⟩ := (FiniteProjectiveDimension₂.extZero_iff (K := N) n M).1 (orth_of_bij hT (h _ (by omega) (by omega) M) (h _ (by omega) (by omega) M)) a
    (by rw [← cancel_epi (π.f (n + 2)), π.comm_assoc, h₂, comp_zero])
  exact ⟨π.f n ≫ b, (π.comm_assoc _ _ _).symm⟩
end

variable {R I : Type} [CommRing R] [SmallCategory I] {K L M K' L' : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} {t : Bool} {j : ℤ}
  {u : K ⟶ L} {v : L ⟶ M}

def IsComplexIsoAtDegree (t : Bool) (u : K ⟶ L) (j : ℤ) : Prop := IsIsoAtDegree t ((complexToDerived R I).map u) j

lemma on_of_quasiIso (h : ∀ i, QuasiIso (u.app i)) : IsComplexIsoAtDegree t u j := have := (isIso_complexToDerived_iff R I u).2 h; at_iso _
lemma IsComplexIsoAtDegree.left (h : IsComplexIsoAtDegree t u j) : IsComplexIsoAtDegree t (u ≫ v) j ↔ IsComplexIsoAtDegree t v j := by rw [IsComplexIsoAtDegree, Functor.map_comp]; exact IsIsoAtDegree.left h
lemma IsComplexIsoAtDegree.right (h : IsComplexIsoAtDegree t v j) : IsComplexIsoAtDegree t (u ≫ v) j ↔ IsComplexIsoAtDegree t u j := by rw [IsComplexIsoAtDegree, Functor.map_comp]; exact IsIsoAtDegree.right h

lemma on_nat {𝒞 : Type*} [Category 𝒞] {F G : 𝒞 ⥤ I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} (α : F ⟶ G) {X Y : 𝒞} (f : X ⟶ Y)
    (hX : IsComplexIsoAtDegree t (α.app X) j) (hY : IsComplexIsoAtDegree t (α.app Y) j) : IsComplexIsoAtDegree t (F.map f) j ↔ IsComplexIsoAtDegree t (G.map f) j := by rw [← hY.right, α.naturality, hX.left]

lemma on_false : IsComplexIsoAtDegree false u j ↔ ∀ i : ℕ, -(i : ℤ) = j → ∀ o, QuasiIsoAt (u.app o) i :=
  (at_false ((pack R I _).map u)).trans (forall₂_congr fun _ _ => quasiIsoAt_iff_evaluation _ _)

lemma on_true (h : ∀ i, j - 1 ≤ i → IsComplexIsoAtDegree false u i) : IsComplexIsoAtDegree true u j := at_true h

end ArtinAllFields.GammaSpaceModel.Cell
