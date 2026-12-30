import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.CommonDenominator
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

section gam
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}
  {C : Cx D c H} {r : ℕ → ℕ}

def IsConjugateList (g : AbsGaloisRat) (l l' : List (bT D c × R)) : Prop :=
  List.Forall₂ (fun p p' => ActRel g p.1 p'.1 ∧ p.2 = p'.2) l l'

def conjugateList (g : AbsGaloisRat) (l : List (bT D c × R)) : List (bT D c × R) :=
  l.map fun p => (Classical.epsilon fun u => ActRel g p.1 u, p.2)

def prodL : List (List (bT D c × R)) → List (bT D c × R)
  | [] => [(1, 1)]
  | l :: ls => mulL l (prodL ls)

def mapListCoefficients {R' : Type} [CommRing R'] (f : R →+* R') (l : List (bT D c × R)) : List (bT D c × R') :=
  l.map fun p => (p.1, f p.2)

theorem isConjugateList_conjugateList {g : AbsGaloisRat} (hex : ∀ t : bT D c, ∃ t', ActRel g t t') (l : List (bT D c × R)) :
    IsConjugateList g l (conjugateList g l) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons p l ih => exact List.Forall₂.cons ⟨Classical.epsilon_spec (hex p.1), rfl⟩ ih

theorem actRel_mul {g : AbsGaloisRat} {s s' u u' : bT D c} (h : ActRel g s u) (h' : ActRel g s' u') :
    ActRel g (s * s') (u * u') := by
  intro n
  obtain ⟨P, hP1, hP2⟩ := h n
  obtain ⟨Q, hQ1, hQ2⟩ := h' n
  refine ⟨P * Q, ?_, ?_⟩
  · show Ideal.Quotient.mk _ (P * Q) = s.at n * s'.at n
    rw [map_mul]; exact congrArg₂ (· * ·) hP1 hQ1
  · show Ideal.Quotient.mk _ (galoisActionFreeHeckeAlgebra n g (P * Q)) = u.at n * u'.at n
    rw [map_mul, map_mul]; exact congrArg₂ (· * ·) hP2 hQ2

theorem actRel_one (g : AbsGaloisRat) : ActRel (D := D) (c := c) g 1 1 := by
  intro n
  refine ⟨1, ?_, ?_⟩
  · show Ideal.Quotient.mk _ 1 = (1 : AbstractLevelHeckeAlgebra D c n); rw [map_one]; rfl
  · show Ideal.Quotient.mk _ (galoisActionFreeHeckeAlgebra n g 1) = (1 : AbstractLevelHeckeAlgebra D c n); rw [map_one, map_one]; rfl

theorem isConjugateList_map_mul {g : AbsGaloisRat} (p p' : bT D c × R) (hp : ActRel g p.1 p'.1 ∧ p.2 = p'.2) {l l' : List (bT D c × R)}
    (h : IsConjugateList g l l') :
    IsConjugateList g (l.map fun q => (p.1 * q.1, p.2 * q.2)) (l'.map fun q => (p'.1 * q.1, p'.2 * q.2)) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hq _ ih => exact List.Forall₂.cons ⟨actRel_mul hp.1 hq.1, by simp [hp.2, hq.2]⟩ ih

theorem isConjugateList_append {g : AbsGaloisRat} {l1 l1' l2 l2' : List (bT D c × R)} (h1 : IsConjugateList g l1 l1') (h2 : IsConjugateList g l2 l2') :
    IsConjugateList g (l1 ++ l2) (l1' ++ l2') := List.rel_append h1 h2

theorem isConjugateList_mulL {g : AbsGaloisRat} {l1 l1' l2 l2' : List (bT D c × R)} (h1 : IsConjugateList g l1 l1') (h2 : IsConjugateList g l2 l2') :
    IsConjugateList g (mulL l1 l2) (mulL l1' l2') := by
  induction h1 with
  | nil => exact List.Forall₂.nil
  | cons hp _ ih =>
    simp only [mulL, List.flatMap_cons]
    exact isConjugateList_append (isConjugateList_map_mul _ _ hp h2) ih

theorem isConjugateList_prodL {g : AbsGaloisRat} {ls ls' : List (List (bT D c × R))} (h : List.Forall₂ (IsConjugateList g) ls ls') :
    IsConjugateList g (prodL ls) (prodL ls') := by
  induction h with
  | nil => exact List.Forall₂.cons ⟨actRel_one g, rfl⟩ List.Forall₂.nil
  | cons hl _ ih => exact isConjugateList_mulL hl ih

theorem isConjugateList_trans (hLG : GaloisActsOnHeckeAlgebra) {g g' : AbsGaloisRat} (hg : GalK D g) (hg' : GalK D g') {l l' l'' : List (bT D c × R)}
    (h1 : IsConjugateList g' l l') (h2 : IsConjugateList g l' l'') : IsConjugateList (g * g') l l'' := by
  induction h1 generalizing l'' with
  | nil => cases h2; exact List.Forall₂.nil
  | cons hp _ ih =>
    cases h2 with
    | cons hq h2' =>
      refine List.Forall₂.cons ⟨((hLG B D c).1 g g' hg hg' _ _).2 ⟨_, hp.1, hq.1⟩, hp.2.trans hq.2⟩ (ih h2')

theorem isConjugateList_of_actRel_eq {g g' : AbsGaloisRat} (he : ActRel (D := D) (c := c) g = ActRel g') {l l' : List (bT D c × R)}
    (h : IsConjugateList g l l') : IsConjugateList g' l l' := by
  unfold IsConjugateList at h ⊢; rw [← he]; exact h

theorem yE_eq_of_relL {K : Type} [Field K] (ρ : R →+* K) (y : bT D c →+* K) {g : AbsGaloisRat} (hy : InvAt g y)
    {l l' : List (bT D c × R)} (h : IsConjugateList g l l') : yE ρ y l' = yE ρ y l := by
  induction h with
  | nil => rfl
  | cons hp _ ih => rw [yE_cons_eq_add, yE_cons_eq_add, ih, hy _ _ hp.1, hp.2]

theorem yE_prodL_eq_prod {K : Type} [CommRing K] (ρ : R →+* K) (y : bT D c →+* K) (ls : List (List (bT D c × R))) :
    yE ρ y (prodL ls) = (ls.map (yE ρ y)).prod := by
  induction ls with
  | nil => simp [prodL, yE]
  | cons l ls ih => rw [prodL, yE_mulL_eq_mul, ih, List.map_cons, List.prod_cons]

theorem mapListCoefficients_mulL {R' : Type} [CommRing R'] (f : R →+* R') (l1 l2 : List (bT D c × R)) :
    mapListCoefficients f (mulL l1 l2) = mulL (mapListCoefficients f l1) (mapListCoefficients f l2) := by
  simp [mapListCoefficients, mulL, List.map_flatMap, List.flatMap_map, Function.comp_def, map_mul]

theorem mapListCoefficients_prodL {R' : Type} [CommRing R'] (f : R →+* R') (ls : List (List (bT D c × R))) :
    mapListCoefficients f (prodL ls) = prodL (ls.map (mapListCoefficients f)) := by
  induction ls with
  | nil => simp [prodL, mapListCoefficients]
  | cons l ls ih => rw [prodL, mapListCoefficients_mulL, ih, List.map_cons, prodL]

theorem mapListCoefficients_conjugateList {R' : Type} [CommRing R'] (f : R →+* R') (g : AbsGaloisRat) (l : List (bT D c × R)) :
    mapListCoefficients f (conjugateList g l) = conjugateList g (mapListCoefficients f l) := by
  simp [mapListCoefficients, conjugateList, Function.comp_def]

theorem yE_mapC_eq_comp {R' K : Type} [CommRing R'] [CommRing K] (f : R →+* R') (ρ : R' →+* K) (y : bT D c →+* K)
    (l : List (bT D c × R)) : yE ρ y (mapListCoefficients f l) = yE (ρ.comp f) y l := by
  simp [yE, mapListCoefficients, Function.comp_def]

end gam
end ArtinGaloisProofs.IdempotentChainMapExistence
