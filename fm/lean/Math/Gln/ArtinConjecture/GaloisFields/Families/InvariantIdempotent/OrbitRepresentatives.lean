import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.ConjugateElements
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

section inv
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}
  {C : Cx D c H} {r : ℕ → ℕ}

theorem gR_mul_opE_homotopic_of_isConjugateList (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hyp : C.FamilyComplexHypotheses) {g : AbsGaloisRat} (hg : GalK D g)
    {l l' : List (bT D c × R)} (h : IsConjugateList g l l') :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.gR σ r g i * C.opE σ r l i) (fun i => C.opE σ r l' i * C.gR σ r g i) := by
  induction h with
  | nil => exact chainHomotopic_congr₂ (chainHomotopic_refl₂ _ (fun _ => 0)) (by funext i; simp [opE_nil]) (by funext i; simp [opE_nil])
  | @cons p p' l l' hp _ ih =>
    exact chainHomotopic_congr₂ (chainHomotopic_add _ (chainHomotopic_smul _ p.2 (gR_mul_tR_homotopic_of_actRel hP hpat hyp hg hp.1)) ih)
      (by funext i; simp [opE_cons, Matrix.mul_add, Matrix.mul_smul])
      (by funext i; simp [opE_cons, Matrix.add_mul, Matrix.smul_mul, hp.2])

theorem opE_mul_opE_comm_homotopic (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (l1 l2 : List (bT D c × R)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.opE σ r l1 i * C.opE σ r l2 i) (fun i => C.opE σ r l2 i * C.opE σ r l1 i) :=
  opE_comm_homotopic_of_comm_tR hP hpat (C.opE σ r l2)
    (fun t => chainHomotopic_comm_imp _ (opE_comm_homotopic_of_comm_tR hP hpat (C.tR σ r t) (fun t' => tR_comm hP hpat t' t) l2)) l1

theorem mulL_comm' (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (l1 l2 : List (bT D c × R)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (mulL l1 l2)) (C.opE σ r (mulL l2 l1)) :=
  chainHomotopic_of_homotopic_of_homotopic _ (opE_mulL_homotopic_mul hP hpat l1 l2) (chainHomotopic_of_homotopic_of_homotopic _ (opE_mul_opE_comm_homotopic hP hpat l1 l2) (chainHomotopic_comm_imp _ (opE_mulL_homotopic_mul hP hpat l2 l1)))

theorem mulL_congr_left (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) {l1 l1' : List (bT D c × R)} (l2 : List (bT D c × R))
    (h : ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r l1) (C.opE σ r l1')) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (mulL l1 l2)) (C.opE σ r (mulL l1' l2)) :=
  chainHomotopic_of_homotopic_of_homotopic _ (opE_mulL_homotopic_mul hP hpat l1 l2) (chainHomotopic_of_homotopic_of_homotopic _ (chainHomotopic_mul_right _ (C.opE σ r l2) (isChain_opE hP hpat l2) h)
    (chainHomotopic_comm_imp _ (opE_mulL_homotopic_mul hP hpat l1' l2)))

theorem mulL_congr_right (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (l1 : List (bT D c × R)) {l2 l2' : List (bT D c × R)}
    (h : ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r l2) (C.opE σ r l2')) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (mulL l1 l2)) (C.opE σ r (mulL l1 l2')) :=
  chainHomotopic_of_homotopic_of_homotopic _ (opE_mulL_homotopic_mul hP hpat l1 l2) (chainHomotopic_of_homotopic_of_homotopic _ (chainHomotopic_mul_left _ (C.opE σ r l1) (isChain_opE hP hpat l1) h)
    (chainHomotopic_comm_imp _ (opE_mulL_homotopic_mul hP hpat l1 l2')))

theorem mulL_assoc' (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (a b e : List (bT D c × R)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (mulL (mulL a b) e)) (C.opE σ r (mulL a (mulL b e))) := by
  refine chainHomotopic_of_homotopic_of_homotopic _ (opE_mulL_homotopic_mul hP hpat _ e) (chainHomotopic_of_homotopic_of_homotopic _
    (chainHomotopic_mul_right _ (C.opE σ r e) (isChain_opE hP hpat e) (opE_mulL_homotopic_mul hP hpat a b)) ?_)
  refine chainHomotopic_of_homotopic_of_homotopic _ ?_ (chainHomotopic_comm_imp _ (opE_mulL_homotopic_mul hP hpat a _))
  have := chainHomotopic_mul_left _ (C.opE σ r a) (isChain_opE hP hpat a) (chainHomotopic_comm_imp _ (opE_mulL_homotopic_mul hP hpat b e))
  exact chainHomotopic_congr₂ this (by funext i; rw [Matrix.mul_assoc]) rfl

theorem prodL_perm (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) {ls ls' : List (List (bT D c × R))} (h : ls.Perm ls') :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (prodL ls)) (C.opE σ r (prodL ls')) := by
  induction h with
  | nil => exact chainHomotopic_refl₂ _ _
  | cons x _ ih => exact mulL_congr_right hP hpat x ih
  | swap x y l =>
    show ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (mulL y (mulL x (prodL l)))) (C.opE σ r (mulL x (mulL y (prodL l))))
    exact chainHomotopic_of_homotopic_of_homotopic _ (chainHomotopic_comm_imp _ (mulL_assoc' hP hpat y x _))
      (chainHomotopic_of_homotopic_of_homotopic _ (mulL_congr_left hP hpat _ (mulL_comm' hP hpat y x)) (mulL_assoc' hP hpat x y _))
  | trans _ _ ih1 ih2 => exact chainHomotopic_of_homotopic_of_homotopic _ ih1 ih2

theorem prodL_congr (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) {ls ls' : List (List (bT D c × R))}
    (h : List.Forall₂ (fun a b => ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r a) (C.opE σ r b)) ls ls') :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (prodL ls)) (C.opE σ r (prodL ls')) := by
  induction h with
  | nil => exact chainHomotopic_refl₂ _ _
  | @cons a b l l' hab _ ih =>
    exact chainHomotopic_of_homotopic_of_homotopic _ (mulL_congr_left hP hpat _ hab) (mulL_congr_right hP hpat b ih)

def actionClassRepresentative (κ : bT D c → bT D c → Prop) : AbsGaloisRat := Classical.epsilon fun g => GalK D g ∧ ActRel g = κ

def galoisActionClasses (hLG : GaloisActsOnHeckeAlgebra) (D : Datum B) (c : Coef B) : Finset (bT D c → bT D c → Prop) := by
  classical exact (hLG B D c).2.2.choose.image fun g => ActRel g

theorem mem_galoisActionClasses (hLG : GaloisActsOnHeckeAlgebra) {g : AbsGaloisRat} (hg : GalK D g) : ActRel (D := D) (c := c) g ∈ galoisActionClasses hLG D c := by
  classical
  obtain ⟨g0, hg0, he⟩ := (hLG B D c).2.2.choose_spec.2 g hg
  have : ActRel (D := D) (c := c) g = ActRel g0 := funext fun t => funext fun t' => propext (he t t')
  unfold galoisActionClasses; rw [this]; exact Finset.mem_image_of_mem _ hg0

theorem actionClassRepresentative_spec (hLG : GaloisActsOnHeckeAlgebra) {κ : bT D c → bT D c → Prop} (hκ : κ ∈ galoisActionClasses hLG D c) :
    GalK D (actionClassRepresentative κ) ∧ ActRel (actionClassRepresentative κ) = κ := by
  classical
  unfold galoisActionClasses at hκ
  obtain ⟨g0, hg0, he⟩ := Finset.mem_image.1 hκ
  exact Classical.epsilon_spec (p := fun g => GalK D g ∧ ActRel g = κ) ⟨g0, (hLG B D c).2.2.choose_spec.1 g0 hg0, he⟩

def lK (t0 : List (bT D c × R)) (κ : bT D c → bT D c → Prop) : List (bT D c × R) := conjugateList (actionClassRepresentative κ) t0

def tOne (hLG : GaloisActsOnHeckeAlgebra) (t0 : List (bT D c × R)) : List (bT D c × R) := prodL ((galoisActionClasses hLG D c).toList.map (lK t0))

theorem isConjugateList_actionClassRepresentative (hLG : GaloisActsOnHeckeAlgebra) (t0 : List (bT D c × R)) {κ : bT D c → bT D c → Prop} (hκ : κ ∈ galoisActionClasses hLG D c) :
    IsConjugateList (actionClassRepresentative κ) t0 (lK t0 κ) :=
  isConjugateList_conjugateList (fun t => (hLG B D c).2.1 _ t (actionClassRepresentative_spec hLG hκ).1) t0

end inv
end ArtinGaloisProofs.IdempotentChainMapExistence
