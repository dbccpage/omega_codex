import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.ConjugateUniqueness
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

section lists
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}
  {C : Cx D c H} {r : ℕ → ℕ}

theorem opE_nil : C.opE σ r [] = fun _ => 0 := by funext i; simp [Cx.opE]

theorem opE_cons (p : bT D c × R) (l : List (bT D c × R)) :
    C.opE σ r (p :: l) = fun i => p.2 • C.tR σ r p.1 i + C.opE σ r l i := by
  funext i; simp [Cx.opE, Cx.tR]

theorem opE_append (l1 l2 : List (bT D c × R)) :
    C.opE σ r (l1 ++ l2) = fun i => C.opE σ r l1 i + C.opE σ r l2 i := by
  funext i; simp [Cx.opE]

theorem opE_map_mul_eq_smul (a : R) (l : List (bT D c × R)) :
    C.opE σ r (l.map fun p => (p.1, a * p.2)) = fun i => a • C.opE σ r l i := by
  induction l with
  | nil => simp [opE_nil]
  | cons p l ih => rw [List.map_cons, opE_cons, opE_cons, ih]; funext i; simp [smul_add, smul_smul]

theorem isChain_opE (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (l : List (bT D c × R)) : IsChain (C.baseChangedDifferential σ r) (C.opE σ r l) := by
  induction l with
  | nil => rw [opE_nil]; exact chain_zero _
  | cons p l ih => rw [opE_cons]; exact chain_add _ (chain_smul _ p.2 (tR_chain hP hpat p.1)) ih

theorem opE_comm_homotopic_of_comm_tR (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (X : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R)
    (hc : ∀ t, ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.tR σ r t i * X i) (fun i => X i * C.tR σ r t i))
    (l : List (bT D c × R)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.opE σ r l i * X i) (fun i => X i * C.opE σ r l i) := by
  induction l with
  | nil => exact chainHomotopic_congr₂ (chainHomotopic_refl₂ _ (fun _ => 0)) (by funext i; simp [opE_nil]) (by funext i; simp [opE_nil])
  | cons p l ih =>
    exact chainHomotopic_congr₂ (chainHomotopic_add _ (chainHomotopic_smul _ p.2 (hc p.1)) ih)
      (by funext i; simp [opE_cons, Matrix.add_mul, Matrix.smul_mul])
      (by funext i; simp [opE_cons, Matrix.mul_add, Matrix.mul_smul])

theorem opE_map {R' : Type} [CommRing R'] (f : R →+* R') (l : List (bT D c × R)) :
    C.opE (f.comp σ) r (l.map fun p => (p.1, f p.2)) = fun i => (C.opE σ r l i).map f := by
  induction l with
  | nil => funext i; simp [opE_nil]
  | cons p l ih =>
    rw [List.map_cons, opE_cons, opE_cons, ih]; funext i; ext a b
    simp [Matrix.map_apply, Cx.tR, matrixFamilyInAlgebra]; rfl

def mulL (l1 l2 : List (bT D c × R)) : List (bT D c × R) :=
  l1.flatMap fun p => l2.map fun q => (p.1 * q.1, p.2 * q.2)

theorem opE_map_mul_homotopic_smul_tR_mul (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (p : bT D c × R) (l2 : List (bT D c × R)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (l2.map fun q => (p.1 * q.1, p.2 * q.2)))
      (fun i => (p.2 • C.tR σ r p.1 i) * C.opE σ r l2 i) := by
  induction l2 with
  | nil => exact chainHomotopic_congr₂ (chainHomotopic_refl₂ _ (fun _ => 0)) (by funext i; simp [opE_nil]) (by funext i; simp [opE_nil])
  | cons q l2 ih =>
    exact chainHomotopic_congr₂ (chainHomotopic_add _ (chainHomotopic_smul _ (p.2 * q.2) (tR_mul hP hpat p.1 q.1)) ih)
      (by funext i; simp [opE_cons])
      (by funext i; simp [opE_cons, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul])

theorem opE_mulL_homotopic_mul (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (l1 l2 : List (bT D c × R)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (mulL l1 l2)) (fun i => C.opE σ r l1 i * C.opE σ r l2 i) := by
  induction l1 with
  | nil => exact chainHomotopic_congr₂ (chainHomotopic_refl₂ _ (fun _ => 0)) (by funext i; simp [mulL, opE_nil]) (by funext i; simp [opE_nil])
  | cons p l1 ih =>
    have e : mulL (p :: l1) l2 = l2.map (fun q => (p.1 * q.1, p.2 * q.2)) ++ mulL l1 l2 := by
      simp [mulL, List.flatMap_cons]
    rw [e, opE_append]
    exact chainHomotopic_congr₂ (chainHomotopic_add _ (opE_map_mul_homotopic_smul_tR_mul hP hpat p l2) ih) rfl
      (by funext i; simp [opE_cons, Matrix.add_mul])

def yE {L : Type} [CommRing L] (ρ : R →+* L) (y : bT D c →+* L) (l : List (bT D c × R)) : L :=
  (l.map fun p => ρ p.2 * y p.1).sum

theorem yE_cons_eq_add {L : Type} [CommRing L] (ρ : R →+* L) (y : bT D c →+* L) (p : bT D c × R) (l : List (bT D c × R)) :
    yE ρ y (p :: l) = ρ p.2 * y p.1 + yE ρ y l := by simp [yE]

theorem yE_mulL_eq_mul {L : Type} [CommRing L] (ρ : R →+* L) (y : bT D c →+* L) (l1 l2 : List (bT D c × R)) :
    yE ρ y (mulL l1 l2) = yE ρ y l1 * yE ρ y l2 := by
  have hs : ∀ (p : bT D c × R) (l : List (bT D c × R)),
      yE ρ y (l.map fun q => (p.1 * q.1, p.2 * q.2)) = ρ p.2 * y p.1 * yE ρ y l := by
    intro p l
    induction l with
    | nil => simp [yE]
    | cons q l ih => rw [List.map_cons, yE_cons_eq_add, yE_cons_eq_add, ih]; simp only [map_mul]; ring
  induction l1 with
  | nil => simp [mulL, yE]
  | cons p l1 ih =>
    have e : mulL (p :: l1) l2 = l2.map (fun q => (p.1 * q.1, p.2 * q.2)) ++ mulL l1 l2 := by
      simp [mulL, List.flatMap_cons]
    rw [e, yE_cons_eq_add, add_mul, ← ih, ← hs]; simp [yE]

def powL (l : List (bT D c × R)) : ℕ → List (bT D c × R)
  | 0 => [(1, 1)]
  | k + 1 => mulL (powL l k) l

theorem opE_powL_homotopic_pow (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (l : List (bT D c × R)) (k : ℕ) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (powL l k)) (fun i => C.opE σ r l i ^ k) := by
  induction k with
  | zero =>
    exact chainHomotopic_congr₂ (tR_one hP hpat) (by funext i; simp [powL, opE_cons, opE_nil]) (by funext i; simp)
  | succ k ih =>
    exact chainHomotopic_congr₂ (chainHomotopic_of_homotopic_of_homotopic _ (opE_mulL_homotopic_mul hP hpat (powL l k) l)
      (chainHomotopic_mul_right _ (C.opE σ r l) (isChain_opE hP hpat l) ih)) rfl (by funext i; simp [pow_succ])

theorem yE_powL_eq_pow {L : Type} [CommRing L] (ρ : R →+* L) (y : bT D c →+* L) (l : List (bT D c × R)) (k : ℕ) :
    yE ρ y (powL l k) = yE ρ y l ^ k := by
  induction k with
  | zero => simp [powL, yE]
  | succ k ih => rw [powL, yE_mulL_eq_mul, ih, pow_succ]

def listPolynomialEval (E : Polynomial R) (l : List (bT D c × R)) : ℕ → List (bT D c × R)
  | 0 => []
  | k + 1 => listPolynomialEval E l k ++ (powL l k).map fun p => (p.1, E.coeff k * p.2)

theorem opE_listPolynomialEval_homotopic_sum (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (E : Polynomial R) (l : List (bT D c × R)) (N : ℕ) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (listPolynomialEval E l N)) (fun i => ∑ k ∈ Finset.range N, E.coeff k • C.opE σ r l i ^ k) := by
  induction N with
  | zero => exact chainHomotopic_congr₂ (chainHomotopic_refl₂ _ (fun _ => 0)) (by funext i; simp [listPolynomialEval, opE_nil]) (by funext i; simp)
  | succ N ih =>
    rw [listPolynomialEval, opE_append, opE_map_mul_eq_smul]
    exact chainHomotopic_congr₂ (chainHomotopic_add _ ih (chainHomotopic_smul _ (E.coeff N) (opE_powL_homotopic_pow hP hpat l N))) rfl
      (by funext i; rw [Finset.sum_range_succ])

theorem opE_listPolynomialEval_homotopic_aeval (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (E : Polynomial R) (l : List (bT D c × R)) :
    ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (listPolynomialEval E l (E.natDegree + 1))) (fun i => Polynomial.aeval (C.opE σ r l i) E) :=
  chainHomotopic_congr₂ (opE_listPolynomialEval_homotopic_sum hP hpat E l _) rfl (by funext i; rw [Polynomial.aeval_eq_sum_range])

theorem yE_polyL_eq_sum {L : Type} [CommRing L] (ρ : R →+* L) (y : bT D c →+* L) (E : Polynomial R)
    (l : List (bT D c × R)) (N : ℕ) :
    yE ρ y (listPolynomialEval E l N) = ∑ k ∈ Finset.range N, ρ (E.coeff k) * yE ρ y l ^ k := by
  induction N with
  | zero => simp [listPolynomialEval, yE]
  | succ N ih =>
    rw [listPolynomialEval, Finset.sum_range_succ, ← ih]
    have hs : ∀ (a : R) (l' : List (bT D c × R)), yE ρ y (l'.map fun p => (p.1, a * p.2)) = ρ a * yE ρ y l' := by
      intro a l'
      induction l' with
      | nil => simp [yE]
      | cons q l' ih' => rw [List.map_cons, yE_cons_eq_add, yE_cons_eq_add, ih']; simp only [map_mul]; ring
    have ha : ∀ l1 l2 : List (bT D c × R), yE ρ y (l1 ++ l2) = yE ρ y l1 + yE ρ y l2 := by
      intro l1 l2; simp [yE]
    rw [ha, hs, yE_powL_eq_pow]

theorem yE_polyL_eq_eval {L : Type} [CommRing L] (ρ : R →+* L) (y : bT D c →+* L) (E : Polynomial R)
    (l : List (bT D c × R)) : yE ρ y (listPolynomialEval E l (E.natDegree + 1)) = (E.map ρ).eval (yE ρ y l) := by
  rw [yE_polyL_eq_sum, Polynomial.eval_eq_sum_range' (n := E.natDegree + 1)]
  · simp [Polynomial.coeff_map]
  · exact Nat.lt_succ_of_le (Polynomial.natDegree_map_le)

end lists
end ArtinGaloisProofs.IdempotentChainMapExistence
