import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.Statements
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.ScalarOnSummand
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.MatrixTransport
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.FiniteLevelHomotopy
open ArtinGalois ArtinGalois.Fam
open scoped Classical

section gen
variable {L : Type} [Field L] {n0 n1 n2 : Type} [Fintype n0] [Fintype n1] [Fintype n2] [DecidableEq n1]
  {d0 : Matrix n1 n0 L} {d1 : Matrix n2 n1 L}

lemma IsMiddleHomotopic.symm {X Y : Matrix n1 n1 L} (h : IsMiddleHomotopic d0 d1 X Y) : IsMiddleHomotopic d0 d1 Y X := by
  obtain ⟨h0, h1, e⟩ := h
  refine ⟨-h0, -h1, ?_⟩
  rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← e, neg_sub]

lemma IsMiddleHomotopic.trans {X Y Z : Matrix n1 n1 L} (h : IsMiddleHomotopic d0 d1 X Y) (h' : IsMiddleHomotopic d0 d1 Y Z) : IsMiddleHomotopic d0 d1 X Z := by
  obtain ⟨h0, h1, e⟩ := h
  obtain ⟨h0', h1', e'⟩ := h'
  refine ⟨h0 + h0', h1 + h1', ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, show X - Z = (X - Y) + (Y - Z) by abel, e, e']; abel

lemma preserves_cycles_boundaries_of_comm {u : Matrix n1 n1 L} {u2 : Matrix n2 n2 L} {u0' : Matrix n0 n0 L} (h0 : u * d0 = d0 * u0')
    (h2 : d1 * u = u2 * d1) : Gd d0 d1 u := by
  refine ⟨fun x hx => ?_, fun y => ⟨u0' *ᵥ y, ?_⟩⟩
  · rw [Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · rw [Matrix.mulVec_mulVec, h0, ← Matrix.mulVec_mulVec]

lemma isMiddleHomotopic_transport {A' : Type} [CommRing A'] (yb : A' →+* L) {a0 a1 a2 : Type} [Fintype a0] [Fintype a1] [Fintype a2]
    (e0 : n0 ≃ a0) (e1 : n1 ≃ a1) (e2 : n2 ≃ a2) (D0 : Matrix a1 a0 A') (D1 : Matrix a2 a1 A') (P Q : Matrix a1 a1 A')
    (h0 : Matrix a0 a1 A') (h1 : Matrix a1 a2 A') (hPQ : P - Q = D0 * h0 + h1 * D1) :
    IsMiddleHomotopic (tr yb e1 e0 D0) (tr yb e2 e1 D1) (tr yb e1 e1 P) (tr yb e1 e1 Q) :=
  ⟨tr yb e0 e1 h0, tr yb e1 e2 h1, by rw [← tr_mul, ← tr_mul, ← tr_add, ← tr_sub, hPQ]⟩
end gen

lemma trL {A' L : Type} [CommRing A'] [CommRing L] (yb : A' →+* L) {a a' : Type} (e1 : a' ≃ a) {τ : Type}
    (Mf : τ → Matrix a a A') (l : List (τ × A')) :
    tr yb e1 e1 (l.map fun p => p.2 • Mf p.1).sum =
      ((l.map fun p => (p.1, yb p.2)).map fun p => p.2 • tr yb e1 e1 (Mf p.1)).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact tr_zero yb e1 e1
  | cons p l ih => simp only [List.map_cons, List.sum_cons, tr_add, tr_smul, ih]

lemma conv {A' L : Type} [CommRing A'] [Field L] (yb : A' →+* L) {a k a' : Type} [Fintype a] [Fintype k] [Fintype a']
    [DecidableEq k] (e : a' ≃ a) (f : Matrix a k A') (g : Matrix k a A') (u : Matrix a' a' L) :
    g.map yb * Matrix.reindex e e u * f.map yb = tr yb (Equiv.refl k) e g * u * tr yb e (Equiv.refl k) f := by
  have e1 : g.map yb = (tr yb (Equiv.refl k) e g).submatrix id e.symm := by ext i j; simp [tr]
  have e2 : f.map yb = (tr yb e (Equiv.refl k) f).submatrix e.symm id := by ext i j; simp [tr]
  rw [Matrix.reindex_apply, e1, e2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

variable {B : Base} {D : Datum B} {c : Coef B}

lemma hrk {H : Type} (C : Cx D c H) {A' L : Type} [CommRing A'] [Field L] (s' : bS D c →+* A') (θ : bT D c →+* A')
    (r : ℕ → ℕ) (hX : s' (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1) (hθ : θ.comp (levelwiseAlgebraMap D c) = s') (yb : A' →+* L)
    (yt : bT D c →+* L) (hyt : yt = yb.comp θ) (i : ℕ) : rankAtPoint yt (fun n => C.rk n i) = r i := by
  apply rankAtPoint_eq_of_const_on yt {n | ∀ i, C.rk n i = r i} _ _ _ (fun n hn => hn i)
  rw [← ind_eq, hyt, RingHom.comp_apply, ← RingHom.comp_apply θ (levelwiseAlgebraMap D c), hθ, hX, map_one]

lemma mmC {H : Type} (C : Cx D c H) {A' L : Type} [CommRing A'] [Field L] (s' : bS D c →+* A') (θ : bT D c →+* A')
    (r : ℕ → ℕ) (hX : s' (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1) (hθ : θ.comp (levelwiseAlgebraMap D c) = s') (yb : A' →+* L)
    (yt : bT D c →+* L) (hyt : yt = yb.comp θ) (i j k : ℕ)
    (M : ∀ n, Matrix (Fin (C.rk n k)) (Fin (C.rk n j)) (LevelWeightDiamondAlgebra D c n))
    (N : ∀ n, Matrix (Fin (C.rk n j)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint yt (fun n => M n * N n) = matrixFamilyAtPoint yt M * matrixFamilyAtPoint yt N := by
  have hr := hrk C s' θ r hX hθ yb yt hyt
  rw [reading s' θ hθ yb yt hyt (r i) (r k) (fun n => M n * N n) (hr i) (hr k),
    reading s' θ hθ yb yt hyt (r j) (r k) M (hr j) (hr k), reading s' θ hθ yb yt hyt (r i) (r j) N (hr i) (hr j),
    matS_mul s' _ hX (r i) (r j) (r k) (fun n hn => hn j), tr_mul yb _ (finCongr (hr j))]

end ArtinGaloisProofs.FiniteLevelHomotopy
