import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.MatrixProducts
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.FiniteLevelHomotopy
open ArtinGalois ArtinGalois.Fam
open scoped Classical

variable {B : Base} {D : Datum B} {c : Coef B}

lemma isMiddleHomotopic_matrixAtPoint {H : Type} (C : Cx D c H) (m : ℕ) {A' L : Type} [CommRing A'] [Field L] (s' : bS D c →+* A')
    (θ : bT D c →+* A') (r : ℕ → ℕ) (hX : s' (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1) (hθ : θ.comp (levelwiseAlgebraMap D c) = s')
    (yb : A' →+* L) (yt : bT D c →+* L) (hyt : yt = yb.comp θ)
    (Xf Yf : ∀ n i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (hh : ∀ n, ChainHomotopic (C.d n) (Xf n) (Yf n)) :
    IsMiddleHomotopic (matrixFamilyAtPoint yt fun n => C.d n m) (matrixFamilyAtPoint yt fun n => C.d n (m + 1)) (matrixFamilyAtPoint yt fun n => Xf n (m + 1))
      (matrixFamilyAtPoint yt fun n => Yf n (m + 1)) := by
  have hr := hrk C s' θ r hX hθ yb yt hyt
  unfold ChainHomotopic at hh
  choose h _ hh1 using hh
  have eq : matrixFamilyInAlgebra s' (r (m + 1)) (r (m + 1)) (fun n => Xf n (m + 1)) - matrixFamilyInAlgebra s' (r (m + 1)) (r (m + 1)) (fun n => Yf n (m + 1)) =
      matrixFamilyInAlgebra s' (r m) (r (m + 1)) (fun n => C.d n m) * matrixFamilyInAlgebra s' (r (m + 1)) (r m) (fun n => h n m) +
      matrixFamilyInAlgebra s' (r (m + 1 + 1)) (r (m + 1)) (fun n => h n (m + 1)) *
        matrixFamilyInAlgebra s' (r (m + 1)) (r (m + 1 + 1)) (fun n => C.d n (m + 1)) := by
    rw [← matS_sub, ← matS_mul s' _ hX (r (m + 1)) (r m) (r (m + 1)) (fun n hn => hn m),
      ← matS_mul s' _ hX (r (m + 1)) (r (m + 1 + 1)) (r (m + 1)) (fun n hn => hn (m + 1 + 1)), ← matS_add]
    congr 1; funext n; exact hh1 n m
  rw [reading s' θ hθ yb yt hyt (r m) (r (m + 1)) (fun n => C.d n m) (hr m) (hr (m + 1)),
    reading s' θ hθ yb yt hyt (r (m + 1)) (r (m + 1 + 1)) (fun n => C.d n (m + 1)) (hr (m + 1)) (hr (m + 1 + 1)),
    reading s' θ hθ yb yt hyt (r (m + 1)) (r (m + 1)) (fun n => Xf n (m + 1)) (hr (m + 1)) (hr (m + 1)),
    reading s' θ hθ yb yt hyt (r (m + 1)) (r (m + 1)) (fun n => Yf n (m + 1)) (hr (m + 1)) (hr (m + 1))]
  exact isMiddleHomotopic_transport yb _ _ _ _ _ _ _ _ _ eq

theorem facts {H : Type} (C : Cx D c H) (m : ℕ) {A' : Type} [CommRing A'] (s' : bS D c →+* A') (θ : bT D c →+* A')
    (e : List (bT D c × A')) (r rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A')
    (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A') (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A')
    (hS : ArtinGalois.Fam.F8t_cl.IsFreeSummandComplex C m s' θ e r rD dD f g) {L : Type} [Field L] (yb : A' →+* L) (yt : bT D c →+* L)
    (hyt : yt = yb.comp θ) (h1 : rankAtPoint yt (fun n => C.rk n (m + 1)) = r (m + 1)) :
    (∀ t : bT D c, Gd (matrixFamilyAtPoint yt fun n => C.d n m) (matrixFamilyAtPoint yt fun n => C.d n (m + 1))
      (matrixFamilyAtPoint yt fun n => C.opT n (t.at n) (m + 1))) ∧
    (∀ s t : bT D c, IsMiddleHomotopic (matrixFamilyAtPoint yt fun n => C.d n m) (matrixFamilyAtPoint yt fun n => C.d n (m + 1))
      ((matrixFamilyAtPoint yt fun n => C.opT n (s.at n) (m + 1)) * (matrixFamilyAtPoint yt fun n => C.opT n (t.at n) (m + 1)))
      ((matrixFamilyAtPoint yt fun n => C.opT n (t.at n) (m + 1)) * (matrixFamilyAtPoint yt fun n => C.opT n (s.at n) (m + 1)))) ∧
    ((e.map fun p => (p.1, yb p.2)).map fun p => p.2 * yt p.1).sum = 1 ∧
    (matrixFamilyAtPoint yt fun n => C.d n (m + 1)) * tr yb (finCongr h1) (Equiv.refl _) (f (m + 1)) = 0 ∧
    tr yb (Equiv.refl _) (finCongr h1) (g (m + 1)) * (matrixFamilyAtPoint yt fun n => C.d n m) = 0 ∧
    tr yb (Equiv.refl _) (finCongr h1) (g (m + 1)) * tr yb (finCongr h1) (Equiv.refl _) (f (m + 1)) = 1 ∧
    IsMiddleHomotopic (matrixFamilyAtPoint yt fun n => C.d n m) (matrixFamilyAtPoint yt fun n => C.d n (m + 1))
      (tr yb (finCongr h1) (Equiv.refl _) (f (m + 1)) * tr yb (Equiv.refl _) (finCongr h1) (g (m + 1)))
      ((e.map fun p => (p.1, yb p.2)).map fun p => p.2 • matrixFamilyAtPoint yt (fun n => C.opT n (p.1.at n) (m + 1))).sum ∧
    IsMiddleHomotopic (matrixFamilyAtPoint yt fun n => C.d n m) (matrixFamilyAtPoint yt fun n => C.d n (m + 1))
      (((e.map fun p => (p.1, yb p.2)).map fun p => p.2 • matrixFamilyAtPoint yt (fun n => C.opT n (p.1.at n) (m + 1))).sum *
        ((e.map fun p => (p.1, yb p.2)).map fun p => p.2 • matrixFamilyAtPoint yt (fun n => C.opT n (p.1.at n) (m + 1))).sum)
      ((e.map fun p => (p.1, yb p.2)).map fun p => p.2 • matrixFamilyAtPoint yt (fun n => C.opT n (p.1.at n) (m + 1))).sum ∧
    (∀ t : bT D c, tr yb (Equiv.refl _) (finCongr h1) (g (m + 1)) * (matrixFamilyAtPoint yt fun n => C.opT n (t.at n) (m + 1)) *
      tr yb (finCongr h1) (Equiv.refl _) (f (m + 1)) = yt t • 1) := by
  obtain ⟨hX, hθ, hsum, -, hrD, hfch, hgch, hEE, hGF, hFG, hdDm, hGTF⟩ := hS
  have hr := hrk C s' θ r hX hθ yb yt hyt
  have mm := mmC C s' θ r hX hθ yb yt hyt
  have eT : ∀ t : bT D c, (matrixFamilyAtPoint yt fun n => C.opT n (t.at n) (m + 1)) =
      tr yb (finCongr h1) (finCongr h1) (matrixFamilyInAlgebra s' (r (m + 1)) (r (m + 1)) fun n => C.opT n (t.at n) (m + 1)) :=
    fun t => reading s' θ hθ yb yt hyt _ _ _ h1 h1
  have e0 : (matrixFamilyAtPoint yt fun n => C.d n m) =
      tr yb (finCongr h1) (finCongr (hr m)) (matrixFamilyInAlgebra s' (r m) (r (m + 1)) fun n => C.d n m) :=
    reading s' θ hθ yb yt hyt _ _ _ (hr m) h1
  have e1 : (matrixFamilyAtPoint yt fun n => C.d n (m + 1)) =
      tr yb (finCongr (hr (m + 1 + 1))) (finCongr h1) (matrixFamilyInAlgebra s' (r (m + 1)) (r (m + 1 + 1)) fun n => C.d n (m + 1)) :=
    reading s' θ hθ yb yt hyt _ _ _ h1 (hr (m + 1 + 1))
  have hE : tr yb (finCongr h1) (finCongr h1) (C.opE s' r e (m + 1)) =
      ((e.map fun p => (p.1, yb p.2)).map fun p => p.2 • matrixFamilyAtPoint yt (fun n => C.opT n (p.1.at n) (m + 1))).sum := by
    unfold Cx.opE
    rw [trL yb (finCongr h1) (fun t : bT D c => matrixFamilyInAlgebra s' (r (m + 1)) (r (m + 1)) fun n => C.opT n (t.at n) (m + 1)) e]
    simp only [← eT]
  have z0 : ∀ {k : ℕ} (M : Matrix (Fin (rD (m + 1))) (Fin (rD m)) A') (N : Matrix (Fin (rD m)) (Fin k) A'), M * N = 0 := by
    intro k M N
    have h0 : rD m = 0 := hrD m (Nat.lt_succ_self m)
    ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero (fun x _ => absurd x.2 (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    refine preserves_cycles_boundaries_of_comm (u0' := matrixFamilyAtPoint yt fun n => C.opT n (t.at n) m) (u2 := matrixFamilyAtPoint yt fun n => C.opT n (t.at n) (m + 1 + 1)) ?_ ?_
    · rw [← mm m (m + 1) (m + 1) (fun n => C.opT n (t.at n) (m + 1)) (fun n => C.d n m),
        ← mm m m (m + 1) (fun n => C.d n m) (fun n => C.opT n (t.at n) m)]
      congr 1; funext n; exact ((C.opT_isChain n (t.at n)) m).symm
    · rw [← mm (m + 1) (m + 1) (m + 1 + 1) (fun n => C.d n (m + 1)) (fun n => C.opT n (t.at n) (m + 1)),
        ← mm (m + 1) (m + 1 + 1) (m + 1 + 1) (fun n => C.opT n (t.at n) (m + 1 + 1)) (fun n => C.d n (m + 1))]
      congr 1; funext n; exact (C.opT_isChain n (t.at n)) (m + 1)
  · intro s t
    have a1 := isMiddleHomotopic_matrixAtPoint C m s' θ r hX hθ yb yt hyt (fun n => C.opT n ((s * t).at n))
      (fun n i => C.opT n (s.at n) i * C.opT n (t.at n) i) (fun n => C.opT_mul n (s.at n) (t.at n))
    have a2 := isMiddleHomotopic_matrixAtPoint C m s' θ r hX hθ yb yt hyt (fun n => C.opT n ((t * s).at n))
      (fun n i => C.opT n (t.at n) i * C.opT n (s.at n) i) (fun n => C.opT_mul n (t.at n) (s.at n))
    rw [mm (m + 1) (m + 1) (m + 1) (fun n => C.opT n (s.at n) (m + 1)) (fun n => C.opT n (t.at n) (m + 1))] at a1
    rw [mm (m + 1) (m + 1) (m + 1) (fun n => C.opT n (t.at n) (m + 1)) (fun n => C.opT n (s.at n) (m + 1)),
      mul_comm t s] at a2
    exact a1.symm.trans a2
  · subst hyt
    have key : ∀ l : List (bT D c × A'), ((l.map fun p => (p.1, yb p.2)).map fun p => p.2 * (yb.comp θ) p.1).sum =
        yb (l.map fun p => p.2 * θ p.1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons, map_add, map_mul, RingHom.comp_apply] at ih ⊢
        rw [ih]
    rw [key, hsum, map_one]
  · rw [e1, ← tr_mul, hfch (m + 1), hdDm, Matrix.mul_zero, tr_zero]
  · rw [e0, ← tr_mul, ← hgch m, z0, tr_zero]
  · rw [← tr_mul]
    obtain ⟨h, -, hh⟩ := hGF
    have e' : g (m + 1) * f (m + 1) - 1 = dD m * h m + h (m + 1) * dD (m + 1) := hh m
    rw [hdDm, Matrix.mul_zero, z0, add_zero, sub_eq_zero] at e'
    rw [e']; exact tr_one yb _
  · obtain ⟨h, -, hh⟩ := hFG
    rw [e0, e1, ← tr_mul, ← hE]
    exact isMiddleHomotopic_transport yb _ _ _ _ _ _ _ _ _ (hh m)
  · obtain ⟨h, -, hh⟩ := hEE
    rw [e0, e1, ← hE, ← tr_mul]
    exact isMiddleHomotopic_transport yb _ _ _ _ _ _ _ _ _ (hh m)
  · intro t
    rw [eT, ← tr_mul, ← tr_mul, hGTF t, tr_smul, tr_one, hyt, RingHom.comp_apply]

end ArtinGaloisProofs.FiniteLevelHomotopy
