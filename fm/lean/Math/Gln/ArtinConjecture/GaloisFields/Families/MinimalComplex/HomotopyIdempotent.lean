import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.EigenspaceDimensionSpreading
open ArtinGalois.Fam

section ChainHomotopic
variable {rk : ℕ → ℕ} {R : Type} [CommRing R] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}

theorem chainHomotopic_symm₂ {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') : ChainHomotopic d t' t := by
  obtain ⟨k, h0, hs⟩ := h
  refine ⟨fun i => -k i, ?_, fun i => ?_⟩
  · simp only [Matrix.neg_mul]; rw [← h0]; abel
  · simp only [Matrix.neg_mul, Matrix.mul_neg]
    rw [show -(d i * k i) + -(k (i + 1) * d (i + 1)) = -(d i * k i + k (i + 1) * d (i + 1)) by abel, ← hs i]
    abel

theorem chainHomotopic_trans₂ {a b e : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d a b) (h2 : ChainHomotopic d b e) :
    ChainHomotopic d a e := by
  obtain ⟨k, h0, hs⟩ := h1
  obtain ⟨k', h0', hs'⟩ := h2
  refine ⟨fun i => k i + k' i, ?_, fun i => ?_⟩
  · simp only [Matrix.add_mul]; rw [← h0, ← h0']; abel
  · simp only [Matrix.add_mul, Matrix.mul_add]
    calc a (i + 1) - e (i + 1) = (a (i + 1) - b (i + 1)) + (b (i + 1) - e (i + 1)) := by abel
      _ = _ := by rw [hs i, hs' i]; abel

theorem isChain_of_chainHomotopic (dd : ∀ i, d (i + 1) * d i = 0) {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (hc : IsChain d t') (h : ChainHomotopic d t t') : IsChain d t := by
  obtain ⟨k, h0, hs⟩ := h
  intro i
  have key : d i * (t i - t' i) = (t (i + 1) - t' (i + 1)) * d i := by
    cases i with
    | zero =>
      rw [h0, hs 0, Matrix.add_mul, Matrix.mul_assoc (k 1), dd 0, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    | succ j =>
      rw [hs j, hs (j + 1), Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, dd j, Matrix.zero_mul, zero_add,
        Matrix.mul_assoc (k (j + 2)), dd (j + 1), Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have e : d i * t i - t (i + 1) * d i =
      (d i * t' i - t' (i + 1) * d i) + (d i * (t i - t' i) - (t (i + 1) - t' (i + 1)) * d i) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hc i, key, sub_self, sub_self, add_zero] at e
  exact sub_eq_zero.mp e

theorem chainHomotopic_mul {a a' b b' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ha' : IsChain d a') (hb : IsChain d b)
    (h1 : ChainHomotopic d a a') (h2 : ChainHomotopic d b b') : ChainHomotopic d (fun i => a i * b i) (fun i => a' i * b' i) := by
  obtain ⟨k, h0, hs⟩ := h1
  obtain ⟨k', h0', hs'⟩ := h2
  refine ⟨fun i => k i * b (i + 1) + a' i * k' i, ?_, fun i => ?_⟩
  · have e : a 0 * b 0 - a' 0 * b' 0 = (a 0 - a' 0) * b 0 + a' 0 * (b 0 - b' 0) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    show a 0 * b 0 - a' 0 * b' 0 = (k 0 * b (0 + 1) + a' 0 * k' 0) * d 0
    rw [e, h0, h0', Matrix.add_mul, Matrix.mul_assoc (k 0), Matrix.mul_assoc (k 0), hb 0, Matrix.mul_assoc]
  · have e : a (i + 1) * b (i + 1) - a' (i + 1) * b' (i + 1) =
        (a (i + 1) - a' (i + 1)) * b (i + 1) + a' (i + 1) * (b (i + 1) - b' (i + 1)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    show a (i + 1) * b (i + 1) - a' (i + 1) * b' (i + 1) =
      d i * (k i * b (i + 1) + a' i * k' i) + (k (i + 1) * b (i + 1 + 1) + a' (i + 1) * k' (i + 1)) * d (i + 1)
    rw [e, hs i, hs' i]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hb (i + 1), ← Matrix.mul_assoc (a' (i + 1)) (d i), ← ha' i]
    simp only [Matrix.mul_assoc]
    abel

theorem chainHomotopic_mul_self_of_idempotent (dd : ∀ i, d (i + 1) * d i = 0) {Ep E : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (hc : IsChain d Ep) (hi : ∀ i, Ep i * Ep i = Ep i) (h : ChainHomotopic d Ep E) :
    ChainHomotopic d (fun i => E i * E i) E := by
  have hE : IsChain d E := isChain_of_chainHomotopic dd hc (chainHomotopic_symm₂ h)
  have h2 := chainHomotopic_mul hc hE (chainHomotopic_symm₂ h) (chainHomotopic_symm₂ h)
  simp only [hi] at h2
  exact chainHomotopic_trans₂ h2 h

end ChainHomotopic
end ArtinGaloisProofs.EigenspaceDimensionSpreading
