import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open Matrix
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam

variable {rk : ℕ → ℕ} {R : Type} [CommRing R] (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)

theorem chainHomotopic_refl₂ (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : ChainHomotopic d t t :=
  ⟨fun _ => 0, by simp, fun i => by simp⟩

theorem chainHomotopic_of_eq {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : t = t') : ChainHomotopic d t t' := h ▸ chainHomotopic_refl₂ d t

theorem chainHomotopic_comm_imp {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d t t') : ChainHomotopic d t' t := by
  obtain ⟨h, h0, hs⟩ := h
  refine ⟨fun i => -h i, ?_, fun i => ?_⟩
  · rw [← neg_sub, h0]; simp [Matrix.neg_mul]
  · rw [← neg_sub, hs i]; simp [Matrix.neg_mul, Matrix.mul_neg]; abel

theorem chainHomotopic_of_homotopic_of_homotopic {t t' t'' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d t t') (h2 : ChainHomotopic d t' t'') :
    ChainHomotopic d t t'' := by
  obtain ⟨h, h0, hs⟩ := h1
  obtain ⟨k, k0, ks⟩ := h2
  refine ⟨fun i => h i + k i, ?_, fun i => ?_⟩
  · have : t 0 - t'' 0 = (t 0 - t' 0) + (t' 0 - t'' 0) := by abel
    rw [this, h0, k0, Matrix.add_mul]
  · have : t (i+1) - t'' (i+1) = (t (i+1) - t' (i+1)) + (t' (i+1) - t'' (i+1)) := by abel
    rw [this, hs i, ks i, Matrix.mul_add, Matrix.add_mul]; abel

theorem chainHomotopic_add {t t' u u' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d t t') (h2 : ChainHomotopic d u u') :
    ChainHomotopic d (fun i => t i + u i) (fun i => t' i + u' i) := by
  obtain ⟨h, h0, hs⟩ := h1
  obtain ⟨k, k0, ks⟩ := h2
  refine ⟨fun i => h i + k i, ?_, fun i => ?_⟩
  · have : t 0 + u 0 - (t' 0 + u' 0) = (t 0 - t' 0) + (u 0 - u' 0) := by abel
    simp only; rw [this, h0, k0, Matrix.add_mul]
  · have : t (i+1) + u (i+1) - (t' (i+1) + u' (i+1)) = (t (i+1) - t' (i+1)) + (u (i+1) - u' (i+1)) := by abel
    simp only; rw [this, hs i, ks i, Matrix.mul_add, Matrix.add_mul]; abel

theorem chainHomotopic_smul (a : R) {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h1 : ChainHomotopic d t t') :
    ChainHomotopic d (fun i => a • t i) (fun i => a • t' i) := by
  obtain ⟨h, h0, hs⟩ := h1
  refine ⟨fun i => a • h i, ?_, fun i => ?_⟩
  · simp only; rw [← smul_sub, h0, Matrix.smul_mul]
  · simp only; rw [← smul_sub, hs i, smul_add, Matrix.smul_mul, Matrix.mul_smul]

theorem chainHomotopic_mul_left {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R)
    (hu : IsChain d u) (h1 : ChainHomotopic d t t') : ChainHomotopic d (fun i => u i * t i) (fun i => u i * t' i) := by
  obtain ⟨h, h0, hs⟩ := h1
  refine ⟨fun i => u i * h i, ?_, fun i => ?_⟩
  · simp only; rw [← Matrix.mul_sub, h0, Matrix.mul_assoc]
  · simp only; rw [← Matrix.mul_sub, hs i, Matrix.mul_add, ← Matrix.mul_assoc, ← hu i, Matrix.mul_assoc, Matrix.mul_assoc]

theorem chainHomotopic_mul_right {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R)
    (hu : IsChain d u) (h1 : ChainHomotopic d t t') : ChainHomotopic d (fun i => t i * u i) (fun i => t' i * u i) := by
  obtain ⟨h, h0, hs⟩ := h1
  refine ⟨fun i => h i * u (i + 1), ?_, fun i => ?_⟩
  · simp only; rw [← Matrix.sub_mul, h0, Matrix.mul_assoc, Matrix.mul_assoc, hu 0]
  · simp only; rw [← Matrix.sub_mul, hs i, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hu (i+1)]

theorem chainHomotopic_mul_of_isChain {t t' u u' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (hu' : IsChain d u')
    (h1 : ChainHomotopic d t t') (h2 : ChainHomotopic d u u') : ChainHomotopic d (fun i => t i * u i) (fun i => t' i * u' i) :=
  chainHomotopic_of_homotopic_of_homotopic d (chainHomotopic_mul_left d t ht h2) (chainHomotopic_mul_right d u' hu' h1)

theorem chain_add {t u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (hu : IsChain d u) :
    IsChain d (fun i => t i + u i) := fun i => by simp only [Matrix.mul_add, Matrix.add_mul, ht i, hu i]

theorem chain_mul {t u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (hu : IsChain d u) :
    IsChain d (fun i => t i * u i) := fun i => by
  simp only; rw [← Matrix.mul_assoc, ht i, Matrix.mul_assoc, hu i, Matrix.mul_assoc]

theorem chain_smul (a : R) {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) :
    IsChain d (fun i => a • t i) := fun i => by simp only [Matrix.mul_smul, Matrix.smul_mul, ht i]

theorem chain_one : IsChain d (fun i => (1 : Matrix (Fin (rk i)) (Fin (rk i)) R)) := fun i => by simp

theorem chain_zero : IsChain d (fun i => (0 : Matrix (Fin (rk i)) (Fin (rk i)) R)) := fun i => by simp

theorem chain_pow {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (k : ℕ) :
    IsChain d (fun i => t i ^ k) := by
  induction k with
  | zero => simpa using chain_one d
  | succ k ih => simpa [pow_succ] using chain_mul d ih ht

theorem chain_aeval {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (p : Polynomial R) :
    IsChain d (fun i => Polynomial.aeval (t i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using chain_add d hp hq
  | monomial k a =>
    simpa [Polynomial.aeval_monomial, Algebra.smul_def] using chain_smul d a (chain_pow d ht k)

theorem comm_pow {t u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (hu : IsChain d u)
    (h : ChainHomotopic d (fun i => t i * u i) (fun i => u i * t i)) (k : ℕ) :
    ChainHomotopic d (fun i => t i ^ k * u i) (fun i => u i * t i ^ k) := by
  induction k with
  | zero => simpa using chainHomotopic_refl₂ d u
  | succ k ih =>
    have e1 : (fun i => t i ^ (k + 1) * u i) = (fun i => t i * (t i ^ k * u i)) := by
      funext i; rw [pow_succ', Matrix.mul_assoc]
    have e2 : (fun i => u i * t i ^ (k + 1)) = (fun i => (u i * t i) * t i ^ k) := by
      funext i; rw [pow_succ', Matrix.mul_assoc]
    rw [e1, e2]
    refine chainHomotopic_of_homotopic_of_homotopic d (chainHomotopic_mul_left d t ht ih) ?_
    have e3 : (fun i => t i * (u i * t i ^ k)) = (fun i => (t i * u i) * t i ^ k) := by
      funext i; rw [Matrix.mul_assoc]
    rw [e3]; exact chainHomotopic_mul_right d _ (chain_pow d ht k) h

theorem comm_aeval {t u : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (ht : IsChain d t) (hu : IsChain d u)
    (h : ChainHomotopic d (fun i => t i * u i) (fun i => u i * t i)) (p : Polynomial R) :
    ChainHomotopic d (fun i => Polynomial.aeval (t i) p * u i) (fun i => u i * Polynomial.aeval (t i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Matrix.add_mul, Matrix.mul_add] using chainHomotopic_add d hp hq
  | monomial k a =>
    have e1 : (fun i => Polynomial.aeval (t i) (Polynomial.monomial k a) * u i) = (fun i => a • (t i ^ k * u i)) := by
      funext i; rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.smul_mul]
    have e2 : (fun i => u i * Polynomial.aeval (t i) (Polynomial.monomial k a)) = (fun i => a • (u i * t i ^ k)) := by
      funext i; rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.mul_smul]
    rw [e1, e2]; exact chainHomotopic_smul d a (comm_pow d ht hu h k)

end ArtinGaloisProofs.IdempotentChainMapExistence
