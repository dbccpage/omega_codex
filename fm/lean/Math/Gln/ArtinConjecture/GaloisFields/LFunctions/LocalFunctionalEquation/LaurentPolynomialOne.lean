import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.a5_fac

def IsLaurentPolynomialInQPow (x : LocalCorrespondence.LF) (e : ℂ → ℂ) : Prop :=
  ∃ (p : Polynomial ℂ) (N : ℕ), ∀ s, e s * ((x.q : ℂ) ^ s) ^ N = p.eval ((x.q : ℂ) ^ s)

variable {x : LocalCorrespondence.LF}

theorem laurentPolynomial_zero : IsLaurentPolynomialInQPow x 0 := ⟨0, 0, fun s => by simp⟩

theorem laurentPolynomial_add {e1 e2 : ℂ → ℂ} (h1 : IsLaurentPolynomialInQPow x e1) (h2 : IsLaurentPolynomialInQPow x e2) : IsLaurentPolynomialInQPow x (e1 + e2) := by
  obtain ⟨p1, N1, h1⟩ := h1
  obtain ⟨p2, N2, h2⟩ := h2
  refine ⟨p1 * X ^ N2 + p2 * X ^ N1, N1 + N2, fun s => ?_⟩
  simp only [eval_add, eval_mul, eval_pow, eval_X, ← h1, ← h2, Pi.add_apply]
  ring

theorem laurentPolynomial_smul (a : ℂ) {e : ℂ → ℂ} (h : IsLaurentPolynomialInQPow x e) : IsLaurentPolynomialInQPow x (a • e) := by
  obtain ⟨p, N, h⟩ := h
  refine ⟨C a * p, N, fun s => ?_⟩
  rw [eval_mul, eval_C, ← h, Pi.smul_apply, smul_eq_mul]
  ring

theorem span_fst {I : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε : ℂ → ℂ}
    (h3 : ∀ Ψ ∈ I, ∃ e e', LocalCorrespondence.Quot x P Ψ.1 e ∧ LocalCorrespondence.Quot x Pd Ψ.2 e' ∧ ∀ s, e' (1 - s) = ε s * e s)
    {f : ℂ → ℂ} (hf : f ∈ Submodule.span ℂ (Prod.fst '' I)) :
    ∃ e e', IsLaurentPolynomialInQPow x e ∧ IsLaurentPolynomialInQPow x e' ∧ (∃ c : ℝ, ∀ s : ℂ, c < s.re → e s = f s * P s) ∧
      ∀ s, e' (1 - s) = ε s * e s := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨Ψ, hΨ, rfl⟩ := hg
    obtain ⟨e, e', he, he', h⟩ := h3 Ψ hΨ
    exact ⟨e, e', he.1, he'.1, he.2, h⟩
  | zero => exact ⟨0, 0, laurentPolynomial_zero, laurentPolynomial_zero, ⟨0, fun s _ => by simp⟩, fun s => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨e1, e1', a1, a1', ⟨c1, b1⟩, h1⟩ := hf
    obtain ⟨e2, e2', a2, a2', ⟨c2, b2⟩, h2⟩ := hg
    refine ⟨e1 + e2, e1' + e2', laurentPolynomial_add a1 a2, laurentPolynomial_add a1' a2', ⟨max c1 c2, fun s hs => ?_⟩, fun s => ?_⟩
    · simp only [Pi.add_apply]
      rw [b1 s (lt_of_le_of_lt (le_max_left _ _) hs), b2 s (lt_of_le_of_lt (le_max_right _ _) hs)]
      ring
    · simp only [Pi.add_apply]; rw [h1, h2]; ring
  | smul a f _ hf =>
    obtain ⟨e1, e1', a1, a1', ⟨c1, b1⟩, h1⟩ := hf
    refine ⟨a • e1, a • e1', laurentPolynomial_smul a a1, laurentPolynomial_smul a a1', ⟨c1, fun s hs => ?_⟩, fun s => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [b1 s hs]; ring
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [h1]; ring

theorem span_snd {I : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε : ℂ → ℂ}
    (h3 : ∀ Ψ ∈ I, ∃ e e', LocalCorrespondence.Quot x P Ψ.1 e ∧ LocalCorrespondence.Quot x Pd Ψ.2 e' ∧ ∀ s, e' (1 - s) = ε s * e s)
    {f : ℂ → ℂ} (hf : f ∈ Submodule.span ℂ (Prod.snd '' I)) :
    ∃ e e', IsLaurentPolynomialInQPow x e ∧ IsLaurentPolynomialInQPow x e' ∧ (∃ c : ℝ, ∀ s : ℂ, c < s.re → e' s = f s * Pd s) ∧
      ∀ s, e' (1 - s) = ε s * e s := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨Ψ, hΨ, rfl⟩ := hg
    obtain ⟨e, e', he, he', h⟩ := h3 Ψ hΨ
    exact ⟨e, e', he.1, he'.1, he'.2, h⟩
  | zero => exact ⟨0, 0, laurentPolynomial_zero, laurentPolynomial_zero, ⟨0, fun s _ => by simp⟩, fun s => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨e1, e1', a1, a1', ⟨c1, b1⟩, h1⟩ := hf
    obtain ⟨e2, e2', a2, a2', ⟨c2, b2⟩, h2⟩ := hg
    refine ⟨e1 + e2, e1' + e2', laurentPolynomial_add a1 a2, laurentPolynomial_add a1' a2', ⟨max c1 c2, fun s hs => ?_⟩, fun s => ?_⟩
    · simp only [Pi.add_apply]
      rw [b1 s (lt_of_le_of_lt (le_max_left _ _) hs), b2 s (lt_of_le_of_lt (le_max_right _ _) hs)]
      ring
    · simp only [Pi.add_apply]; rw [h1, h2]; ring
  | smul a f _ hf =>
    obtain ⟨e1, e1', a1, a1', ⟨c1, b1⟩, h1⟩ := hf
    refine ⟨a • e1, a • e1', laurentPolynomial_smul a a1, laurentPolynomial_smul a a1', ⟨c1, fun s hs => ?_⟩, fun s => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [b1 s hs]; ring
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [h1]; ring

theorem q_gt (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem residueCard_cast_ne_zero₁₂ : (x.q : ℂ) ≠ 0 := by exact_mod_cast (q_gt x).ne_bot

theorem residueCard_cpow_ne_zero₄ (s : ℂ) : (x.q : ℂ) ^ s ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => residueCard_cast_ne_zero₁₂ h.1

theorem eq_one {e : ℂ → ℂ} (he : IsLaurentPolynomialInQPow x e) (h : ∃ c : ℝ, ∀ s : ℂ, c < s.re → e s = 1) : ∀ s, e s = 1 := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨c, hc⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_gt c
  have hq := q_gt x
  have key : p = X ^ N := by
    apply Polynomial.eq_of_infinite_eval_eq
    let f : ℕ → ℂ := fun k => ((x.q ^ (k + M) : ℕ) : ℂ)
    refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
    · intro a b hab
      have := Nat.pow_right_injective hq (Nat.cast_injective hab)
      omega
    · intro k
      have hs : c < (((k + M : ℕ) : ℂ)).re := by
        rw [Complex.natCast_re]; push_cast
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have h1 := hp ((k + M : ℕ) : ℂ)
      rw [hc _ hs, one_mul, Complex.cpow_natCast] at h1
      simp only [Set.mem_ofPred_eq, eval_pow, eval_X, f]
      push_cast at h1 ⊢
      exact h1.symm
  intro s
  have h1 := hp s
  rw [key, eval_pow, eval_X] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ (residueCard_cpow_ne_zero₄ s)) (by rw [h1, one_mul])

end ArtinGaloisProofs.a5_fac
