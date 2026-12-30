import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open Matrix Finset

variable {k : Type} [Field k] {n : ℕ}

theorem sylvester (e : ℕ) (U Y : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (hU : ∀ i l : Fin (n + 1), l < i → U i l = 0)
    (hd : ∀ i l : Fin (n + 1), i.1 ≤ e → e < l.1 → U i i ≠ U l l)
    (hY : ∀ i l : Fin (n + 1), ¬ (i.1 ≤ e ∧ e < l.1) → Y i l = 0) (h : U * Y = Y * U) : Y = 0 := by
  have key : ∀ N, ∀ i l : Fin (n + 1), (e - i.1) + (l.1 - (e + 1)) = N → Y i l = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro i l hN
    by_cases hil : i.1 ≤ e ∧ e < l.1
    swap; · exact hY i l hil
    have h1 := congrFun (congrFun h i) l
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single i (fun m _ hm => ?_) (by simp),
      sum_eq_single l (fun m _ hm => ?_) (by simp)] at h1
    · have : (U i i - U l l) * Y i l = 0 := by rw [sub_mul, h1, mul_comm]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hd i l hil.1 hil.2))
    · rcases lt_or_gt_of_ne hm with hm | hm
      · by_cases he : m.1 ≤ e
        · rw [hY i m (by omega)]; ring
        · rw [ih ((e - i.1) + (m.1 - (e + 1))) (by rw [← hN]; simp only [Fin.lt_def] at hm; omega) i m rfl]; ring
      · rw [hU m l hm]; ring
    · rcases lt_or_gt_of_ne hm with hm | hm
      · rw [hU i m hm]; ring
      · by_cases he : m.1 ≤ e
        · rw [ih ((e - m.1) + (l.1 - (e + 1))) (by rw [← hN]; simp only [Fin.lt_def] at hm; omega) m l rfl]; ring
        · rw [hY m l (by omega)]; ring
  ext i l
  exact key _ i l rfl

theorem single_mem_of_stable (c : Fin (n + 1) → Fin (n + 1) → k) (W : Submodule k (Matrix (Fin (n + 1)) (Fin (n + 1)) k))
    (hW : ∀ Y ∈ W, (of fun i l => c i l * Y i l) ∈ W) (S : Finset (Fin (n + 1) × Fin (n + 1)))
    (hc : ∀ p ∈ S, ∀ q ∈ S, c p.1 p.2 = c q.1 q.2 → p = q) :
    ∀ (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) k), Y ∈ W → (∀ i l, (i, l) ∉ S → Y i l = 0) →
      ∀ i l, (i, l) ∈ S → Y i l ≠ 0 → Matrix.single i l 1 ∈ W := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro Y hYW hYS i l hS hne
  by_cases hex : ∃ p ∈ S, p ≠ (i, l)
  · obtain ⟨p, hp, hpne⟩ := hex
    let Y' := (of fun a b => c a b * Y a b) - c p.1 p.2 • Y
    have hY'W : Y' ∈ W := W.sub_mem (hW Y hYW) (W.smul_mem _ hYW)
    refine ih (S.erase p) (erase_ssubset hp) (fun q hq r hr => hc q (mem_of_mem_erase hq) r (mem_of_mem_erase hr))
      Y' hY'W (fun a b hab => ?_) i l (mem_erase.2 ⟨hpne.symm, hS⟩) ?_
    · simp only [Y', Matrix.sub_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hq : (a, b) = p
      · subst hq; ring
      · rw [hYS a b (fun h => hab (mem_erase.2 ⟨hq, h⟩))]; ring
    · simp only [Y', Matrix.sub_apply, of_apply, Matrix.smul_apply, smul_eq_mul, ← sub_mul]
      refine mul_ne_zero (sub_ne_zero.2 fun h => hpne ?_) hne
      exact (hc _ hS _ hp h).symm
  · push Not at hex
    have : Y = Y i l • Matrix.single i l 1 := by
      ext a b
      by_cases hab : (a, b) = (i, l)
      · simp only [Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab; simp
      · rw [hYS a b (fun h => hab (hex _ h))]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        split_ifs with h1
        · exact absurd (Prod.ext h1.1.symm h1.2.symm) hab
        · ring
    have h2 : (Y i l)⁻¹ • Y = Matrix.single i l 1 :=
      (congrArg _ this).trans (by rw [smul_smul, inv_mul_cancel₀ hne, one_smul])
    rw [← h2]; exact W.smul_mem _ hYW

theorem eventually_ne (a b u v : k) (ha : a ≠ 0) (hu0 : u ≠ 0) (h : ∀ r : ℕ, 0 < r → u ^ r ≠ v ^ r) :
    ∃ M : ℕ, ∀ m, M ≤ m → a * u ^ m ≠ b * v ^ m := by
  by_cases hex : ∃ m, a * u ^ m = b * v ^ m
  · obtain ⟨m1, hm1⟩ := hex
    refine ⟨m1 + 1, fun m hm heq => h (m - m1) (by omega) ?_⟩
    have hu : u ^ m = u ^ m1 * u ^ (m - m1) := by rw [← pow_add]; congr 1; omega
    have hv : v ^ m = v ^ m1 * v ^ (m - m1) := by rw [← pow_add]; congr 1; omega
    rw [hu, hv, ← mul_assoc, ← mul_assoc, hm1] at heq
    have hb : b * v ^ m1 ≠ 0 := by rw [← hm1]; exact mul_ne_zero ha (pow_ne_zero _ hu0)
    exact mul_left_cancel₀ hb heq
  · push Not at hex
    exact ⟨0, fun m _ => hex m⟩

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
