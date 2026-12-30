import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms

open Matrix
open scoped Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegralHermiteReduction

def K {n : ℕ} (i : ℕ) (τ : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  τ.det = 1 ∧ ∀ a c : Fin n, c.val < i → τ a c = (1 : Matrix (Fin n) (Fin n) ℤ) a c

theorem K_one {n : ℕ} (i : ℕ) : K i (1 : Matrix (Fin n) (Fin n) ℤ) := ⟨det_one, fun _ _ _ => rfl⟩

theorem K_mul {n : ℕ} {i : ℕ} {s t : Matrix (Fin n) (Fin n) ℤ} (hs : K i s) (ht : K i t) : K i (s * t) := by
  refine ⟨by rw [det_mul, hs.1, ht.1, one_mul], fun a c hc => ?_⟩
  rw [mul_apply, ← hs.2 a c hc]
  simp [ht.2 _ c hc, one_apply]

theorem admissible_transvection_of_le {n : ℕ} {i : ℕ} (a b : Fin n) (hab : a ≠ b) (hb : i ≤ b.val) (c : ℤ) : K i (transvection a b c) := by
  refine ⟨det_transvection_of_ne a b hab c, fun r s hs => ?_⟩
  have : b ≠ s := fun h => by subst h; omega
  simp [transvection, this]

theorem transvection_mulVec_apply₂ {n : ℕ} (a b : Fin n) (c : ℤ) (y : Fin n → ℤ) (k : Fin n) :
    (transvection a b c *ᵥ y) k = y k + if k = a then c * y b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, single_mulVec, Pi.add_apply, Function.update_apply]
  rfl

def mu {n : ℕ} (i : ℕ) (y : Fin n → ℤ) : ℕ := ∑ a, if i ≤ a.val then (y a).natAbs else 0

theorem step {n : ℕ} (i : ℕ) (y : Fin n → ℤ) (a b : Fin n) (hab : a ≠ b) (ha : i ≤ a.val) (hb0 : y b ≠ 0)
    (hle : (y b).natAbs ≤ (y a).natAbs) : ∃ c, mu i (transvection a b c *ᵥ y) < mu i y := by
  have h1 : ∃ c : ℤ, (y a + c * y b).natAbs < (y a).natAbs := by
    rcases lt_or_gt_of_ne hb0 with h | h <;> rcases le_total 0 (y a) with h' | h'
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
    · exact ⟨-1, by omega⟩
    · exact ⟨1, by omega⟩
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, Finset.sum_lt_sum (fun k _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩⟩
  · rw [transvection_mulVec_apply₂]
    by_cases hk : k = a
    · subst hk
      simp only [if_true]
      split_ifs
      exact hc.le
    · simp [hk]
  · rw [transvection_mulVec_apply₂]
    simpa [ha] using hc

theorem red {n : ℕ} (i : Fin n) : ∀ (m : ℕ) (y : Fin n → ℤ), mu i.val y = m →
    ∃ τ, K i.val τ ∧ ∀ a, i < a → (τ *ᵥ y) a = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro y hy
  have go : ∀ a b : Fin n, a ≠ b → i ≤ a → i ≤ b → y b ≠ 0 → (y b).natAbs ≤ (y a).natAbs →
      ∃ τ, K i.val τ ∧ ∀ a, i < a → (τ *ᵥ y) a = 0 := by
    intro a b hab ha hb hb0 hle
    obtain ⟨c, hc⟩ := step i.val y a b hab ha hb0 hle
    obtain ⟨τ, hτ, h0⟩ := ih _ (hy ▸ hc) _ rfl
    exact ⟨τ * transvection a b c, K_mul hτ (admissible_transvection_of_le a b hab hb c), fun k hk => by
      rw [← mulVec_mulVec]; exact h0 k hk⟩
  by_cases h : ∃ a b : Fin n, a ≠ b ∧ i ≤ a ∧ i ≤ b ∧ y a ≠ 0 ∧ y b ≠ 0
  · obtain ⟨a, b, hab, ha, hb, ha0, hb0⟩ := h
    rcases le_total (y b).natAbs (y a).natAbs with hle | hle
    · exact go a b hab ha hb hb0 hle
    · exact go b a hab.symm hb ha ha0 hle
  · push Not at h
    by_cases h2 : ∃ a, i < a ∧ y a ≠ 0
    · obtain ⟨a, hia, ha0⟩ := h2
      have hi0 : y i = 0 := h a i hia.ne' hia.le le_rfl ha0
      refine ⟨transvection a i (-1) * transvection i a 1,
        K_mul (admissible_transvection_of_le a i hia.ne' le_rfl _) (admissible_transvection_of_le i a hia.ne hia.le _), fun k hk => ?_⟩
      rw [← mulVec_mulVec, transvection_mulVec_apply₂, transvection_mulVec_apply₂, transvection_mulVec_apply₂]
      by_cases hka : k = a
      · subst hka
        simp [hk.ne', hi0]
      · have hk0 : y k = 0 := h a k (Ne.symm hka) hia.le hk.le ha0
        simp [hka, hk.ne', hk0]
    · push Not at h2
      exact ⟨1, K_one _, fun a ha => by rw [one_mulVec]; exact h2 a ha⟩

end GeneralLinearForms.Proofs₂.IntegralHermiteReduction
