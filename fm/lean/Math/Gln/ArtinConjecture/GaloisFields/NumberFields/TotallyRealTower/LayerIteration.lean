import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.LayerStep

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

def IsStepTower (p : ℕ) (T T' : Finset ℕ) (Fs t : Fld) (m : ℕ) (u : ℕ → Fld) : Prop :=
  u 0 = t ∧ ∀ i < m, Step p T T' (Fs ⊔ u i) (u i) (u (i + 1))

lemma tw_facts {p : ℕ} {T T' : Finset ℕ} {Fs t : Fld} {m : ℕ} {u : ℕ → Fld} (h : IsStepTower p T T' Fs t m u)
    (ht : FiniteDimensional ℚ t) (htr : TotReal t) :
    ∀ j ≤ m, FiniteDimensional ℚ (u j) ∧ TotReal (u j) ∧ Gal (u j) ≤ Gal t := by
  intro j
  induction j with
  | zero => intro _; rw [h.1]; exact ⟨ht, htr, le_rfl⟩
  | succ j ih =>
    intro hj
    have hs := h.2 j (by omega)
    obtain ⟨-, -, hle⟩ := ih (by omega)
    refine ⟨hs.1.2.1, hs.1.2.2.2.1, le_trans (fun g hg => CharactersWithLocalConditions.mem_Gal.2 fun x hx => CharactersWithLocalConditions.mem_Gal.1 hg x
      (hs.1.1 hx)) hle⟩

lemma tw_concat {p : ℕ} {T T' : Finset ℕ} {Fs t : Fld} {m m' : ℕ} {u u' : ℕ → Fld} (h : IsStepTower p T T' Fs t m u)
    (h' : IsStepTower p T T' Fs (u m) m' u') :
    ∃ U : ℕ → Fld, IsStepTower p T T' Fs t (m + m') U ∧ U (m + m') = u' m' := by
  have hU : ∀ i, m ≤ i → (if i ≤ m then u i else u' (i - m)) = u' (i - m) := fun i hi => by
    split_ifs with h1
    · have : i = m := by omega
      subst this; rw [Nat.sub_self, h'.1]
    · rfl
  refine ⟨fun i => if i ≤ m then u i else u' (i - m), ⟨by simp [h.1], fun i hi => ?_⟩, ?_⟩
  · by_cases him : i < m
    · simp only [show i ≤ m by omega, show i + 1 ≤ m by omega, if_true]
      exact h.2 i him
    · show Step p T T' (Fs ⊔ (if i ≤ m then u i else u' (i - m))) (if i ≤ m then u i else u' (i - m))
        (if i + 1 ≤ m then u (i + 1) else u' (i + 1 - m))
      rw [hU i (by omega), hU (i + 1) (by omega), show i + 1 - m = i - m + 1 by omega]
      exact h'.2 (i - m) (by omega)
  · show (if m + m' ≤ m then u (m + m') else u' (m + m' - m)) = u' m'
    rw [hU _ (by omega)]; congr 1; omega

theorem layer_iter (hB : LemmaB1_1) (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld) (hT : ∀ l ∈ T, l.Prime)
    (hFs : FiniteDimensional ℚ Fs) (F0 : Fld) (Q0 : Finset ℕ) (hQ0 : ∀ q ∈ Q0, q.Prime) (hQT : ∀ q ∈ Q0, q ∉ T)
    (A B : Subgroup AbsGaloisRat) (E : Fld) (hE : FiniteDimensional ℚ E) (hEB : Gal E ≤ B)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ B)
    (hBn : ∀ τ ∈ Gal F0, ∀ g, g ∈ B ↔ τ⁻¹ * g * τ ∈ B) :
    ∀ n : ℕ, n ≠ 0 → ∀ t : Fld, FiniteDimensional ℚ t → TotReal t → Gal t ≤ Gal F0 → Inv Q0 A B t n →
      ∃ m u, IsStepTower p T T' Fs t m u ∧ Inv Q0 A B (u m) 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn t ht htr htF hinv
    by_cases h1 : n = 1
    · subst h1; exact ⟨0, fun _ => t, ⟨rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩, hinv⟩
    obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨t', hstep, hinv'⟩ := step_layer hB p T T' Fs hT hFs F0 Q0 hQ0 hQT A B E hE hEB hcomm hBn t ht htr htF
      n hn hinv l hl hln
    have hlt : n / l < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hl.one_lt
    have hne : n / l ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hln) hl.pos).ne'
    have htt' : Gal t' ≤ Gal t := fun g hg => CharactersWithLocalConditions.mem_Gal.2 fun x hx => CharactersWithLocalConditions.mem_Gal.1 hg x (hstep.1.1 hx)
    obtain ⟨m', u', hu', hfin⟩ := ih (n / l) hlt hne t' hstep.1.2.1 hstep.1.2.2.2.1 (htt'.trans htF) hinv'
    let u : ℕ → Fld := fun i => if i = 0 then t else t'
    have hu : IsStepTower p T T' Fs t 1 u := ⟨rfl, fun i hi => by
      have : i = 0 := by omega
      subst this; exact hstep⟩
    obtain ⟨U, hc, htop⟩ := tw_concat hu (show IsStepTower p T T' Fs (u 1) m' u' from hu')
    exact ⟨1 + m', U, hc, by rw [htop]; exact hfin⟩

end ArtinGaloisProofs.b1_b21
