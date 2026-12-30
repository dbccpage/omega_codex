import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.KernelIndex

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

def Inv (Q0 : Finset ℕ) (A B : Subgroup AbsGaloisRat) (t : Fld) (n : ℕ) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (∃ q0 ∈ Q0, (q0 : Zb) ∈ P) → DecompositionGroupAt P ⊓ Gal t ≤ A ∧ B.relIndex (DecompositionGroupAt P ⊓ Gal t) ∣ n

theorem step_layer (hB : LemmaB1_1) (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld) (hT : ∀ l ∈ T, l.Prime)
    (hFs : FiniteDimensional ℚ Fs) (F0 : Fld) (Q0 : Finset ℕ) (hQ0 : ∀ q ∈ Q0, q.Prime) (hQT : ∀ q ∈ Q0, q ∉ T)
    (A B : Subgroup AbsGaloisRat) (E : Fld) (hE : FiniteDimensional ℚ E) (hEB : Gal E ≤ B)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ B)
    (hBn : ∀ τ ∈ Gal F0, ∀ g, g ∈ B ↔ τ⁻¹ * g * τ ∈ B) (t : Fld) (ht : FiniteDimensional ℚ t) (htr : TotReal t)
    (htF : Gal t ≤ Gal F0) (n : ℕ) (hn : n ≠ 0) (hinv : Inv Q0 A B t n) (l : ℕ) (hl : l.Prime) (hln : l ∣ n) :
    ∃ t', Step p T T' (Fs ⊔ t) t t' ∧ Inv Q0 A B t' (n / l) := by
  obtain ⟨R, hR, hRd, hRall⟩ := exists_reps t Q0 hQ0
  have hRinv : ∀ w ∈ R, DecompositionGroupAt w ⊓ Gal t ≤ A ∧ B.relIndex (DecompositionGroupAt w ⊓ Gal t) ∣ n := fun w hw =>
    hinv w (hR w hw).1 (hR w hw).2
  have hex : ∀ w : Ideal Zb, ∃ χ : AbsGaloisRat → ZMod l,
      (∀ a ∈ DecompositionGroupAt w ⊓ Gal t, ∀ b ∈ DecompositionGroupAt w ⊓ Gal t, χ (a * b) = χ a + χ b) ∧
      (∀ g ∈ DecompositionGroupAt w ⊓ Gal t, g ∈ B → χ g = 0) ∧
      (w ∈ R → l ∣ B.relIndex (DecompositionGroupAt w ⊓ Gal t) → ∃ g ∈ DecompositionGroupAt w ⊓ Gal t, χ g ≠ 0) ∧
      (¬ l ∣ B.relIndex (DecompositionGroupAt w ⊓ Gal t) → ∀ g ∈ DecompositionGroupAt w ⊓ Gal t, χ g = 0) := by
    intro w
    by_cases hw : w ∈ R ∧ l ∣ B.relIndex (DecompositionGroupAt w ⊓ Gal t)
    · have hA := (hRinv w hw.1).1
      have hne : B.relIndex (DecompositionGroupAt w ⊓ Gal t) ≠ 0 := fun h0 => hn (Nat.eq_zero_of_zero_dvd (h0 ▸ (hRinv w hw.1).2))
      obtain ⟨χ, h1, h2, h3⟩ := exists_char (DecompositionGroupAt w ⊓ Gal t) B (fun a ha b hb => hcomm a (hA ha) b (hA hb)) l hl
        hne hw.2
      exact ⟨χ, h1, h2, fun _ _ => h3, fun h => (h hw.2).elim⟩
    · refine ⟨0, fun _ _ _ _ => by simp, fun _ _ _ => rfl, fun h1 h2 => (hw ⟨h1, h2⟩).elim, fun _ _ _ => rfl⟩
  choose χ hχ using hex
  have hLoc : ∀ w ∈ R, LocChar l t w (χ w) := fun w _ => ⟨(hχ w).1, E, hE, fun a ha h hh => by
    rw [(hχ w).1 a ha h hh.1, (hχ w).2.1 h hh.1 (hEB hh.2), add_zero]⟩
  have hRT : ∀ P ∈ R, P.IsMaximal ∧ ∀ l' ∈ T, (l' : Zb) ∉ P := fun P hP => ⟨(hR P hP).1, fun l' hl' hl'P => by
    obtain ⟨q0, hq0, hq0P⟩ := (hR P hP).2
    have := CharactersWithLocalConditions.prime_unique (hR P hP).1.ne_top (hQ0 q0 hq0) (hT l' hl') hq0P hl'P
    exact hQT q0 hq0 (this ▸ hl')⟩
  obtain ⟨t', ψ, hstep, -, -, hker, hloc⟩ := exists_additive_character_ker_eq_gal_local hB p T T' Fs hT hFs t ht htr R hRT hRd l hl χ hLoc
  refine ⟨t', hstep, fun P hP hQ => ?_⟩
  have htt' : Gal t' ≤ Gal t := fun g hg => CharactersWithLocalConditions.mem_Gal.2 fun x hx => CharactersWithLocalConditions.mem_Gal.1 hg x (hstep.1.1 hx)
  have hnorm := hstep.1.2.2.2.2.2.1
  obtain ⟨w, hwR, hs⟩ := hRall P hP hQ
  have := (hR w hwR).1
  obtain ⟨τ, hτ, e⟩ := CharactersWithLocalConditions.trans_primes t w P hs.symm
  have memD' : ∀ g, g ∈ DecompositionGroupAt w ⊓ Gal t' ↔ g ∈ DecompositionGroupAt w ⊓ Gal t ∧ χ w g = 0 := fun g => by
    constructor
    · intro hg
      have hgt : g ∈ DecompositionGroupAt w ⊓ Gal t := ⟨hg.1, htt' hg.2⟩
      exact ⟨hgt, by rw [← hloc w hwR g hgt]; exact (hker g hgt.2).2 hg.2⟩
    · rintro ⟨hg, h0⟩
      exact ⟨hg.1, (hker g hg.2).1 (by rw [hloc w hwR g hg]; exact h0)⟩
  have hBτ := hBn τ (htF hτ)
  have monoidHom_eq_of_eq_conj : ∀ g, g ∈ DecompositionGroupAt P ⊓ Gal t' ↔ τ⁻¹ * g * τ ∈ DecompositionGroupAt w ⊓ Gal t' := fun g => by
    rw [Subgroup.mem_inf, Subgroup.mem_inf, e, dec_conj, gal_conj hnorm hτ]
  have hkP : B.relIndex (DecompositionGroupAt P ⊓ Gal t') = B.relIndex (DecompositionGroupAt w ⊓ Gal t') :=
    relIndex_conj B _ _ τ hBτ monoidHom_eq_of_eq_conj
  refine ⟨fun g hg => (hinv P hP hQ).1 ⟨hg.1, htt' hg.2⟩, ?_⟩
  rw [hkP]
  have hk := (hRinv w hwR).2
  by_cases hlk : l ∣ B.relIndex (DecompositionGroupAt w ⊓ Gal t)
  · have idx := index_ker_char hl (χ w) (hχ w).1 ((hχ w).2.2.1 hwR hlk) _ memD'
    have hle1 : B ⊓ (DecompositionGroupAt w ⊓ Gal t) ≤ DecompositionGroupAt w ⊓ Gal t' := fun g hg =>
      (memD' g).2 ⟨hg.2, (hχ w).2.1 g hg.2 hg.1⟩
    have hle2 : DecompositionGroupAt w ⊓ Gal t' ≤ DecompositionGroupAt w ⊓ Gal t := fun g hg => ((memD' g).1 hg).1
    have chain := Subgroup.relIndex_mul_relIndex _ _ _ hle1 hle2
    rw [Subgroup.inf_relIndex_right, idx] at chain
    have e2 : (B ⊓ (DecompositionGroupAt w ⊓ Gal t)).relIndex (DecompositionGroupAt w ⊓ Gal t') = B.relIndex (DecompositionGroupAt w ⊓ Gal t') := by
      rw [← Subgroup.inf_relIndex_right, inf_assoc, inf_eq_right.2 hle2, Subgroup.inf_relIndex_right]
    rw [e2] at chain
    obtain ⟨c, hc⟩ := hk
    refine ⟨c, ?_⟩
    rw [hc, ← chain, mul_right_comm, Nat.mul_div_cancel _ hl.pos]
  · have hsame : DecompositionGroupAt w ⊓ Gal t' = DecompositionGroupAt w ⊓ Gal t := by
      ext g
      rw [memD']
      exact ⟨fun h => h.1, fun h => ⟨h, (hχ w).2.2.2 hlk g h⟩⟩
    rw [hsame]
    have hcop : Nat.Coprime (B.relIndex (DecompositionGroupAt w ⊓ Gal t)) l :=
      ((Nat.Prime.coprime_iff_not_dvd hl).2 hlk).symm
    rw [← Nat.mul_div_cancel' hln] at hk
    exact (Nat.Coprime.dvd_mul_left hcop).1 hk

end ArtinGaloisProofs.b1_b21
