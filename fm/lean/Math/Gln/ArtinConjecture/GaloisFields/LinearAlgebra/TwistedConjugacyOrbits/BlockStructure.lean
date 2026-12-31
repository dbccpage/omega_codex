import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ka1
variable {k : Type} {N : ℕ}

lemma rigid {π : Fin N → Fin N} (hinv : ∀ i, π (π i) = i)
    (asc : ∀ p q : Fin N, p.val + 1 = q.val → π p < π q → (π q).val = (π p).val + 1) :
    ∀ d : ℕ, ∀ i j : Fin N, j.val = i.val + d → π i < π j →
      ∀ l : Fin N, i ≤ l → l ≤ j → (π l).val = (π i).val + (l.val - i.val) := by
  have hinj : Function.Injective π := fun a b h => by rw [← hinv a, h, hinv]
  intro d
  induction d with
  | zero =>
    intro i j hij hlt l _ _
    have : i = j := Fin.ext (by omega)
    subst this; exact absurd hlt (lt_irrefl _)
  | succ d ih =>
    intro i j hij hlt l hil hlj
    rw [Fin.le_def] at hil hlj
    have hi1 : i.val + 1 < N := by have := j.isLt; omega
    let i1 : Fin N := ⟨i.val + 1, hi1⟩
    have hi1v : i1.val = i.val + 1 := rfl
    have hne : i1 ≠ i := fun e => by rw [Fin.ext_iff] at e; omega
    rcases lt_trichotomy (π i) (π i1) with h | h | h
    · have e := asc i i1 rfl h
      by_cases hli : l = i
      · subst hli; simp
      · have hli' : l.val ≠ i.val := fun e' => hli (Fin.ext e')
        by_cases hd : d = 0
        · have hl : l = i1 := Fin.ext (by omega)
          rw [hl, e, hi1v]; omega
        · have hlt1 : π i1 < π j := by
            have hne2 : π i1 ≠ π j := fun e' => by
              have := hinj e'; rw [Fin.ext_iff] at this; omega
            have := Fin.val_ne_of_ne hne2
            rw [Fin.lt_def] at hlt ⊢; omega
          have := ih i1 j (by omega) hlt1 l (by rw [Fin.le_def]; omega) (by rw [Fin.le_def]; omega)
          rw [this, e, hi1v]; omega
    · exact absurd (hinj h).symm hne
    · have hlt1 : π i1 < π j := lt_trans h hlt
      by_cases hd : d = 0
      · have hj : j = i1 := Fin.ext (by omega)
        rw [hj] at hlt; exact absurd (lt_trans h hlt) (lt_irrefl _)
      · have key := ih i1 j (by omega) hlt1
        have hj := key j (by rw [Fin.le_def]; omega) le_rfl
        rw [Fin.lt_def] at h hlt
        have hl0 : i1.val + ((π i).val - (π i1).val) < N := by have := j.isLt; omega
        have k0 := key ⟨i1.val + ((π i).val - (π i1).val), hl0⟩ (by rw [Fin.le_def]; simp) (by rw [Fin.le_def]; simp; omega)
        simp only at k0
        have : π ⟨i1.val + ((π i).val - (π i1).val), hl0⟩ = π i := Fin.ext (by rw [k0]; omega)
        have := hinj this
        rw [Fin.ext_iff] at this; simp only at this; omega

lemma blocks (hN : Odd N) {π : Fin N → Fin N} (hinv : ∀ i, π (π i) = i) {t : Fin N → k}
    (asc : ∀ p q : Fin N, p.val + 1 = q.val → π p < π q → (π q).val = (π p).val + 1 ∧ t (π p) = t (π q)) :
    ∃ r : ℕ, ∃ hr : 2 * r < N, (∀ i : Fin N, i.val < r → N - r ≤ (π i).val) ∧
      (∀ i : Fin N, N - r ≤ i.val → (π i).val < r) ∧
      (∀ i : Fin N, r ≤ i.val → i.val < N - r → π i = i ∧ t i = t ⟨r, by omega⟩) := by
  classical
  have hinj : Function.Injective π := fun a b h => by rw [← hinv a, h, hinv]
  have ascV : ∀ p q : Fin N, p.val + 1 = q.val → π p < π q → (π q).val = (π p).val + 1 :=
    fun p q h1 h2 => (asc p q h1 h2).1
  have hfix : ∃ f : Fin N, π f = f := by
    let g : Function.End (Fin N) := π
    have hg : g ^ 2 ^ 1 = 1 := by
      rw [pow_one, sq]; funext x; exact hinv x
    have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hg
    rw [Fintype.card_fin] at hmod
    by_contra hno
    have h0 : Fintype.card (Function.fixedPoints g) = 0 := by
      rw [Fintype.card_eq_zero_iff]; constructor; rintro ⟨x, hx⟩; exact hno ⟨x, hx⟩
    rw [h0] at hmod
    obtain ⟨r, hr⟩ := hN
    unfold Nat.ModEq at hmod; omega
  let S : Finset (Fin N) := Finset.univ.filter fun i => π i = i
  have hS : S.Nonempty := by obtain ⟨f, hf⟩ := hfix; exact ⟨f, by simp [S, hf]⟩
  let lo := S.min' hS
  let hi := S.max' hS
  have hlo : π lo = lo := by have := S.min'_mem hS; simpa [S] using this
  have hhi : π hi = hi := by have := S.max'_mem hS; simpa [S] using this
  have hlohi : lo ≤ hi := S.min'_le_max' hS
  have hmin : ∀ i, π i = i → lo ≤ i := fun i h => S.min'_le i (by simp [S, h])
  have hmax : ∀ i, π i = i → i ≤ hi := fun i h => S.le_max' i (by simp [S, h])
  have F1 : ∀ l, lo ≤ l → l ≤ hi → π l = l := by
    intro l h1 h2
    rcases hlohi.lt_or_eq with hlt | heq
    · have := rigid hinv ascV (hi.val - lo.val) lo hi (by rw [Fin.lt_def] at hlt; omega)
        (by rw [hlo, hhi]; exact hlt) l h1 h2
      rw [hlo] at this; rw [Fin.le_def] at h1; exact Fin.ext (by omega)
    · have : l = lo := le_antisymm (heq ▸ h2) h1
      rw [this, hlo]
  have F2 : ∀ i, i < lo → hi < π i := by
    intro i hil
    have hni : π i ≠ i := fun h => absurd (hmin i h) (not_le.mpr hil)
    by_contra hle; rw [not_lt] at hle
    by_cases h3 : lo ≤ π i
    · exact hni (by have := F1 (π i) h3 hle; rw [hinv] at this; exact this.symm)
    · rw [not_le] at h3
      have := rigid hinv ascV (lo.val - i.val) i lo (by rw [Fin.lt_def] at hil; omega)
        (by rw [hlo]; exact h3) lo hil.le le_rfl
      rw [hlo] at this
      exact hni (Fin.ext (by rw [Fin.lt_def] at hil; omega))
  have F3 : ∀ i, hi < i → π i < lo := by
    intro i hil
    have hni : π i ≠ i := fun h => absurd (hmax i h) (not_le.mpr hil)
    by_contra hle; rw [not_lt] at hle
    by_cases h3 : π i ≤ hi
    · exact hni (by have := F1 (π i) hle h3; rw [hinv] at this; exact this.symm)
    · rw [not_le] at h3
      have := rigid hinv ascV (i.val - hi.val) hi i (by rw [Fin.lt_def] at hil; omega)
        (by rw [hhi]; exact h3) i hil.le le_rfl
      rw [hhi] at this
      exact hni (Fin.ext (by rw [Fin.lt_def] at hil; omega))
  have F4 : ∀ d : ℕ, ∀ l : Fin N, l.val = lo.val + d → l ≤ hi → t l = t lo := by
    intro d
    induction d with
    | zero => intro l hl _; rw [show l = lo from Fin.ext (by omega)]
    | succ d ih =>
      intro l hl hlh
      let l' : Fin N := ⟨lo.val + d, by have := l.isLt; omega⟩
      have hl'h : l' ≤ hi := by rw [Fin.le_def] at hlh ⊢; simp [l']; omega
      have e1 := ih l' rfl hl'h
      have hfl' : π l' = l' := F1 l' (by rw [Fin.le_def]; simp [l']) hl'h
      have hfl : π l = l := F1 l (by rw [Fin.le_def]; omega) hlh
      have e2 := (asc l' l (by simp [l']; omega) (by rw [hfl', hfl, Fin.lt_def]; simp [l']; omega)).2
      rw [hfl', hfl] at e2
      rw [← e2, e1]
  have hc1 : (Finset.Iio lo).card ≤ (Finset.Ioi hi).card := by
    apply Finset.card_le_card_of_injOn π
    · intro a ha; simp only [Finset.coe_Iio, Finset.coe_Ioi, Set.mem_Iio, Set.mem_Ioi] at ha ⊢; exact F2 a ha
    · exact hinj.injOn
  have hc2 : (Finset.Ioi hi).card ≤ (Finset.Iio lo).card := by
    apply Finset.card_le_card_of_injOn π
    · intro a ha; simp only [Finset.coe_Iio, Finset.coe_Ioi, Set.mem_Iio, Set.mem_Ioi] at ha ⊢; exact F3 a ha
    · exact hinj.injOn
  rw [Fin.card_Iio, Fin.card_Ioi] at hc1 hc2
  have hsum : lo.val + hi.val + 1 = N := by have := hi.isLt; omega
  have hlohi' : lo.val ≤ hi.val := hlohi
  refine ⟨lo.val, by omega, ?_, ?_, ?_⟩
  · intro i hi'
    have := F2 i (by rw [Fin.lt_def]; exact hi')
    rw [Fin.lt_def] at this; omega
  · intro i hi'
    have := F3 i (by rw [Fin.lt_def]; omega)
    rw [Fin.lt_def] at this; exact this
  · intro i h1 h2
    have hl1 : lo ≤ i := by rw [Fin.le_def]; exact h1
    have hl2 : i ≤ hi := by rw [Fin.le_def]; omega
    refine ⟨F1 i hl1 hl2, ?_⟩
    rw [F4 (i.val - lo.val) i (by omega) hl2]

end ArtinGaloisProofs.ka1
