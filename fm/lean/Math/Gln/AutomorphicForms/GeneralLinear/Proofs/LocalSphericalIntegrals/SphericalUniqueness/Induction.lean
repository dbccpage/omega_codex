import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.SphericalUniqueness.Exponents

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSphericalUniqueness

variable {n : ℕ}

theorem step (s : (Fin n → ℤ) → ℂ) (c : Finset (Fin n) → ℝ) (hc : ∀ I, 0 < c I)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) l, s (l ∘ σ) = s l)
    (hrel : ∀ l, Antitone l → ∀ i ≤ n, ∃ e : ℂ, ∑ I ∈ Finset.univ.powersetCard i, (c I : ℂ) * s (l + ind I) = e * s l)
    (h0 : s 0 = 0) (N M : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hμ0 : ∀ j, 0 ≤ μ j) (hN : ∑ j, μ j = N)
    (hM : ∑ j, μ j ^ 2 = M)
    (ihN : ∀ N' < N, ∀ ν : Fin n → ℤ, (∀ j, 0 ≤ ν j) → ∑ j, ν j = N' → s ν = 0)
    (ihM : ∀ M' < M, ∀ ν : Fin n → ℤ, (∀ j, 0 ≤ ν j) → ∑ j, ν j = N → ∑ j, ν j ^ 2 = M' → s ν = 0) : s μ = 0 := by
  set I0 := Finset.univ.filter fun j => 0 < μ j with hI0
  have hmem : ∀ j, j ∈ I0 ↔ 0 < μ j := fun j => by simp [hI0]
  by_cases hE : I0 = ∅
  · have hz : μ = 0 := funext fun j => by
      have h1 : j ∉ I0 := by rw [hE]; exact Finset.notMem_empty j
      have h2 := (hmem j).not.1 h1
      have h3 := hμ0 j
      simp only [Pi.zero_apply]; omega
    rw [hz, h0]
  set l : Fin n → ℤ := fun j => μ j - ind I0 j with hl
  have hl0 : ∀ j, 0 ≤ l j := fun j => by
    simp only [hl, ind]
    split_ifs with h
    · have := (hmem j).1 h; omega
    · have := hμ0 j; omega
  have hoff : ∀ j ∉ I0, l j = 0 := fun j hj => by
    simp only [hl, ind, if_neg hj]
    have h2 := (hmem j).not.1 hj
    have h3 := hμ0 j
    omega
  have hanti : Antitone l := by
    intro a b hab
    by_cases hb : b ∈ I0
    · have ha : a ∈ I0 := (hmem a).2 (lt_of_lt_of_le ((hmem b).1 hb) (hμ hab))
      simp only [hl, ind, if_pos ha, if_pos hb]
      have := hμ hab
      omega
    · rw [hoff b hb]; exact hl0 a
  have hμl : μ = l + ind I0 := funext fun j => by simp [hl]
  have hpos : 0 < I0.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hE)
  have hsuml : ∑ j, l j = N - I0.card := by
    have := sum_ind l I0
    rw [← hμl, hN] at this
    linarith
  have hsl : s l = 0 := by
    have hnn : 0 ≤ ∑ j, l j := Finset.sum_nonneg fun j _ => hl0 j
    exact ihN (∑ j, l j).toNat (by omega) l hl0 (by omega)
  obtain ⟨e, he⟩ := hrel l hanti I0.card (by simpa using Finset.card_le_univ I0)
  rw [hsl, mul_zero] at he
  have hterm : ∀ I ∈ Finset.univ.powersetCard I0.card, (c I : ℂ) * s (l + ind I) =
      ((if ∑ j ∈ I, l j = ∑ j ∈ I0, l j then c I else 0 : ℝ) : ℂ) * s μ := by
    intro I hI
    have hIc : I.card = I0.card := (Finset.mem_powersetCard.1 hI).2
    obtain ⟨hle, heq⟩ := top l I I0 hl0 hoff
    split_ifs with h
    · rw [swp s hsym l I0 hoff _ I rfl hIc (heq h), ← hμl]
    · have hlt : ∑ j ∈ I, l j < ∑ j ∈ I0, l j := lt_of_le_of_ne hle h
      have hsq := sq_sum l I
      have hsq0 := sq_sum l I0
      rw [← hμl, hM] at hsq0
      have hnn : 0 ≤ ∑ j, (l + ind I) j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      have hIc' : (I.card : ℤ) = I0.card := by exact_mod_cast hIc
      rw [ihM (∑ j, (l + ind I) j ^ 2).toNat (by omega) (l + ind I) (fun j => ?_) ?_ (by omega)]
      · simp
      · rw [sum_ind, hsuml, hIc]; ring
      · simp only [Pi.add_apply, ind]
        have := hl0 j
        split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Complex.ofReal_sum] at he
  have hcoef : 0 < ∑ I ∈ Finset.univ.powersetCard I0.card, (if ∑ j ∈ I, l j = ∑ j ∈ I0, l j then c I else 0 : ℝ) :=
    Finset.sum_pos' (fun I _ => by split_ifs; exact (hc I).le; exact le_refl _)
      ⟨I0, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, by rw [if_pos rfl]; exact hc I0⟩
  exact (mul_eq_zero.1 he).resolve_left (by exact_mod_cast hcoef.ne')

theorem vanish (s : (Fin n → ℤ) → ℂ) (c : Finset (Fin n) → ℝ) (hc : ∀ I, 0 < c I)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) l, s (l ∘ σ) = s l)
    (hrel : ∀ l, Antitone l → ∀ i ≤ n, ∃ e : ℂ, ∑ I ∈ Finset.univ.powersetCard i, (c I : ℂ) * s (l + ind I) = e * s l)
    (h0 : s 0 = 0) : ∀ ν : Fin n → ℤ, (∀ j, 0 ≤ ν j) → s ν = 0 := by
  have H : ∀ N : ℕ, ∀ M : ℕ, ∀ ν : Fin n → ℤ, (∀ j, 0 ≤ ν j) → ∑ j, ν j = N → ∑ j, ν j ^ 2 = M → s ν = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ihM =>
    intro ν hν hN hM
    set σ := Tuple.sort (fun j => -ν j)
    have hanti : Antitone (ν ∘ σ) := fun a b hab => by
      have := Tuple.monotone_sort (fun j => -ν j) hab
      simp only [Function.comp_apply] at this ⊢
      linarith
    rw [← hsym σ ν]
    refine step s c hc hsym hrel h0 N M (ν ∘ σ) hanti (fun j => hν _) ?_ ?_
      (fun N' hN' ν' h1 h2 => ihN N' hN' (∑ j, ν' j ^ 2).toNat ν' h1 h2
        (Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)).symm)
      (fun M' hM' ν' h1 h2 h3 => ihM M' hM' ν' h1 h2 h3)
    · simp only [Function.comp_apply]; rw [Equiv.sum_comp σ ν]; exact hN
    · simp only [Function.comp_apply]; rw [Equiv.sum_comp σ (fun j => ν j ^ 2)]; exact hM
  intro ν hν
  exact H (∑ j, ν j).toNat (∑ j, ν j ^ 2).toNat ν hν
    (Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => hν j)).symm
    (Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)).symm

end GeneralLinearForms.Proofs₂.LocalSphericalUniqueness
