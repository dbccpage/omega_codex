import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.JacobiTrudi

open Finset
open scoped Classical

namespace GeneralLinearForms.Proofs₂.JacobiTrudiExpansion

variable {J : ℕ}

abbrev ind (I : Finset (Fin J)) : Fin J → ℤ := fun j => if j ∈ I then 1 else 0

theorem sum_ind (I : Finset (Fin J)) : ∑ j, ind I j = I.card := by simp [ind]

def sp (ν : Fin J → ℤ) : Finset (Fin J) := univ.filter fun j => 0 < ν j

def ms (ν : Fin J → ℤ) : ℤ := (∑ j, ν j) * (J + 1) + J - (sp ν).card

theorem card_indexSet_le_length (ν : Fin J → ℤ) : ((sp ν).card : ℤ) ≤ J := by
  have := Finset.card_le_univ (sp ν)
  rw [Fintype.card_fin] at this
  exact_mod_cast this

theorem ms_nonneg_of_nonneg {ν : Fin J → ℤ} (h : 0 ≤ ν) : 0 ≤ ms ν := by
  have h1 : 0 ≤ ∑ j, ν j := Finset.sum_nonneg fun j _ => h j
  have h2 := card_indexSet_le_length ν
  have h3 : 0 ≤ (∑ j, ν j) * ((J : ℤ) + 1) := mul_nonneg h1 (by positivity)
  unfold ms; linarith

theorem low_anti {ν : Fin J → ℤ} (ha : Antitone ν) (h : 0 ≤ ν) : Antitone (ν - ind (sp ν)) ∧ 0 ≤ ν - ind (sp ν) := by
  constructor
  · intro a b hab
    have := ha hab
    have hb := h b
    simp only [Pi.sub_apply, ind, sp, mem_filter, mem_univ, true_and, Pi.zero_apply] at *
    split_ifs <;> omega
  · intro a
    have hb := h a
    simp only [Pi.sub_apply, ind, sp, mem_filter, mem_univ, true_and, Pi.zero_apply] at *
    split_ifs <;> omega

theorem ms_sub_ind_lt_of_nonempty {ν : Fin J → ℤ} (h0 : (sp ν).Nonempty) : ms (ν - ind (sp ν)) < ms ν := by
  have h1 : ∑ j, (ν - ind (sp ν)) j = ∑ j, ν j - (sp ν).card := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_ind]
  have h2 : (1 : ℤ) ≤ (sp ν).card := by exact_mod_cast h0.card_pos
  have h3 := card_indexSet_le_length ν
  have h4 : (0 : ℤ) ≤ (sp (ν - ind (sp ν))).card := by positivity
  unfold ms
  rw [h1]
  nlinarith

theorem ms_sub_ind_add_ind_lt_of_antitone {ν : Fin J → ℤ} (ha : Antitone ν) (h : 0 ≤ ν) {I : Finset (Fin J)} (hc : I.card = (sp ν).card) (hI : I ≠ sp ν)
    (hl : Antitone (ν - ind (sp ν) + ind I)) : ms (ν - ind (sp ν) + ind I) < ms ν := by
  have h1 : ∑ j, (ν - ind (sp ν) + ind I) j = ∑ j, ν j := by
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind, hc]; ring
  obtain ⟨j, hjI, hj⟩ : ∃ j ∈ I, j ∉ sp ν := by
    by_contra hcon
    push Not at hcon
    exact hI (Finset.eq_of_subset_of_card_le hcon hc.ge)
  have hνj : ν j = 0 := by
    have := h j
    simp only [sp, mem_filter, mem_univ, true_and, Pi.zero_apply] at hj this
    omega
  have hlj : 1 ≤ (ν - ind (sp ν) + ind I) j := by
    simp only [Pi.add_apply, Pi.sub_apply, ind, if_pos hjI, if_neg hj, hνj]; norm_num
  have hsub : insert j (sp ν) ⊆ sp (ν - ind (sp ν) + ind I) := by
    intro a ha'
    rcases Finset.mem_insert.1 ha' with rfl | ha'
    · exact mem_filter.2 ⟨mem_univ _, by omega⟩
    · have hpos : 0 < ν a := (mem_filter.1 ha').2
      have haj : a ≤ j := by
        by_contra hcon
        have := ha (le_of_not_ge hcon)
        omega
      have := hl haj
      exact mem_filter.2 ⟨mem_univ _, by omega⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hj] at h2
  have h3 : ((sp ν).card : ℤ) + 1 ≤ (sp (ν - ind (sp ν) + ind I)).card := by exact_mod_cast h2
  unfold ms
  rw [h1]; linarith

theorem uniq {V Y : Type} [AddCommGroup V] [Module ℂ V] (T : ℕ → Module.End ℂ V) (s : V →ₗ[ℂ] (Y → (Fin J → ℤ) → ℂ))
    (S : (Fin J → ℤ) → Module.End ℂ V)
    (hz : ∀ ψ y μ, ¬ (Antitone μ ∧ 0 ≤ μ) → s ψ y μ = 0)
    (hr : ∀ ψ y μ i, Antitone μ → 0 ≤ μ → i ≤ J → s (T i ψ) y μ = ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), s ψ y (μ + ind I))
    (hO : S 0 = 1) (hZ : ∀ μ I, Antitone μ → ¬ Antitone (μ + ind I) → S (μ + ind I) = 0)
    (hP : ∀ μ i, 0 ≤ μ → i ≤ J → ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin J)), S (μ + ind I) = S μ * T i) (y : Y) :
    ∀ (N : ℕ) (ν : Fin J → ℤ), Antitone ν → 0 ≤ ν → ms ν < N → ∀ ψ, s ψ y ν = s (S ν ψ) y 0 := by
  intro N
  induction N with
  | zero => intro ν _ h hm; have := ms_nonneg_of_nonneg h; simp at hm; omega
  | succ N ih =>
    intro ν ha h hm ψ
    by_cases h0 : (sp ν).Nonempty
    · obtain ⟨ha', h'⟩ := low_anti ha h
      set μ := ν - ind (sp ν) with hμ
      have hi : (sp ν).card ≤ J := by exact_mod_cast card_indexSet_le_length ν
      have e1 := hr ψ y μ _ ha' h' hi
      have e2 := congrArg (fun A : Module.End ℂ V => s (A ψ) y 0) (hP μ _ h' hi)
      simp only [LinearMap.sum_apply, map_sum, Finset.sum_apply, Module.End.mul_apply] at e2
      have e3 := ih μ ha' h' (by have : ms μ < ms ν := ms_sub_ind_lt_of_nonempty h0; omega) (T (sp ν).card ψ)
      have hmem : sp ν ∈ Finset.powersetCard (sp ν).card (Finset.univ : Finset (Fin J)) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
      have key : ∀ I ∈ (Finset.powersetCard (sp ν).card (Finset.univ : Finset (Fin J))).erase (sp ν),
          s ψ y (μ + ind I) = s (S (μ + ind I) ψ) y 0 := by
        intro I hI
        obtain ⟨hne, hI⟩ := Finset.mem_erase.1 hI
        have hc := (Finset.mem_powersetCard.1 hI).2
        by_cases hl : Antitone (μ + ind I)
        · refine ih _ hl (fun j => ?_) (by have : ms (μ + ind I) < ms ν := ms_sub_ind_add_ind_lt_of_antitone ha h hc hne hl; omega) ψ
          have := h' j
          simp only [Pi.add_apply, Pi.zero_apply, ind] at *
          split_ifs <;> omega
        · rw [hz ψ y _ (fun c => hl c.1), hZ μ I ha' hl]; simp
      have e4 := Finset.sum_congr rfl key
      rw [← Finset.add_sum_erase _ _ hmem] at e1 e2
      have hν : μ + ind (sp ν) = ν := by rw [hμ]; exact sub_add_cancel _ _
      rw [hν] at e1 e2
      rw [e3, ← e2, e4] at e1
      exact (add_right_cancel e1).symm
    · have : ν = 0 := by
        funext j
        have h1 := h j
        have h2 : j ∉ sp ν := fun hj => h0 ⟨j, hj⟩
        simp only [sp, mem_filter, mem_univ, true_and, Pi.zero_apply] at h1 h2 ⊢
        omega
      rw [this, hO]; rfl

end GeneralLinearForms.Proofs₂.JacobiTrudiExpansion
