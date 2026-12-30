import Mathlib
set_option autoImplicit false
open Filter
namespace ArtinGaloisProofs.rks_bad

theorem inf_of_mem {s : Set ℕ} (hs : s ∈ (Filter.hyperfilter ℕ : Filter ℕ)) : s.Infinite :=
  fun hf => notMem_hyperfilter_of_finite hf hs

theorem exists_reidx (s : Set ℕ) (hs : s ∈ (Filter.hyperfilter ℕ : Filter ℕ)) :
    ∃ h : ℕ → ℕ, Function.Injective h ∧ (∀ n, n ≤ h n) ∧ (∀ n, h n ∈ s) ∧
      ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), h n = n := by
  have hinf : (Set.ofPred (· ∈ s)).Infinite := inf_of_mem hs
  set e := Nat.nth (· ∈ s) with he
  have emono : StrictMono e := Nat.nth_strictMono hinf
  have einj : Function.Injective e := Nat.nth_injective hinf
  have emem : ∀ k, e k ∈ s := Nat.nth_mem_of_infinite hinf
  have ele : ∀ k, k ≤ e k := fun k => emono.id_le k
  let A : ℕ → Set ℕ := fun c => Set.range fun k => e (2 * k + c)
  have hsub : s ⊆ A 0 ∪ A 1 := by
    intro x hx
    have hx' : x ∈ Set.range e := by
      rw [he, Nat.range_nth_of_infinite hinf]; exact hx
    obtain ⟨j, rfl⟩ := hx'
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by simp⟩
    · exact Or.inr ⟨k, rfl⟩
  have hU : A 0 ∈ (Filter.hyperfilter ℕ) ∨ A 1 ∈ (Filter.hyperfilter ℕ) :=
    Ultrafilter.union_mem_iff.1 (Filter.mem_of_superset hs hsub)
  have key : ∀ c c' : ℕ, c < 2 → c' < 2 → c ≠ c' → A c ∈ (Filter.hyperfilter ℕ) →
      ∃ h : ℕ → ℕ, Function.Injective h ∧ (∀ n, n ≤ h n) ∧ (∀ n, h n ∈ s) ∧
        ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), h n = n := by
    intro c c' hc hc' hcc hA
    classical
    let g : ℕ → ℕ := fun k => e (2 * k + c')
    have gA : ∀ k, g k ∉ A c := by
      rintro k ⟨j, hj⟩
      have := einj hj
      omega
    have ginj : Function.Injective g := by
      intro a b hab
      have := einj hab
      omega
    refine ⟨fun n => if n ∈ A c then n else g n, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a ∈ A c <;> by_cases hb : b ∈ A c <;> simp only [ha, hb, if_true, if_false] at hab
      · exact hab
      · exact absurd (hab ▸ ha) (gA b)
      · exact absurd (hab.symm ▸ hb) (gA a)
      · exact ginj hab
    · intro n
      by_cases ha : n ∈ A c <;> simp only [ha, if_true, if_false]
      · exact le_rfl
      · exact (show n ≤ 2 * n + c' by omega).trans (ele _)
    · intro n
      by_cases ha : n ∈ A c <;> simp only [ha, if_true, if_false]
      · obtain ⟨k, rfl⟩ := ha
        exact emem _
      · exact emem _
    · exact Filter.mem_of_superset hA fun n hn => show (if n ∈ A c then n else g n) = n from if_pos hn
  rcases hU with h0 | h1
  · exact key 0 1 (by norm_num) (by norm_num) (by norm_num) h0
  · exact key 1 0 (by norm_num) (by norm_num) (by norm_num) h1

end ArtinGaloisProofs.rks_bad
