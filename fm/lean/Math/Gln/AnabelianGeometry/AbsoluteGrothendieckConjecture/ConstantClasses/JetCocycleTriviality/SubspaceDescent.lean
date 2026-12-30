import Mathlib

namespace AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
open Matrix
noncomputable section

variable {K : Type} [Field K]

open Classical in
theorem mem_span_fixed_of_stable {G : Type} (a : G → K →+* K) {N : ℕ} (W : Submodule K (Fin N → K))
    (hW : ∀ σ, ∀ c ∈ W, (fun l => a σ (c l)) ∈ W) :
    ∀ c ∈ W, c ∈ Submodule.span K {u | u ∈ W ∧ ∀ σ l, a σ (u l) = u l} := by
  have fix : ∀ (n : ℕ), ∀ c ∈ W, c ≠ 0 → (Finset.univ.filter fun l => c l ≠ 0).card ≤ n →
      ∃ u ∈ W, (∀ σ l, a σ (u l) = u l) ∧ (∃ i, u i = 1) ∧ ∀ l, c l = 0 → u l = 0 := by
    intro n
    induction n with
    | zero =>
      intro c _ hc0 hn
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
      have := Finset.card_pos.mpr ⟨i, (Finset.mem_filter (p := fun l => c l ≠ 0)).mpr ⟨Finset.mem_univ i, hi⟩⟩
      omega
    | succ n ih =>
      intro c hc hc0 hn
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
      have hi' : c i ≠ 0 := hi
      have hu : (c i)⁻¹ • c ∈ W := W.smul_mem _ hc
      by_cases hf : ∀ σ l, a σ (((c i)⁻¹ • c) l) = ((c i)⁻¹ • c) l
      · exact ⟨_, hu, hf, ⟨i, by simp [hi']⟩, fun l hl => by simp [hl]⟩
      · push Not at hf
        obtain ⟨σ, l0, hl0⟩ := hf
        have hd := W.sub_mem (hW σ _ hu) hu
        have hz : ∀ l, c l = 0 → ((fun l => a σ (((c i)⁻¹ • c) l)) - (c i)⁻¹ • c) l = 0 := by
          intro l hl; simp [hl]
        obtain ⟨u, h1, h2, h3, h4⟩ := ih _ hd (fun h => hl0 (sub_eq_zero.mp (congrFun h l0))) (by
          refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
          refine (Finset.ssubset_iff_of_subset fun l hl => ?_).mpr ⟨i, by simpa using hi', by simp [hi']⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, fun h => (Finset.mem_filter.mp hl).2 (hz l h)⟩)
        exact ⟨u, h1, h2, h3, fun l hl => h4 l (hz l hl)⟩
  have main : ∀ (n : ℕ), ∀ c ∈ W, (Finset.univ.filter fun l => c l ≠ 0).card ≤ n →
      c ∈ Submodule.span K {u | u ∈ W ∧ ∀ σ l, a σ (u l) = u l} := by
    intro n
    induction n with
    | zero =>
      intro c _ hn
      have : c = 0 := by
        funext l
        by_contra h
        have := Finset.card_pos.mpr ⟨l, (Finset.mem_filter (p := fun l => c l ≠ 0)).mpr ⟨Finset.mem_univ l, h⟩⟩
        omega
      rw [this]; exact Submodule.zero_mem _
    | succ n ih =>
      intro c hc hn
      by_cases hc0 : c = 0
      · rw [hc0]; exact Submodule.zero_mem _
      obtain ⟨u, h1, h2, ⟨i, hi⟩, h4⟩ := fix _ c hc hc0 le_rfl
      have hci : c i ≠ 0 := fun h => by rw [h4 i h] at hi; exact zero_ne_one hi
      have h5 := ih (c - c i • u) (W.sub_mem hc (W.smul_mem _ h1)) (by
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
        refine (Finset.ssubset_iff_of_subset fun l hl => ?_).mpr ⟨i, by simpa using hci, by simp [hi]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, fun h => (Finset.mem_filter.mp hl).2 ?_⟩
        simp [h, h4 l h])
      have h6 : c = (c - c i • u) + c i • u := by abel
      rw [h6]
      exact Submodule.add_mem _ h5 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨h1, h2⟩))
  exact fun c hc => main _ c hc le_rfl

theorem exists_det_ne_zero_columns_mem_of_span_top {m : ℕ} (A : Set (Fin m → K)) (hA : ⊤ ≤ Submodule.span K A) :
    ∃ g : Matrix (Fin m) (Fin m) K, g.det ≠ 0 ∧ ∀ k, (fun i => g i k) ∈ A := by
  obtain ⟨b, hbA, hsp, hli⟩ := exists_linearIndependent K A
  let B : Module.Basis b K (Fin m → K) := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp]; exact hA)
  let E : Fin m ≃ b := (Pi.basisFun K (Fin m)).indexEquiv B
  refine ⟨Matrix.of fun i k => (E k : Fin m → K) i, ?_, fun k => hbA (E k).2⟩
  have h : LinearIndependent K (Matrix.of fun i k => (E k : Fin m → K) i).col := hli.comp E E.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp h)).ne_zero

end
end AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
