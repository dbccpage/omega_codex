import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.LimitFan

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.FanDerivedSubdivision
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dF (H : Finset E) : ℝ := ∑ u ∈ H, ∑ w ∈ H, ‖u - w‖

theorem diameter_nonneg (H : Finset E) : 0 ≤ dF H :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem diameter_mono {H H' : Finset E} (h : H ⊆ H') : dF H ≤ dF H' := by
  unfold dF
  calc ∑ u ∈ H, ∑ w ∈ H, ‖u - w‖ ≤ ∑ u ∈ H, ∑ w ∈ H', ‖u - w‖ :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => norm_nonneg _
    _ ≤ ∑ u ∈ H', ∑ w ∈ H', ‖u - w‖ := Finset.sum_le_sum_of_subset_of_nonneg h
        fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_sub_le_diameter {H : Finset E} {u w : E} (hu : u ∈ H) (hw : w ∈ H) : ‖u - w‖ ≤ dF H := by
  unfold dF
  calc ‖u - w‖ ≤ ∑ w' ∈ H, ‖u - w'‖ :=
        Finset.single_le_sum (f := fun w' => ‖u - w'‖) (fun _ _ => norm_nonneg _) hw
    _ ≤ ∑ u' ∈ H, ∑ w' ∈ H, ‖u' - w'‖ :=
        Finset.single_le_sum (f := fun u' => ∑ w' ∈ H, ‖u' - w'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hu

def cc (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  1 - 1 / (Module.finrank ℝ E : ℝ)

theorem cc_le_one : cc E ≤ 1 := by
  unfold cc
  have : 0 ≤ 1 / (Module.finrank ℝ E : ℝ) := by positivity
  linarith

theorem cc_nonneg : 0 ≤ cc E := by
  unfold cc
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast h
    have := div_le_one_of_le₀ h1 (by positivity)
    linarith

theorem cc_step (j : ℕ) : cc E * cc E ^ (j - 1) ≤ cc E ^ j := by
  rcases j with _ | j
  · simpa using cc_le_one (E := E)
  · rw [Nat.add_sub_cancel, pow_succ, mul_comm]

theorem card_le_rank [FiniteDimensional ℝ E] {A : Finset E}
    (h : ∀ w : E → ℝ, ∑ v ∈ A, w v • v = 0 → ∀ v ∈ A, w v = 0) : A.card ≤ Module.finrank ℝ E := by
  refine LinearIndependent.finset_card_le_finrank (Fintype.linearIndependent_iff.2 fun g hg i => ?_)
  have := h (fun v => if hv : v ∈ A then g ⟨v, hv⟩ else 0) ?_ i i.2
  · simpa using this
  · rw [← hg, ← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun j _ => by simp

theorem avg_sub {τ : Finset E} (hne : τ.Nonempty) (q : E) :
    avg τ - q = ((τ.card : ℝ)⁻¹) • ∑ u ∈ τ, (u - q) := by
  unfold avg
  rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hne.card_pos.ne'), one_smul]

theorem shrink {τ : Finset E} (hne : τ.Nonempty) {N : ℕ} (hk : τ.card ≤ N) {δ : ℝ}
    (hδ : ∀ u ∈ τ, ∀ w ∈ τ, ‖u - w‖ ≤ δ) {q : E} (hq : q ∈ τ) :
    ‖avg τ - q‖ ≤ (1 - 1 / (N : ℝ)) * δ := by
  have hk0 : (0 : ℝ) < τ.card := by exact_mod_cast hne.card_pos
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ q hq q hq)
  rw [avg_sub hne q, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk0.le)]
  have hs : ∑ u ∈ τ, ‖u - q‖ ≤ ((τ.card : ℝ) - 1) * δ := by
    rw [← Finset.sum_erase_add _ _ hq, sub_self, norm_zero, add_zero]
    calc ∑ u ∈ τ.erase q, ‖u - q‖ ≤ ∑ u ∈ τ.erase q, δ :=
          Finset.sum_le_sum fun u hu => hδ u (Finset.mem_of_mem_erase hu) q hq
      _ = ((τ.card : ℝ) - 1) * δ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hq, nsmul_eq_mul,
            Nat.cast_sub hne.card_pos, Nat.cast_one]
  calc (τ.card : ℝ)⁻¹ * ‖∑ u ∈ τ, (u - q)‖ ≤ (τ.card : ℝ)⁻¹ * (((τ.card : ℝ) - 1) * δ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hs) (inv_nonneg.2 hk0.le)
    _ = (1 - 1 / (τ.card : ℝ)) * δ := by rw [one_sub_div hk0.ne']; ring
    _ ≤ (1 - 1 / (N : ℝ)) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ0
        have h1 : (τ.card : ℝ) ≤ N := by exact_mod_cast hk
        have := one_div_le_one_div_of_le hk0 h1
        linarith

theorem shrink2 {τ d : Finset E} (hne : τ.Nonempty) (hd : d.Nonempty) (hs : d ⊆ τ) {N : ℕ}
    (hk : τ.card ≤ N) {δ : ℝ} (hδ : ∀ u ∈ τ, ∀ w ∈ τ, ‖u - w‖ ≤ δ) :
    ‖avg τ - avg d‖ ≤ (1 - 1 / (N : ℝ)) * δ := by
  have hk0 : (0 : ℝ) < d.card := by exact_mod_cast hd.card_pos
  rw [norm_sub_rev, avg_sub hd, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk0.le)]
  calc (d.card : ℝ)⁻¹ * ‖∑ u ∈ d, (u - avg τ)‖
      ≤ (d.card : ℝ)⁻¹ * ∑ u ∈ d, (1 - 1 / (N : ℝ)) * δ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => by
          rw [norm_sub_rev]; exact shrink hne hk hδ (hs hu))) (inv_nonneg.2 hk0.le)
    _ = (1 - 1 / (N : ℝ)) * δ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul]

theorem eq_or_rel_or_rel_of_pairwise {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b ∨ R b a
  | [], _, a, ha, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (h1 b hb'))
    · exact Or.inr (Or.inr (h1 a ha'))
    · exact eq_or_rel_or_rel_of_pairwise h2 a ha' b hb'

theorem mem_S {σ : Finset E} {l : List (Finset E)} {z : E} (hz : z ∈ S avg σ l) :
    z ∈ σ ∨ ∃ d ∈ l, avg d = z := by
  unfold S at hz
  rcases Finset.mem_union.1 hz with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_map.1 (List.mem_toFinset.1 h))

end ArtinGaloisProofs.FanDerivedSubdivision
