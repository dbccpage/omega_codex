import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Edges
open Filter Submodule

abbrev Tuple (l g n : ℕ) [Fact l.Prime] := Fin (n + 1) → GL (Fin (g + g)) ℤ_[l]

variable {l g n : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} (M : Monodromy l Ω n)

lemma powers_le_group (m j : ℕ) : M.powers m j ≤ M.group j :=
  (Subgroup.closure_le _).2 <| Set.image_subset_iff.2 fun _ h => (M.group j).pow_mem h m

lemma powers_le_powers {m m' : ℕ} (h : m ∣ m') (j : ℕ) : M.powers m' j ≤ M.powers m j := by
  obtain ⟨k, rfl⟩ := h
  exact Subgroup.closure_mono <| Set.image_subset_iff.2 fun γ h =>
    ⟨γ ^ k, (M.group j).pow_mem h k, (pow_mul' _ _ _).symm⟩

def near (A m : ℕ) (W : ℕ → Finset (Tuple l g n → ℂ_[l])) : Submodule ℂ_[l] (Tuple l g n → ℂ_[l]) where
  carrier := {x | ∃ C : ℝ, ∀ᶠ j in M.filter, ∃ w ∈ span ℂ_[l] (W j : Set (Tuple l g n → ℂ_[l])),
    ∀ γ ∈ M.powers m j, (M.scale j : ℝ) ^ A * ‖x γ - w γ‖ ≤ C}
  zero_mem' := ⟨0, .of_forall fun j => ⟨0, zero_mem _, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨C, hx⟩ ⟨D, hy⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hx, hy] with j ⟨v, hv, hx⟩ ⟨w, hw, hy⟩
    refine ⟨v + w, add_mem hv hw, fun γ hγ => le_trans ?_ (add_le_add (hx γ hγ) (hy γ hγ))⟩
    rw [← mul_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  smul_mem' := by
    rintro z x ⟨C, hx⟩
    refine ⟨‖z‖ * C, hx.mono fun j ⟨w, hw, hx⟩ => ⟨z • w, smul_mem _ _ hw, fun γ hγ => ?_⟩⟩
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hx γ hγ) (norm_nonneg _)

def HasRank {S : Type} (A ρ : ℕ) (x : S → Tuple l g n → ℂ_[l]) : Prop :=
  ∃ m, 0 < m ∧ ∃ W : ℕ → Finset (Tuple l g n → ℂ_[l]),
    (∀ᶠ j in M.filter, (W j).card ≤ ρ) ∧ ∀ s, x s ∈ near M A m W

namespace HasRank
variable {M} {S S' : Type} {A A' ρ ρ' : ℕ} {x : S → Tuple l g n → ℂ_[l]}

lemma mono (h : HasRank M A ρ x) (hρ : ρ ≤ ρ') : HasRank M A ρ' x := by
  obtain ⟨m, hm, W, hW, h⟩ := h
  exact ⟨m, hm, W, hW.mono fun _ hj => hj.trans hρ, h⟩

lemma of_mem_span (h : HasRank M A ρ x) {y : S' → Tuple l g n → ℂ_[l]}
    (hy : ∀ s, y s ∈ span ℂ_[l] (Set.range x)) : HasRank M A ρ y := by
  obtain ⟨m, hm, W, hW, h⟩ := h
  exact ⟨m, hm, W, hW, fun s => span_le.2 (Set.range_subset_iff.2 h) (hy s)⟩

lemma sum {ι : Type} [Fintype ι] {x : ι → S → Tuple l g n → ℂ_[l]} (h : ∀ k, HasRank M A ρ (x k))
    (z : ι → ℂ_[l]) : HasRank M A (Fintype.card ι * ρ) fun s => ∑ k, z k • x k s := by
  classical
  choose m hm W hW h using h
  refine ⟨∏ k, m k, Finset.prod_pos fun k _ => hm k, fun j => Finset.univ.biUnion (W · j),
    (eventually_all.2 hW).mono fun j hj => Finset.card_biUnion_le_card_mul _ _ _ fun k _ => hj k,
    fun s => sum_mem fun k hk => smul_mem _ _ ?_⟩
  obtain ⟨C, hC⟩ := h k s
  exact ⟨C, hC.mono fun j ⟨w, hw, h⟩ => ⟨w, span_mono (Finset.subset_biUnion_of_mem (W · j) hk) hw,
    fun γ hγ => h γ (powers_le_powers M (Finset.dvd_prod_of_mem m hk) j hγ)⟩⟩

theorem card_le [Fintype S] (h : HasRank M A ρ x) (hA : A' < A)
    (hx : ∀ m, 0 < m → ∀ s, ∃ C : ℝ, ∀ᶠ j in M.filter, ∀ (a : S → ℂ_[l]) (ε : ℝ),
      (∀ γ ∈ M.powers m j, ‖∑ t, a t * x t γ‖ ≤ ε) → ‖a s‖ ≤ C * ((M.scale j : ℝ) ^ A' * ε)) :
    Fintype.card S ≤ ρ := by
  obtain ⟨m, hm, W, hW, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hA
  choose C hC using hx m hm
  choose D hD using h
  have hs : Tendsto (fun j => (M.scale j : ℝ)) M.filter atTop :=
    tendsto_natCast_atTop_atTop.comp M.tendsto_scale
  have hlarge (s : S) : ∀ᶠ j in M.filter, C s * ∑ t, D t < (M.scale j : ℝ) ^ (k + 1) :=
    ((tendsto_pow_atTop k.succ_ne_zero).comp hs).eventually_gt_atTop _
  refine (eventually_const (f := M.filter.toFilter)).1 ?_
  filter_upwards [hW, eventually_all.2 hC, eventually_all.2 hD, eventually_all.2 hlarge,
    hs.eventually_gt_atTop 0] with j hW hC hD hlarge hpos
  choose w hw hD using hD
  suffices hi : LinearIndependent ℂ_[l] w by
    have := linearIndependent_le_span' w hi (W j) (Set.range_subset_iff.2 hw)
    exact le_trans (by simpa using this) hW
  refine Fintype.linearIndependent_iff.2 fun a ha s₀ => ?_
  have : Nonempty S := ⟨s₀⟩
  obtain ⟨s, hmax⟩ := Finite.exists_max fun s => ‖a s‖
  have key := hC s a (∑ t, ‖a s‖ * (D t / (M.scale j : ℝ) ^ (A' + k + 1))) fun γ hγ => by
    have : ∑ t, a t * x t γ = ∑ t, a t * (x t γ - w t γ) := by
      have : ∑ t, a t * w t γ = 0 := by simpa using congrFun ha γ
      simp [mul_sub, this]
    rw [this]
    exact norm_sum_le_of_le _ fun t _ =>
      norm_mul_le_of_le (hmax t) ((le_div_iff₀' (by positivity)).2 (hD t γ hγ))
  replace key : ‖a s‖ ≤ ‖a s‖ * ((C s * ∑ t, D t) / (M.scale j : ℝ) ^ (k + 1)) := by
    refine key.trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, add_assoc, pow_add]
    field_simp
  have := (div_lt_one (by positivity)).2 (hlarge s)
  exact norm_le_zero_iff.1 ((hmax s₀).trans (by nlinarith))

end HasRank

end MainClauses.AnabelianReciprocity.ProP.Count.Edges
