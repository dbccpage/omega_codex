import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Tensors
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Lefschetz

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
open Filter Submodule ProP.Count
open ProP.Count.Edges (Tuple powers_le_powers inclusion norm_inclusion exists_coordinates)

variable {l g n : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} (M : Monodromy l Ω n) {U : Type}

def near (A m : ℕ) (W : ℕ → Finset (U × Tuple l g n → ℂ_[l])) : Submodule ℂ_[l] (U × Tuple l g n → ℂ_[l]) where
  carrier := {x | ∃ C : ℝ, ∀ᶠ j in M.filter, ∃ w ∈ span ℂ_[l] (W j : Set (U × Tuple l g n → ℂ_[l])),
    ∀ γ : U × _, γ.2 ∈ M.powers m j → (M.scale j : ℝ) ^ A * ‖x γ - w γ‖ ≤ C}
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

def HasRank {S : Type} (A ρ : ℕ) (x : S → U × Tuple l g n → ℂ_[l]) : Prop :=
  ∃ m, 0 < m ∧ ∃ W : ℕ → Finset (U × Tuple l g n → ℂ_[l]),
    (∀ᶠ j in M.filter, (W j).card ≤ ρ) ∧ ∀ s, x s ∈ near M A m W

variable {M} {S S' : Type} {A A' ρ ρ' : ℕ}

namespace HasRank
variable {x : S → U × Tuple l g n → ℂ_[l]}

lemma mono (h : HasRank M A ρ x) (hρ : ρ ≤ ρ') : HasRank M A ρ' x := by
  obtain ⟨m, hm, W, hW, h⟩ := h
  exact ⟨m, hm, W, hW.mono fun _ hj => hj.trans hρ, h⟩

lemma of_mem_span (h : HasRank M A ρ x) {y : S' → U × Tuple l g n → ℂ_[l]}
    (hy : ∀ s, y s ∈ span ℂ_[l] (Set.range x)) : HasRank M A ρ y := by
  obtain ⟨m, hm, W, hW, h⟩ := h
  exact ⟨m, hm, W, hW, fun s => span_le.2 (Set.range_subset_iff.2 h) (hy s)⟩

lemma sum {ι : Type} [Fintype ι] {x : ι → S → U × Tuple l g n → ℂ_[l]} (h : ∀ k, HasRank M A ρ (x k))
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
      (∀ γ : U × _, γ.2 ∈ M.powers m j → ‖∑ t, a t * x t γ‖ ≤ ε) → ‖a s‖ ≤ C * ((M.scale j : ℝ) ^ A' * ε)) :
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

lemma hasRank_of_minors [Fintype S] (x : U × Tuple l g n → S → ℤ_[l]) {m : ℕ} (hm : 0 < m)
    (h : ∀ s : Fin (ρ + 1) → S, ¬∀ᶠ j in M.filter,
      ProP.Count.Periods.HasExponent (M.scale j ^ A) {w | ∃ γ : U × _, γ.2 ∈ M.powers m j ∧ w = x γ ∘ s}) :
    HasRank M A ρ fun s γ => inclusion l (x γ s) := by
  classical
  have hl : l.Prime := Fact.out
  have key : ∀ᶠ j in M.filter, ∃ J : Finset S, J.card ≤ ρ ∧ ∀ s, ∃ a : S → ℤ_[l], ∀ γ : U × _, γ.2 ∈ M.powers m j →
      (l : ℤ_[l]) ^ Nat.log l (M.scale j ^ A) ∣ x γ s - ∑ k ∈ J, a k * x γ k := by
    filter_upwards [eventually_all.2 fun s => Ultrafilter.eventually_not.2 (h s),
      M.tendsto_scale.eventually_gt_atTop 0] with j hj hpos
    exact exists_coordinates x {γ | γ.2 ∈ M.powers m j} _ ρ fun s => not_forall.1 fun hs =>
      hj s ⟨_, Nat.pow_log_le_self l (by positivity), hs⟩
  obtain ⟨J, hJ⟩ := key.choice
  refine ⟨m, hm, fun j => (J j).image fun s γ => inclusion l (x γ s),
    hJ.mono fun j hj => Finset.card_image_le.trans hj.1, fun s => ⟨l, hJ.mono fun j hj => ?_⟩⟩
  obtain ⟨a, ha⟩ := hj.2 s
  refine ⟨∑ k ∈ J j, inclusion l (a k) • fun γ => inclusion l (x γ k),
    sum_mem fun k hk => smul_mem _ _ (subset_span (Finset.mem_image.2 ⟨k, hk, rfl⟩)), fun γ hγ => ?_⟩
  obtain ⟨u, hu⟩ := ha γ hγ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [← map_mul, ← map_sum, ← map_sub]
  rw [hu, norm_inclusion, norm_mul, norm_pow, PadicInt.norm_p, ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) u.norm_le_one).trans ?_
  have := hl.pos
  rw [inv_pow, mul_inv_le_iff₀ (by positivity), ← pow_succ']
  exact_mod_cast (Nat.lt_pow_succ_log_self hl.one_lt _).le

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
