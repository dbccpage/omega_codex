import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.Annihilators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Statement

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det2
open Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (neg)

theorem exists_perm_weight_eq_one_sub {m : ℕ} (k : Fin m → ℤ) (s : ℤ → ℕ) (hs : ∀ w, s w = s (1 - w))
    (hk : ∀ w : ℤ, (Finset.univ.filter fun i => k i = w).card = s w) :
    ∃ e : Fin m ≃ Fin m, ∀ i, k (e i) = 1 - k i := by
  have hc : ∀ w : ℤ, Fintype.card {i // 1 - k i = w} = Fintype.card {i // k i = w} := fun w => by
    rw [Fintype.card_subtype, Fintype.card_subtype, hk, hs w, ← hk]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  exact ⟨Equiv.ofFiberEquiv (f := fun i => 1 - k i) (g := k) fun w => Fintype.equivOfCardEq (hc w),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem neg_card {m : ℕ} (k : Fin m → ℤ) (s : ℤ → ℕ)
    (hk : ∀ w : ℤ, (Finset.univ.filter fun i => k i = w).card = s w) :
    neg s = (Finset.univ.filter fun i => k i < 0).card := by
  unfold UniformWeightSurfaceGroups.neg
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image k),
    Finset.card_eq_sum_card_fiberwise (f := k) (t := Finset.univ.image k)
      (fun i _ => Finset.mem_coe.2 (Finset.mem_image_of_mem k (Finset.mem_univ i)))]
  · refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [← hk]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · symm
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  · intro w hw
    have h1 : s w ≠ 0 := fun e => by simp [e] at hw
    rw [← hk] at h1
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 h1
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ i, (Finset.mem_filter.1 hi).2⟩)

theorem card_add_two_mul_neg_eq {m : ℕ} (k : Fin m → ℤ) (s : ℤ → ℕ) (hs : ∀ w, s w = s (1 - w))
    (hk : ∀ w : ℤ, (Finset.univ.filter fun i => k i = w).card = s w) (I : Finset (Fin m))
    (hI : ∀ i, i ∈ I ↔ 0 ≤ k i ∧ k i ≤ 1) : I.card + 2 * neg s = m := by
  obtain ⟨e, he⟩ := exists_perm_weight_eq_one_sub k s hs hk
  have h1 := neg_card k s hk
  rw [Finset.card_filter] at h1
  have h2 : neg s = ∑ i, if 1 - k i < 0 then 1 else 0 := by
    rw [h1, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by rw [he]
  have h3 : I.card = ∑ i, if i ∈ I then 1 else 0 := by simp
  have h4 : m = ∑ _i : Fin m, 1 := by simp
  rw [two_mul, h3]
  conv_lhs => rw [h1]
  conv_lhs => enter [2, 2]; rw [← h1, h2]
  conv_rhs => rw [h4]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hI]
  split_ifs <;> omega

variable {K : Type*} [Field K] {R : ℕ}

theorem finrank_add_card_add_one_eq {m : ℕ} (a : Fin m → Fin R → K) (d : Fin R → K) (hd : d ≠ 0)
    (hind : ∀ (c : Fin m → K) (e : K), ∑ i, c i • a i = e • d → c = 0) (I : Finset (Fin m))
    (W : Submodule K (Fin R → K))
    (hW : ∀ x, (∀ z ∈ W, x ⬝ᵥ z = 0) ↔ ∃ (c : Fin m → K) (e : K), (∀ i ∉ I, c i = 0) ∧ x = ∑ i, c i • a i + e • d) :
    Module.finrank K W + (I.card + 1) = R := by
  classical
  let f : ((I → K) × K) →ₗ[K] (Fin R → K) :=
    LinearMap.coprod (Fintype.linearCombination K fun i : I => a i) (LinearMap.toSpanSingleton K _ d)
  have hf : ∀ (c : I → K) (e : K), f (c, e) =
      ∑ i, (if h : i ∈ I then c ⟨i, h⟩ else 0) • a i + e • d := fun c e => by
    simp only [f, LinearMap.coprod_apply, Fintype.linearCombination_apply, LinearMap.toSpanSingleton_apply]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [dif_neg hi, zero_smul]),
      ← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, e⟩ h0
    rw [hf] at h0
    have h1 := hind _ (-e) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0)
    have h2 : ∀ i, (if h : i ∈ I then c ⟨i, h⟩ else 0) = 0 := congrFun h1
    simp only [h2, zero_smul, Finset.sum_const_zero, zero_add, smul_eq_zero, hd, or_false] at h0
    refine Prod.ext (funext fun i => ?_) h0
    have := h2 i
    rwa [dif_pos i.2] at this
  have hr : LinearMap.range f = rowAnnihilator₂ W := by
    ext x
    rw [mem_rowAnnihilator, hW]
    constructor
    · rintro ⟨⟨c, e⟩, rfl⟩
      exact ⟨_, e, fun i hi => dif_neg hi, hf c e⟩
    · rintro ⟨c, e, hc, rfl⟩
      refine ⟨(fun i => c i, e), ?_⟩
      rw [hf]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rfl
      · rw [hc i hi]
  have := finrank_add_finrank_rowAnnihilator W
  rw [← hr, LinearMap.finrank_range_of_inj hinj] at this
  simpa using this

end AbsoluteGrothendieck.WeightTowerSplitting.Det2
