import Mathlib

namespace AbsoluteGrothendieck.SenDataFromTilt.RamificationSolvable

noncomputable section

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem ultrametric_norm_sub_le_of_le₂ {x y : F} {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x - y‖ ≤ t := by
  have := IsUltrametricDist.norm_add_le_max x (-y)
  rw [norm_neg, ← sub_eq_add_neg] at this
  exact this.trans (max_le hx hy)

theorem ultrametric_norm_add_le_of_le₃ {x y : F} {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x + y‖ ≤ t :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_coeff_le_one_of_norm_sum_pow_le_one (K : Subfield F) (v : F) (e : ℕ) (h0 : 0 < ‖v‖) (h1 : ‖v‖ < 1)
    (hK : ∀ x ∈ K, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖v‖ ^ ((e : ℤ) * k))
    (a : Fin e → F) (ha : ∀ i, a i ∈ K) (hu : ‖∑ i, a i * v ^ (i : ℕ)‖ ≤ 1) (i : Fin e) :
    ‖a i‖ ≤ 1 := by
  classical
  have hn : ∀ j : Fin e, a j ≠ 0 → ∃ k : ℤ, ‖a j‖ = ‖v‖ ^ ((e : ℤ) * k) ∧
      ‖a j * v ^ (j : ℕ)‖ = ‖v‖ ^ ((e : ℤ) * k + (j : ℕ)) := by
    intro j hj
    obtain ⟨k, hk⟩ := hK _ (ha j) hj
    refine ⟨k, hk, ?_⟩
    rw [norm_mul, norm_pow, hk, zpow_add₀ h0.ne', zpow_natCast]
  by_cases hi : a i = 0
  · simp [hi]
  set s : Finset (Fin e) := Finset.univ.filter fun j => a j ≠ 0 with hs
  have hsum : ∑ j, a j * v ^ (j : ℕ) = ∑ j ∈ s, a j * v ^ (j : ℕ) := by
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : a j = 0 <;> simp [hj]
  have hpw : Set.Pairwise (s : Set (Fin e)) fun j l =>
      ‖a j * v ^ (j : ℕ)‖₊ ≠ ‖a l * v ^ (l : ℕ)‖₊ := by
    intro j hj l hl hjl heq
    have hj' : a j ≠ 0 := by simpa [hs] using hj
    have hl' : a l ≠ 0 := by simpa [hs] using hl
    obtain ⟨k, -, hk⟩ := hn j hj'
    obtain ⟨m, -, hm⟩ := hn l hl'
    have heq' : ‖a j * v ^ (j : ℕ)‖ = ‖a l * v ^ (l : ℕ)‖ := congrArg NNReal.toReal heq
    rw [hk, hm] at heq'
    have hz := zpow_right_injective₀ h0 h1.ne heq'
    have hjlt : ((j : ℕ) : ℤ) < e := by exact_mod_cast j.2
    have hllt : ((l : ℕ) : ℤ) < e := by exact_mod_cast l.2
    have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
    have hl0 : (0 : ℤ) ≤ ((l : ℕ) : ℤ) := Int.natCast_nonneg _
    have hkm : k = m := by
      rcases lt_trichotomy k m with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    subst hkm
    apply hjl
    apply Fin.ext
    omega
  have hmax := IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne hpw
  have his : i ∈ s := by simp [hs, hi]
  have hle : ‖a i * v ^ (i : ℕ)‖₊ ≤ ‖∑ j ∈ s, a j * v ^ (j : ℕ)‖₊ := by
    rw [hmax]
    exact Finset.le_sup (f := fun j : Fin e => ‖a j * v ^ (j : ℕ)‖₊) his
  have hle' : ‖a i * v ^ (i : ℕ)‖ ≤ 1 := by
    rw [hsum] at hu
    exact le_trans (by exact_mod_cast hle) hu
  obtain ⟨k, hk, hk'⟩ := hn i hi
  rw [hk'] at hle'
  have h2 : 0 ≤ (e : ℤ) * k + (i : ℕ) := (zpow_le_one_iff_right_of_lt_one₀ h0 h1).mp hle'
  have hilt : ((i : ℕ) : ℤ) < e := by exact_mod_cast i.2
  have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := Int.natCast_nonneg _
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    nlinarith
  rw [hk]
  exact zpow_le_one₀ h0 h1.le (mul_nonneg (Int.natCast_nonneg _) hk0)

theorem norm_pow_sub_pow_le_norm_sub₂ {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine ultrametric_norm_add_le_of_le₃ ?_ ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)

variable {G : Type*} [Group G] [MulSemiringAction G F]

omit [IsUltrametricDist F] in
theorem smul_sum_mul_pow_of_fixed_coeff (K : Subfield F) (hfix : ∀ g : G, ∀ x ∈ K, g • x = x) (v : F) (e : ℕ)
    (a : Fin e → F) (ha : ∀ i, a i ∈ K) (g : G) :
    g • (∑ i, a i * v ^ (i : ℕ)) = ∑ i, a i * (g • v) ^ (i : ℕ) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul', hfix g _ (ha i), smul_pow']

theorem norm_smul_sub_le_of_eq_sum_mul_pow (hiso : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖)
    (K : Subfield F) (hfix : ∀ g : G, ∀ x ∈ K, g • x = x) (v : F) (e : ℕ)
    (h0 : 0 < ‖v‖) (h1 : ‖v‖ < 1)
    (hK : ∀ x ∈ K, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖v‖ ^ ((e : ℤ) * k))
    (u : F) (hu : ‖u‖ ≤ 1) (a : Fin e → F) (ha : ∀ i, a i ∈ K) (hua : u = ∑ i, a i * v ^ (i : ℕ))
    (g : G) : ‖g • u - u‖ ≤ ‖g • v - v‖ := by
  subst hua
  have hc := norm_coeff_le_one_of_norm_sum_pow_le_one K v e h0 h1 hK a ha hu
  rw [smul_sum_mul_pow_of_fixed_coeff K hfix v e a ha g, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans ?_
  exact norm_pow_sub_pow_le_norm_sub₂ (by rw [hiso]; exact h1.le) h1.le _

def ramificationSubgroup (hiso : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖) (H : Subgroup G) (v : F) (t : ℝ)
    (ht : 0 ≤ t) : Subgroup G where
  carrier := {g | g ∈ H ∧ ‖g • v - v‖ ≤ t}
  one_mem' := ⟨H.one_mem, by simpa using ht⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨H.mul_mem ha hb, ?_⟩
    have e : (a * b) • v - v = a • (b • v - v) + (a • v - v) := by
      rw [smul_sub, mul_smul]; ring
    rw [e]
    exact ultrametric_norm_add_le_of_le₃ (by rw [hiso]; exact hb') ha'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨H.inv_mem ha, ?_⟩
    rw [← hiso a, smul_sub, smul_inv_smul, norm_sub_rev]
    exact ha'

theorem mem_Ram (hiso : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖) (H : Subgroup G) (v : F) (t : ℝ)
    (ht : 0 ≤ t) (g : G) : g ∈ ramificationSubgroup hiso H v t ht ↔ g ∈ H ∧ ‖g • v - v‖ ≤ t := Iff.rfl

theorem norm_mul_smul_sub_mul_smul_comm_le (hiso : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖) (v : F) (h0 : 0 < ‖v‖)
    (hmove : ∀ g h : G, ‖g • (h • v / v) - h • v / v‖ ≤ ‖g • v - v‖) (a b : G) (t : ℝ)
    (ha : ‖a • v - v‖ ≤ t) (hb : ‖b • v - v‖ ≤ t) :
    ‖(a * b) • v - (b * a) • v‖ ≤ ‖v‖ * t := by
  have hv : v ≠ 0 := norm_pos_iff.mp h0
  have key : ∀ g h : G, (g * h) • v = g • v * g • (h • v / v) := by
    intro g h
    rw [← smul_mul', mul_div_cancel₀ _ hv, mul_smul]
  have e : (a * b) • v - (b * a) • v =
      a • v * (a • (b • v / v) - b • v / v) - b • v * (b • (a • v / v) - a • v / v) := by
    rw [key a b, key b a]
    field_simp
    ring
  rw [e]
  refine ultrametric_norm_sub_le_of_le₂ ?_ ?_
  · rw [norm_mul, hiso]
    exact mul_le_mul_of_nonneg_left ((hmove a b).trans ha) h0.le
  · rw [norm_mul, hiso]
    exact mul_le_mul_of_nonneg_left ((hmove b a).trans hb) h0.le

theorem commutator_mem_ramificationSubgroup (hiso : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖) (H : Subgroup G) (v : F)
    (h0 : 0 < ‖v‖) (hmove : ∀ g h : G, ‖g • (h • v / v) - h • v / v‖ ≤ ‖g • v - v‖)
    (t : ℝ) (ht : 0 ≤ t) (t' : ℝ) (ht' : 0 ≤ t') (htt : ‖v‖ * t ≤ t') (a b : G)
    (ha : a ∈ ramificationSubgroup hiso H v t ht) (hb : b ∈ ramificationSubgroup hiso H v t ht) :
    a * b * a⁻¹ * b⁻¹ ∈ ramificationSubgroup hiso H v t' ht' := by
  refine ⟨H.mul_mem (H.mul_mem (H.mul_mem ha.1 hb.1) (H.inv_mem ha.1)) (H.inv_mem hb.1), ?_⟩
  have h := norm_mul_smul_sub_mul_smul_comm_le hiso v h0 hmove a⁻¹ b⁻¹ t (inv_mem ha).2 (inv_mem hb).2
  rw [← hiso (a * b), smul_sub, ← mul_smul, ← mul_smul] at h
  have e1 : a * b * (a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ := by group
  have e2 : a * b * (b⁻¹ * a⁻¹) = 1 := by group
  rw [e1, e2, one_smul] at h
  exact h.trans htt

theorem exists_solvable_chain_of_finite_orbit (hiso : ∀ (g : G) (x : F), ‖g • x‖ = ‖x‖) (H : Subgroup G) (v : F)
    (h0 : 0 < ‖v‖) (h1 : ‖v‖ < 1)
    (hmove : ∀ g h : G, ‖g • (h • v / v) - h • v / v‖ ≤ ‖g • v - v‖)
    (hfin : (Set.range fun g : G => g • v).Finite) :
    ∃ (N : Subgroup G) (r : ℕ) (K : ℕ → Subgroup G),
      (∀ g, g ∈ N ↔ g ∈ H ∧ g • v = v) ∧
      (∃ S : Finset G, ∀ g ∈ H, ∃ s ∈ S, s⁻¹ * g ∈ N) ∧
      K 0 = H ∧ K r = N ∧
      ∀ j < r, K (j + 1) ≤ K j ∧ ∀ a ∈ K j, ∀ b ∈ K j, a * b * a⁻¹ * b⁻¹ ∈ K (j + 1) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ g : G, ‖g • v - v‖ ≤ ‖v‖ ^ (r + 1) → g • v = v := by
    have hev : ∀ᶠ r : ℕ in Filter.atTop, ∀ w ∈ Set.range fun g : G => g • v,
        w ≠ v → ‖v‖ ^ r < ‖w - v‖ := by
      rw [Filter.eventually_all_finite hfin]
      intro w _
      by_cases hw : w = v
      · exact Filter.Eventually.of_forall fun _ h => absurd hw h
      · have hpos : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
        exact ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).eventually
          (gt_mem_nhds hpos)).mono fun _ h _ => h
    obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp hev
    refine ⟨r, fun g hg => ?_⟩
    by_contra hne
    exact absurd hg (not_le.mpr (hr (r + 1) (Nat.le_succ r) _ ⟨g, rfl⟩ hne))
  have hN : ∀ g, g ∈ ramificationSubgroup hiso H v (‖v‖ ^ (r + 1)) (pow_nonneg h0.le _) ↔
      g ∈ H ∧ g • v = v := by
    intro g
    rw [mem_Ram]
    refine and_congr_right fun _ => ⟨hr g, fun h => ?_⟩
    rw [h, sub_self, norm_zero]
    exact pow_nonneg h0.le _
  refine ⟨_, r, fun j => ramificationSubgroup hiso H v (‖v‖ ^ (j + 1)) (pow_nonneg h0.le _), hN, ?_, ?_,
    rfl, fun j _ => ⟨?_, ?_⟩⟩
  · let f : F → G := fun w => if h : ∃ s ∈ H, s • v = w then h.choose else 1
    refine ⟨hfin.toFinset.image f, fun g hg => ⟨f (g • v), ?_, ?_⟩⟩
    · exact Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr ⟨g, rfl⟩)
    · have hex : ∃ s ∈ H, s • v = g • v := ⟨g, hg, rfl⟩
      have hf : f (g • v) = hex.choose := dif_pos hex
      rw [hf, hN]
      refine ⟨H.mul_mem (H.inv_mem hex.choose_spec.1) hg, ?_⟩
      rw [mul_smul, inv_smul_eq_iff, hex.choose_spec.2]
  · ext g
    rw [mem_Ram]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [zero_add, pow_one]
    exact ultrametric_norm_sub_le_of_le₂ (hiso g v).le le_rfl
  · intro g hg
    exact ⟨hg.1, hg.2.trans (pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ _))⟩
  · intro a ha b hb
    exact commutator_mem_ramificationSubgroup hiso H v h0 hmove _ _ _ _ (pow_succ' _ _).ge a b ha hb

end

end AbsoluteGrothendieck.SenDataFromTilt.RamificationSolvable
