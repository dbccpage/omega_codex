import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.FiniteLevelEstimates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Components

open scoped BigOperators Topology

open Filter

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [CharZero CC]
  [IsUltrametricDist CC] [CompleteSpace CC]

section kd

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ)
  {m0 : ℕ} {s : Fin S.g → isometricAutFixing S.FF}

include h in
theorem exists_isCharacterComponents (hs : isKummerDualGenerators S κ m0 s) (k : ℕ) :
    ∃ comp, isCharacterComponents S ε r m0 s k comp :=
  characterComponentsExistAt_thm S ε r κ h m0 s hs k

theorem norm_isometricAut_sub_self_le (σ : isometricAutFixing S.FF) (a : CC) : ‖σ.1 a - a‖ ≤ ‖a‖ := by
  calc ‖σ.1 a - a‖ ≤ max ‖σ.1 a‖ ‖a‖ := by
        rw [sub_eq_add_neg, ← norm_neg a]; exact IsUltrametricDist.norm_add_le_max _ _
    _ = ‖a‖ := by rw [isometricAutFixing_norm, max_self]

include h in
theorem mem_towerLevel_of_fixed_by_dualGenerators (hs : isKummerDualGenerators S κ m0 s) {a : CC} (ha : a ∈ rootsAdjoinClosure S r)
    (hfix : ∀ j, (s j).1 a = a) : a ∈ rootTowerLevel S r m0 := by
  have hp := (Fact.out : p.Prime)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hde : 0 < ‖S.de‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (de_ne_zero S))
  have hcl : IsClosed (rootTowerLevel S r m0) := isClosed_closure
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro η hη
  set K := p * ‖S.de‖⁻¹ + 1
  have hK : 0 < K := by positivity
  obtain ⟨k, a', ha', hd⟩ := exists_rootTowerLevel_norm_sub_lt S h m0 a ha (η / K) (by positivity)
  obtain ⟨comp, hc⟩ := exists_isCharacterComponents S h hs k
  have hE := norm_sub_component_zero_le S h hc ha' (fun _ => 0) (fun _ => (rootTowerLevelSubfield S r (m0 + k)).zero_mem)
    (fun j l => map_zero _) (η / K) (by positivity) (fun l => by
      rw [sub_zero]
      have : (s l).1 a' - a' = (s l).1 (a' - a) - (a' - a) := by rw [map_sub, hfix l]; ring
      rw [this]
      exact le_trans (norm_isometricAut_sub_self_le S _ _) (by rw [norm_sub_rev]; exact hd.le))
  refine ⟨comp 0 a', hc.2.2.2.2.2 a' ha', ?_⟩
  rw [dist_eq_norm]
  have e : a - comp 0 a' = (a - a') + (a' - comp 0 a') := by ring
  rw [e]
  calc ‖(a - a') + (a' - comp 0 a')‖ ≤ max ‖a - a'‖ ‖a' - comp 0 a'‖ :=
        IsUltrametricDist.norm_add_le_max _ _
    _ < η := by
        rw [max_lt_iff]
        have h1 : η / K ≤ η := div_le_self hη.le (by simp [K]; positivity)
        have h2 : p * ‖S.de‖⁻¹ * (η / K) < η := by
          rw [mul_div_assoc', div_lt_iff₀ hK]
          nlinarith
        exact ⟨lt_of_lt_of_le hd h1, lt_of_le_of_lt hE h2⟩

end kd

section lim

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ)
  {m0 : ℕ} {s : Fin S.g → isometricAutFixing S.FF}

include h in
theorem exists_level_add_coboundary_of_cocycle_tuple (hs : isKummerDualGenerators S κ m0 s) (c : Fin S.g → CC) (hc : ∀ l, c l ∈ rootsAdjoinClosure S r)
    (t : ℝ) (ht : 0 < t) (hct : ∀ l, ‖c l‖ ≤ t)
    (hcoc : ∀ j l, (s j).1 (c l) - c l = (s l).1 (c j) - c j) :
    ∃ x ∈ rootsAdjoinClosure S r, ‖x‖ ≤ p * ‖S.de‖⁻¹ * t ∧ ∃ β : Fin S.g → CC,
      (∀ l, β l ∈ rootTowerLevel S r m0 ∧ ‖β l‖ ≤ ‖S.de‖⁻¹ * t) ∧
      ∀ l, c l = β l + ((s l).1 x - x) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hde : 0 < ‖S.de‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (de_ne_zero S))
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  set K := p * ‖S.de‖⁻¹ + 1 with hKdef
  have hK : 0 < K := by positivity
  have hK1 : 1 ≤ K := by simp only [hKdef]; have : 0 ≤ p * ‖S.de‖⁻¹ := by positivity
                         linarith
  have hpK : p * ‖S.de‖⁻¹ ≤ K := by simp only [hKdef]; linarith
  set η : ℕ → ℝ := fun n => t / K / 2 / 2 ^ n with hη
  have hηpos : ∀ n, 0 < η n := fun n => by simp only [hη]; positivity
  have hηt : ∀ n, K * η n ≤ t := by
    intro n
    simp only [hη]
    have h2 : (1 : ℝ) ≤ 2 * 2 ^ n := by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      linarith
    rw [show K * (t / K / 2 / 2 ^ n) = t / (2 * 2 ^ n) by field_simp]
    exact div_le_self ht.le h2
  have hηle : ∀ n, η (n + 1) ≤ η n := by
    intro n
    simp only [hη]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ]
    have : (0 : ℝ) < 2 ^ n := by positivity
    linarith
  have hηt' : ∀ n, η n ≤ t := fun n => le_trans (by nlinarith [hηpos n]) (hηt n)
  have hstep1 : ∀ n, ∃ k, ∃ X ∈ rootTowerLevel S r (m0 + k), ∃ β : Fin S.g → CC,
      ‖X‖ ≤ p * ‖S.de‖⁻¹ * t ∧ (∀ l, β l ∈ rootTowerLevel S r m0 ∧ ‖β l‖ ≤ ‖S.de‖⁻¹ * t) ∧
      ∀ l, ‖c l - β l - ((s l).1 X - X)‖ ≤ K * η n := by
    intro n
    have hap := fun l => exists_rootTowerLevel_norm_sub_lt S h m0 (c l) (hc l) (η n) (hηpos n)
    choose kk a' ha' hd using hap
    set k := Finset.univ.sup kk
    have hkl : ∀ l, kk l ≤ k := fun l => Finset.le_sup (Finset.mem_univ l)
    have ha'k : ∀ l, a' l ∈ rootTowerLevel S r (m0 + k) := fun l =>
      FFm_le S hr (by have := hkl l; omega) (ha' l)
    obtain ⟨comp, hcomp⟩ := exists_isCharacterComponents S h hs k
    have hnorm : ∀ l, ‖a' l‖ ≤ t := by
      intro l
      have e : a' l = c l - (c l - a' l) := by ring
      rw [e]
      calc ‖c l - (c l - a' l)‖ ≤ max ‖c l‖ ‖c l - a' l‖ := by
            rw [sub_eq_add_neg, ← norm_neg (c l - a' l)]; exact IsUltrametricDist.norm_add_le_max _ _
        _ ≤ t := max_le (hct l) (le_trans (hd l).le (hηt' n))
    have hD : ∀ j l, ‖((s j).1 (a' l) - a' l) - ((s l).1 (a' j) - a' j)‖ ≤ η n := by
      intro j l
      have e : ((s j).1 (a' l) - a' l) - ((s l).1 (a' j) - a' j) =
          ((s j).1 (a' l - c l) - (a' l - c l)) + -((s l).1 (a' j - c j) - (a' j - c j)) := by
        simp only [map_sub]
        have := hcoc j l
        linear_combination this
      rw [e]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
      · exact le_trans (norm_isometricAut_sub_self_le S _ _) (by rw [norm_sub_rev]; exact (hd l).le)
      · rw [norm_neg]
        exact le_trans (norm_isometricAut_sub_self_le S _ _) (by rw [norm_sub_rev]; exact (hd j).le)
    obtain ⟨X, hX, hXn, hXe⟩ := exists_approx_coboundary_of_components S h hcomp a' ha'k t (η n) ht.le (hηpos n).le hnorm hD
    refine ⟨k, X, hX, fun l => comp 0 (a' l), hXn, fun l => ⟨hcomp.2.2.2.2.2 _ (ha'k l), ?_⟩, ?_⟩
    · exact le_trans (hcomp.1 0 _ (ha'k l)).2 (mul_le_mul_of_nonneg_left (hnorm l) hde.le)
    · intro l
      have e : c l - comp 0 (a' l) - ((s l).1 X - X) =
          (c l - a' l) + (a' l - comp 0 (a' l) - ((s l).1 X - X)) := by ring
      rw [e]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
      · exact le_trans (hd l).le (by nlinarith [hηpos n])
      · exact le_trans (hXe l) (mul_le_mul_of_nonneg_right hpK (hηpos n).le)
  choose kX X hX β hXn hβ herr using hstep1
  have hXoo : ∀ n, X n ∈ rootsAdjoinClosure S r := fun n => rootTowerLevel_subset_rootsAdjoinClosure S r _ (hX n)
  have hβfix : ∀ n l j, (s j).1 (β n l) = β n l := fun n l j =>
    (dualGeneratorsFixLevelAt_thm S ε r κ h m0 s hs j).1 _ (hβ n l).1
  have hstep2 : ∀ n, ∃ f : CC, f ∈ rootsAdjoinClosure S r ∧ (∀ j, (s j).1 f = f) ∧
      ‖X (n + 1) - X n - f‖ ≤ p * ‖S.de‖⁻¹ * (K * η n) := by
    intro n
    set k := max (kX n) (kX (n + 1))
    obtain ⟨comp, hcomp⟩ := exists_isCharacterComponents S h hs k
    have h1 : X n ∈ rootTowerLevel S r (m0 + k) := FFm_le S hr (by omega) (hX n)
    have h2 : X (n + 1) ∈ rootTowerLevel S r (m0 + k) := FFm_le S hr (by omega) (hX (n + 1))
    have hu : X (n + 1) - X n ∈ rootTowerLevel S r (m0 + k) := (rootTowerLevelSubfield S r (m0 + k)).sub_mem h2 h1
    have hγ : ∀ l, β n l - β (n + 1) l ∈ rootTowerLevel S r (m0 + k) := fun l =>
      (rootTowerLevelSubfield S r (m0 + k)).sub_mem (FFm_le S hr (by omega) (hβ n l).1)
        (FFm_le S hr (by omega) (hβ (n + 1) l).1)
    have hE := norm_sub_component_zero_le S h hcomp hu (fun l => β n l - β (n + 1) l) hγ
      (fun j l => by simp only [map_sub, hβfix]) (K * η n) (by nlinarith [hηpos n])
      (fun l => by
        have e : (s l).1 (X (n + 1) - X n) - (X (n + 1) - X n) - (β n l - β (n + 1) l) =
            -(c l - β (n + 1) l - ((s l).1 (X (n + 1)) - X (n + 1))) +
            (c l - β n l - ((s l).1 (X n) - X n)) := by simp only [map_sub]; ring
        rw [e]
        refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
        · rw [norm_neg]
          exact le_trans (herr (n + 1) l) (mul_le_mul_of_nonneg_left (hηle n) hK.le)
        · exact herr n l)
    refine ⟨comp 0 (X (n + 1) - X n), rootTowerLevel_subset_rootsAdjoinClosure S r m0
      (hcomp.2.2.2.2.2 _ hu), fun j => ?_, hE⟩
    rw [hcomp.2.2.2.1 0 j _ hu]
    simp
  choose f hfoo hffix hfe using hstep2
  set Z : ℕ → CC := fun n => X n - ∑ i ∈ Finset.range n, f i with hZ
  have hZoo : ∀ n, Z n ∈ rootsAdjoinClosure S r := fun n =>
    (rootTowerLimitSubfield S r).sub_mem (hXoo n) ((rootTowerLimitSubfield S r).sum_mem fun i _ => hfoo i)
  have hZs : ∀ n l, (s l).1 (Z n) - Z n = (s l).1 (X n) - X n := by
    intro n l
    simp only [hZ, map_sub, map_sum, hffix]
    ring
  have hZstep : ∀ n, Z (n + 1) - Z n = X (n + 1) - X n - f n := by
    intro n
    simp only [hZ, Finset.sum_range_succ]
    ring
  set C := p * ‖S.de‖⁻¹ * t with hC
  have hZd : ∀ n, dist (Z n) (Z (n + 1)) ≤ C / 2 / 2 ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm, hZstep]
    refine le_trans (hfe n) (le_of_eq ?_)
    simp only [hη, hC]
    field_simp
  have hcau : CauchySeq Z := cauchySeq_of_le_geometric_two hZd
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  have hxoo : x ∈ rootsAdjoinClosure S r :=
    isClosed_closure.mem_of_tendsto hx (Eventually.of_forall hZoo)
  have hfn : ∀ n, ‖f n‖ ≤ C := by
    intro n
    have e : f n = (X (n + 1) - X n) - (X (n + 1) - X n - f n) := by ring
    rw [e]
    calc ‖(X (n + 1) - X n) - (X (n + 1) - X n - f n)‖
        ≤ max ‖X (n + 1) - X n‖ ‖X (n + 1) - X n - f n‖ := by
          rw [sub_eq_add_neg, ← norm_neg (X (n + 1) - X n - f n)]
          exact IsUltrametricDist.norm_add_le_max _ _
      _ ≤ C := by
          apply max_le
          · rw [sub_eq_add_neg]
            refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hXn _) ?_)
            rw [norm_neg]; exact hXn _
          · exact le_trans (hfe n) (mul_le_mul_of_nonneg_left (hηt n) (by positivity))
  have hZn : ∀ n, ‖Z n‖ ≤ C := by
    intro n
    simp only [hZ]
    rw [sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hXn n) ?_)
    rw [norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      (fun i _ => hfn i)
  have hxn : ‖x‖ ≤ C := le_of_tendsto (hx.norm) (Eventually.of_forall hZn)
  refine ⟨x, hxoo, hxn, fun l => c l - ((s l).1 x - x), fun l => ?_, fun l => by ring⟩
  have hsx : Tendsto (fun n => (s l).1 (Z n) - Z n) atTop (𝓝 ((s l).1 x - x)) :=
    ((continuous_isometricAutFixing (s l)).continuousAt.tendsto.comp hx).sub hx
  have hηlim : Tendsto (fun n => K * η n) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (K * (t / K / 2)) * ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul (K * (t / K / 2))
      simpa using this
    refine this.congr (fun n => ?_)
    simp only [hη]
    field_simp
    try (rw [← mul_pow]; norm_num)
  have herr0 : Tendsto (fun n => c l - β n l - ((s l).1 (Z n) - Z n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => by rw [hZs]; exact herr n l) hηlim
  have hβlim : Tendsto (fun n => β n l) atTop (𝓝 (c l - ((s l).1 x - x))) := by
    have := ((tendsto_const_nhds (x := c l)).sub hsx).sub herr0
    simp only [sub_zero] at this
    refine this.congr (fun n => ?_)
    ring
  refine ⟨isClosed_closure.mem_of_tendsto hβlim (Eventually.of_forall fun n => (hβ n l).1), ?_⟩
  exact le_of_tendsto hβlim.norm (Eventually.of_forall fun n => (hβ n l).2)

end lim

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
