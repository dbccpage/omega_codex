import Gln.GaussianModel.AllRanks.CountingFunctions.RoughBase
import Gln.GaussianModel.AllRanks.Growth.Entropy
import Mathlib.Data.Multiset.Fintype

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Scaling k} {H : Sizes k} {X O : Sys Ω} {δ η Λ E : ℝ}

def Sizes.HasRays (H : Sizes k) : Prop :=
  ∀ δ > (0 : ℝ), ∀ s > (0 : ℝ), ∀ s₀ : ℝ, ∃ T > (0 : ℝ), ∃ e : ℕ, ∃ C > (0 : ℝ), ∀ N : Sys Ω, N.Over k ⊤ → H.tilt N T ≤ s₀ →
    ∃ μ ≥ (1 : ℝ), ∃ (L : ℕ) (V : ℕ → Sys Ω), (∀ l, (V l).Over k ⊤) ∧ (∀ l ≥ L, V l = 1) ∧
      (∀ l, (1 - δ / 2 ^ l) * (μ / 2 ^ (e * l)) ≤ (V l).hull k (μ / 2 ^ (e * l))) ∧ H.Size (∏ l ∈ range L, V l ^ 2 ^ l) s ∧
      (N * ∏ l ∈ range L, V l ^ 2 ^ l).hull k (C * μ) ≤ δ * (C * μ)

theorem Scaling.Grows.multiset (g : φ.Grows E O) :
    ∃ b, ∀ (m : Multiset ℝ) (D : ℝ), 1 ≤ D → m.card ≤ D → (∀ t ∈ m, t ∈ Set.Icc 1 D) → ent k (m.map (φ.flow · O)).prod ≤ E * log D + b :=
  g.imp fun _ h m D l c mem => m.map_univ (φ.flow · O) ▸ h (univ : Finset m) (fun t => t) D l (by simpa) fun _ _ =>
    Set.Icc_subset_Icc_left (inv_le_one_of_one_le₀ l) (mem _ Multiset.coe_mem)

namespace Ray
variable (φ) (q : ℕ) (O : Sys Ω)

def tower : ℕ → Sys Ω
  | 0 => 1
  | j + 1 => O * φ.flow (2 * q)⁻¹ (tower j) ^ q

def whole (j : ℕ) : Sys Ω := ∏ l ∈ range j, φ.flow ((2 * q : ℝ)⁻¹ ^ l) (tower φ q O (j - l)) ^ 4 ^ l

variable {φ q O}

theorem over_tower (o : O.Over k ⊤) : ∀ j, (tower φ q O j).Over k ⊤
  | 0 => .one
  | j + 1 => o.mul ((φ.over_flow _ (over_tower o j)).pow q)

theorem whole_succ (p : 0 < q) (j : ℕ) : whole φ q O (j + 1) = tower φ q O (j + 1) * φ.flow (2 * q)⁻¹ (whole φ q O j) ^ 4 := by
  rw [whole, whole, prod_range_succ', mul_comm, map_prod, ← prod_pow]
  congr 1
  · simp
  · exact prod_congr rfl fun l _ => by rw [map_pow, φ.flow_flow (by positivity) (by positivity), ← pow_mul, ← pow_succ, ← pow_succ', Nat.add_sub_add_right]

theorem size_whole {s : ℝ} (e : ∀ h ∈ H, φ.Scales h) (o : H.Size O s) (big : 8 ≤ q) (j : ℕ) : H.Size (tower φ q O j) (2 * s) ∧ H.Size (whole φ q O j) (4 * s) := by
  have s0 := o.nonneg
  have p : 0 < q := by omega
  induction j with
  | zero => exact ⟨Sizes.Size.one.mono (by positivity), Sizes.Size.one.mono (by positivity)⟩
  | succ j ih =>
    have t : H.Size (tower φ q O (j + 1)) (2 * s) := (o.mul ((ih.1.flow e (by positivity)).pow q)).mono (le_of_eq (by field_simp; ring))
    rw [whole_succ p]
    exact ⟨t, (t.mul ((ih.2.flow e (by positivity)).pow 4)).mono (by grw [← big]; norm_num; linarith)⟩

theorem whole_dvd (o : O.Over k ⊤) (big : 8 ≤ q) (j : ℕ) : ∃ Q : Sys Ω, Q.Over k ⊤ ∧ whole φ q O j * Q = tower φ q O j ^ 2 := by
  induction j with
  | zero => exact ⟨1, .one, by simp [whole, tower]⟩
  | succ j ih =>
    obtain ⟨Q, oq, e⟩ := ih
    refine ⟨φ.flow (2 * q)⁻¹ Q ^ 4 * φ.flow (2 * q)⁻¹ (tower φ q O j) ^ (q - 8) * O,
      (((φ.over_flow _ oq).pow _).mul ((φ.over_flow _ (over_tower o j)).pow _)).mul o, ?_⟩
    rw [whole_succ (by omega), sq, mul_assoc]; congr 1
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← map_mul, e, map_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' big, mul_comm, tower]

theorem ent_tower [Complete Ω] (g : φ.Grows E O) (o : O.Over k ⊤) (p : 0 < q) : ∃ b, ∀ j, ent k (tower φ q O j) ≤ E * log (2 * q) * j + b := by
  refine g.multiset.imp fun b h j => ?_
  have q1 : (1 : ℝ) ≤ q := mod_cast p
  have r1 : (1 : ℝ) ≤ 2 * q := by linarith
  obtain ⟨m, c, mem, e⟩ : ∃ m : Multiset ℝ, m.card ≤ (2 * q : ℝ) ^ j ∧ (∀ t ∈ m, t ∈ Set.Icc 1 ((2 * q : ℝ) ^ j)) ∧
      (m.map (φ.flow · O)).prod = φ.flow ((2 * q) ^ j) (tower φ q O j) := by
    induction j with
    | zero => exact ⟨0, by simp [tower]⟩
    | succ j ih =>
      obtain ⟨m, c, mem, e⟩ := ih
      refine ⟨(2 * q : ℝ) ^ (j + 1) ::ₘ q • m, ?_, Multiset.forall_mem_cons.2 ⟨⟨one_le_pow₀ r1, le_rfl⟩, fun t i => ?_⟩, ?_⟩
      · rw [Multiset.card_cons, Multiset.card_nsmul, pow_succ]; push_cast; nlinarith [one_le_pow₀ r1 (n := j)]
      · exact Set.Icc_subset_Icc_right (pow_le_pow_right₀ r1 j.le_succ) (mem t (Multiset.mem_of_mem_nsmul i))
      · rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_nsmul, Multiset.prod_nsmul, e, tower, map_mul, map_pow,
          φ.flow_flow (by positivity) (by positivity), pow_succ, mul_inv_cancel_right₀ (by positivity)]
  have := h m _ (one_le_pow₀ r1) c mem
  rw [e, φ.ent_flow _ (over_tower o j), log_pow] at this; linarith

theorem exists_minimum {n : ℕ → ℕ} {e b : ℕ} (h : ∀ j, n j ≤ e * j + b) : ∃ j, ∀ l, n (j + 2) ≤ n (j + 1 - l) + (e + 1) * (l + 1) := by
  obtain ⟨J, m, min⟩ := exists_min_image (Iic (b + e + 2)) (fun j => (n j - (e + 1) * j : ℤ)) ⟨0, by simp⟩
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 2 := Nat.exists_eq_add_of_le' <| by
    have a := min _ (mem_Iic.2 le_rfl)
    have c := h (b + e + 2)
    by_contra! lt
    obtain rfl | rfl : J = 0 ∨ J = 1 := by omega
    all_goals zify at c; push_cast at a; linarith
  refine ⟨j, fun l => ?_⟩
  have a := min (j + 1 - l) (by rw [mem_Iic] at m ⊢; omega)
  have c : (j + 1 - l : ℤ) ≤ (j + 1 - l : ℕ) := by omega
  zify; push_cast at a; linear_combination a + (e + 1 : ℤ) * c

end Ray

variable [Complete Ω]

theorem hull_div_mul_log_le (x : X.Over k ⊤) (l : 0 < Λ) : X.hull k Λ / Λ * log Λ ≤ ent k X + 2 := by
  have := log_le_ent (q := 2) x one_pos one_lt_two (fun j => by
    rw [x.hull_of_le_one (by positivity) (div_le_self zero_le_one (one_le_pow₀ one_le_two)), div_self (by positivity)]; simp) l
  rw [log_one, div_one] at this; linarith [log_le_sub_one_of_pos two_pos]

theorem le_hull_pow (r : k.Rich) (x : X.Over k ⊤) (l : 0 < Λ) (η0 : 0 < η) (h : 2 * η ≤ X.hull k (Λ / η) / (Λ / η)) (n : ℕ) :
    (1 - (1 - η) ^ n) * Λ ≤ (X ^ n).hull k Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨c, -, p⟩ := Sys.over_sys.1 x
  obtain ⟨K, i⟩ : ∃ K, IsMinimiser k Λ N A K := ⟨_, isMinimiser c l.le A⟩
  rw [Sys.hull_sys, div_div, le_div_iff₀ (by positivity)] at h
  have share : η * exc N A ≤ exc K A := le_of_mul_le_mul_right (a := Λ / η) (by
    linear_combination h + i.tangent (Λ' := Λ / η) (by positivity) + unnormalisedHull_le_mul (A := A) c l.le + Λ * exc_nonneg K A -
      exc N A * div_mul_cancel₀ Λ η0.ne') (by positivity)
  have η1 : 0 ≤ 1 - η := by nlinarith [excess_mono₃ i.le (le_refl A)]
  induction n with
  | zero => simpa using Sys.hull_nonneg l.le
  | succ n ih =>
    have y := x.pow n
    rw [pow_succ' (sys N A)]
    generalize sys N A ^ n = Y at y ih
    have a := Sys.mul_add_quot i.mem l.le i.le A Y
    have b := Sys.unnormalizedHull_le_mul (X := sys K A) r (Sys.source_mem_sys.2 i.mem) y.source l.le
    have d := Sys.unnormalizedHull_le_mul (Y := sys N (A ⊔ K)) r y.source (Sys.source_mem_sys.2 c) l.le
    rw [(x.mul y).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_sys] at a
    rw [Sys.raw_sys_eq_unnormalisedHull, i.unnormalisedHull_self l.le le_rfl le_rfl] at b
    rw [mul_comm Y, y.raw_eq_rank_mul_hull, Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le i.le] at d
    have := y.pos
    have := sub_nonneg.2 (y.hull_le l.le)
    exact le_of_mul_le_mul_left (by linear_combination a + b + d + Y.rank * (Λ - Y.hull k Λ) * share + Y.rank * exc N A * (1 - η) * ih) (mul_pos p y.pos)

open Ray in
theorem exists_ray (r : k.Rich) (sc : ∀ h ∈ H, φ.Scales h) (E : ℝ) (δ0 : 0 < δ) : ∃ (e : ℕ) (C M : ℝ), 0 < C ∧ 0 ≤ M ∧ ∀ O s, H.Size O s → φ.Grows E O →
    ∃ μ ≥ (1 : ℝ), ∃ (L : ℕ) (V : ℕ → Sys Ω), (∀ l, (V l).Over k ⊤) ∧ (∀ l ≥ L, V l = 1) ∧
      (∀ l, (1 - δ / 2 ^ l) * (μ / 2 ^ (e * l)) ≤ (V l).hull k (μ / 2 ^ (e * l))) ∧ H.Size (∏ l ∈ range L, V l ^ 2 ^ l) (M * s) ∧
      (O * ∏ l ∈ range L, V l ^ 2 ^ l).hull k (C * μ) / (C * μ) ≤ δ / 2 := by
  obtain ⟨η, η0, ηδ, η1⟩ : ∃ η > 0, η ≤ δ / 4 ∧ η ≤ 1 / 2 := ⟨min (δ / 4) (1 / 2), by positivity, by simp⟩
  obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one η0 (sub_lt_self 1 η0)
  obtain ⟨q, eq⟩ : ∃ q, q = 2 * m + 8 := ⟨_, rfl⟩
  have q0 : 0 < q := by omega
  obtain ⟨e, big⟩ := exists_nat_ge (E * log (2 * q) / (2 * η * log 2))
  refine ⟨e + 1, 2 ^ (e + 2) / η, m * 4, by positivity, by positivity, fun O s size g => ?_⟩
  have o := size.over
  have ot := over_tower (φ := φ) (q := q) o
  obtain ⟨b, g⟩ := ent_tower g o q0
  obtain ⟨c, large⟩ := exists_nat_gt ((b + 2) / (2 * η * log 2))
  rw [div_le_iff₀ (by positivity)] at big
  rw [div_lt_iff₀ (by positivity)] at large
  have few (j) : (tower φ q O j).hull k (2 ^ (e * j + c)) / 2 ^ (e * j + c) < 2 * η := by
    by_contra! h
    have a := hull_div_mul_log_le (Λ := 2 ^ (e * j + c)) (ot j) (by positivity)
    rw [log_pow] at a; grw [← h] at a; push_cast at a
    exact large.not_ge (by linear_combination a + g j + (j : ℝ) * big)
  obtain ⟨n, hi, lo, le⟩ : ∃ n : ℕ → ℕ, (∀ j, (tower φ q O j).hull k (2 ^ n j) / 2 ^ n j < 2 * η) ∧
      (∀ j, ∀ i < n j, 2 * η ≤ (tower φ q O j).hull k (2 ^ i) / 2 ^ i) ∧ ∀ j, n j ≤ e * j + c :=
    have ex (j) : ∃ n : ℕ, (tower φ q O j).hull k (2 ^ n) / 2 ^ n < 2 * η := ⟨_, few j⟩
    ⟨fun j => Nat.find (ex j), fun j => Nat.find_spec (ex j), fun j _ l => not_lt.1 (Nat.find_min (ex j) l), fun j => Nat.find_min' _ (few j)⟩
  obtain ⟨j, min⟩ := exists_minimum le
  let V (l : ℕ) := φ.flow ((2 * q : ℝ)⁻¹ ^ l) (tower φ q O (j + 1 - l) ^ (m * 2 ^ l))
  have ov (l) : (V l).Over k ⊤ := φ.over_flow _ ((ot _).pow _)
  have prod : ∏ l ∈ range (j + 1), V l ^ 2 ^ l = whole φ q O (j + 1) ^ m := by
    rw [whole, ← prod_pow]; exact prod_congr rfl fun l _ => by simp only [V, map_pow, ← pow_mul]; rw [mul_assoc, ← mul_pow, mul_comm m]; rfl
  refine ⟨max 1 (2 ^ n (j + 2) / (2 ^ (e + 2) / η)), le_max_left .., j + 1, V, ov, fun l h => by simp [V, Nat.sub_eq_zero_of_le h, tower], fun l => ?_, ?_, ?_⟩
  · obtain h | h := max_choice 1 (2 ^ n (j + 2) / (2 ^ (e + 2) / η)) <;> rw [h]
    · rw [(ov l).hull_of_le_one (by positivity) (div_le_self zero_le_one (one_le_pow₀ one_le_two))]
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
    obtain ⟨i, ei⟩ : ∃ i, n (j + 1 - l) = i + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by
      have := hi (j + 1 - l)
      rw [z, pow_zero, (ot _).hull_of_le_one zero_le_one le_rfl] at this; linarith
    simp only [V, φ.hull_flow]
    refine le_trans ?_ (le_hull_pow r (ot _) (by positivity) η0 ((lo _ i (by omega)).trans (hull_div_anti (by positivity) ?_)) _)
    · have : 0 ≤ 1 - η := by linarith
      gcongr (1 - ?_) * _
      calc _ ≤ η ^ 2 ^ l := by rw [pow_mul]; gcongr
        _ ≤ η * η ^ l := pow_succ' η l ▸ pow_le_pow_of_le_one η0.le (by linarith) Nat.lt_two_pow_self
        _ ≤ δ * (1 / 2) ^ l := by gcongr; linarith
        _ = _ := by rw [one_div_pow, mul_one_div]
    · have : (2 : ℝ) ^ n (j + 2) ≤ 2 ^ (i + 1 + (e + 1) * (l + 1)) := pow_le_pow_right₀ one_le_two (ei ▸ min l)
      grw [this]; exact le_of_eq (by field_simp; ring)
  · rw [prod, mul_assoc]; exact (size_whole sc size (by omega) _).2.pow m
  obtain ⟨Q, oq, eQ⟩ := whole_dvd (φ := φ) (q := q) o (by omega) (j + 1)
  have ow := o.mul ((size_whole (q := q) sc size (by omega) (j + 1)).2.over.pow m)
  have z : (0 : ℝ) < 2 ^ n (j + 2) := by positivity
  rw [prod]
  refine (hull_div_anti z ((div_le_iff₀' (by positivity)).1 (le_max_right ..))).trans (le_trans ?_ ((hi (j + 2)).le.trans (by linarith)))
  gcongr ?_ / _
  calc _ ≤ _ := Sys.hull_le_mul r ow.source (((φ.over_flow (2 * q)⁻¹ (ot j)).pow q).mul ((oq.pow m).mul ((ot (j + 1)).pow 7))) z.le
    _ = (φ.flow (2 * q)⁻¹ (tower φ q O (j + 1)) ^ q).hull k (2 ^ n (j + 2)) := by
      rw [mul_mul_mul_comm, ← tower, ← mul_assoc (_ ^ m), ← mul_pow, eQ, ← pow_mul, ← pow_add, ← pow_succ', ← map_pow, φ.hull_flow]; congr 2; omega
    _ ≤ _ := hull_le_mul_left r ((φ.over_flow _ (ot _)).pow q) o z.le

theorem Sizes.UpLow.hasRays {d 𝒯} (u : H.UpLow d 𝒯) (r : k.Rich) (sc : ∀ h ∈ H, φ.Scales h) (g : ∀ N, 𝒯 N → N.Over k ⊤ → φ.Grows E N) : H.HasRays := by
  intro δ δ0 s s0 s₀
  obtain ⟨D, K, K0, absorbs⟩ := u.absorbs r
  obtain ⟨e, C, M, C0, -, ray⟩ := exists_ray r sc E δ0
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt s0 (M * D)
  obtain ⟨T, T1, big⟩ := exists_ge_ge 1 (K (δ / 2) * (t⁻¹ * s₀))
  have := K0 (δ / 2)
  refine ⟨T / t⁻¹, by positivity, e, K (δ / 2) * T ^ d * C, by positivity, fun N n tl => ?_⟩
  obtain ⟨O, tame, o, h⟩ := absorbs _ T (φ.over_flow t⁻¹ n) T1
  obtain ⟨μ, μ1, L, V, ov, one, lo, size, hi⟩ := ray O D o (g O tame o.over)
  refine ⟨μ, μ1, L, fun l => φ.flow t (V l), fun l => φ.over_flow t (ov l), fun l h => by simp [one l h], by simpa only [φ.hull_flow], ?_⟩
  simp only [← map_pow, ← map_prod]
  refine ⟨(size.flow sc t0).mono (by linarith), (div_le_iff₀ (by positivity)).1 ?_⟩
  rw [← φ.hull_flow t⁻¹, map_mul, φ.flow_flow (by positivity) t0, inv_mul_cancel₀ t0.ne', φ.flow_one, mul_assoc _ C]
  linarith [h (δ / 2) (by positivity) (by grw [Sizes.tilt_flow' sc N (by positivity) (by positivity), tl, big]) _ (C * μ) size.over (by positivity)]

end Grand.Count
