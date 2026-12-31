import Gln.GaussianModel.AllRanks.CountingFunctions.LayerExtraction
import Gln.GaussianModel.AllRanks.CountingFunctions.RoughBase

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {φ : Scaling k} {H : Sizes k} {𝒰 : Ultrafilter I} {d : ℕ} {η θ : ℝ}

variable (H) in
theorem saturate (𝓛 : Finset ℝ) (g : I → Sys Ω → ℤ → ℝ → ℝ) (h : ∀ᶠ n in 𝒰, ∀ N : Sys Ω, N.Over k ⊤ → ∀ a ≥ 0, ∀ Λ ∈ 𝓛,
      g n N a Λ ∈ Set.Icc 0 Λ ∧ (∀ b ≥ a, g n N b Λ ≤ g n N a Λ) ∧ ∀ Z : Sys Ω, Z.Over k ⊤ → g n N a Λ ≤ g n (N * Z) a Λ) (θ0 : 0 < θ) :
    ∃ δ > 0, ∀ w : ℕ, ∃ᶠ c : ℤ in atTop, ∀ᶠ n in 𝒰, ∃ N : Sys Ω, N.Over k ⊤ ∧ H.tilt N (2 ^ (c + w)) ≤ 2 ^ c ∧ ∀ a ∈ Icc c (c + w), ∀ Λ ∈ 𝓛,
      g n N c Λ < g n N a Λ + θ ∧ ∀ Z : Sys Ω, Z.Over k ⊤ → H.tilt Z (2 ^ a) ≤ δ * 2 ^ a → g n (N * Z) a Λ < g n N a Λ + θ := by
  let A (x : ℝ) := ∃ δ > 0, ∀ᶠ a : ℤ in atTop, ∀ᶠ n in 𝒰, ∀ N : Sys Ω, N.Over k ⊤ → H.tilt N (2 ^ a) ≤ δ * 2 ^ a → ∑ Λ ∈ 𝓛, g n N a Λ ≤ x
  obtain ⟨x, ⟨δ, δ0, up⟩, not⟩ : ∃ x, A x ∧ ¬A (x - θ) := by
    have top : A (∑ Λ ∈ 𝓛, Λ) := ⟨1, one_pos, (eventually_ge_atTop 0).mono fun a z => h.mono fun n h N o _ => sum_le_sum fun Λ m => (h N o a z Λ m).1.2⟩
    have bdd : BddBelow {x | A x} := ⟨0, fun x ⟨δ, δ0, e⟩ => by
      obtain ⟨a, z, e⟩ := ((eventually_ge_atTop 0).and e).exists
      obtain ⟨n, h, e⟩ := (h.and e).exists
      exact (sum_nonneg fun Λ m => (h 1 .one a z Λ m).1.1).trans (e 1 .one (by rw [H.tilt_one] <;> positivity))⟩
    obtain ⟨x, m, lt⟩ := Real.lt_sInf_add_pos (s := {x | A x}) ⟨_, top⟩ θ0
    exact ⟨x, m, fun m => by linarith [csInf_le bdd m]⟩
  refine ⟨δ / 3, by positivity, fun w small => not ⟨min (δ / 3) 1 / 2 ^ w, by positivity, ?_⟩⟩
  rw [← map_add_atTop_eq (w : ℤ), eventually_map]
  filter_upwards [small, eventually_forall_ge_atTop.2 up, eventually_ge_atTop 0] with c small up c0
  filter_upwards [Ultrafilter.eventually_not.2 small, h, (eventually_all_finset (Icc c (c + w))).2 fun a m => up a (mem_Icc.1 m).1] with n small h up N o le
  rw [show min (δ / 3) 1 / 2 ^ w * 2 ^ (c + w) = min (δ / 3) 1 * 2 ^ c by rw [zpow_add₀ two_ne_zero, zpow_natCast]; field_simp] at le
  by_contra! big
  refine small ⟨N, o, le.trans (mul_le_of_le_one_left (by positivity) (min_le_right ..)), fun a m Λ mem => ?_⟩
  have ⟨lo, hi⟩ := mem_Icc.1 m
  have tl {a} (lo : c ≤ a) (hi : a ≤ c + w) : H.tilt N (2 ^ a) ≤ δ / 3 * 2 ^ a :=
    (H.tilt_mono N (by positivity) (zpow_le_zpow_right₀ one_le_two hi)).trans (le.trans (by gcongr <;> simp))
  have key {f : ℝ → ℝ} (s : ∑ Λ ∈ 𝓛, f Λ ≤ x) (l : ∀ Λ ∈ 𝓛, g n N a Λ ≤ f Λ) : f Λ < g n N a Λ + θ := by
    have := single_le_sum (f := fun Λ => f Λ - g n N a Λ) (fun Λ m => sub_nonneg.2 (l Λ m)) mem
    rw [sum_sub_distrib] at this
    linarith [sum_le_sum fun Λ m => (h N o a (c0.trans lo) Λ m).2.1 _ hi]
  refine ⟨key (up c (by simp) N o ((tl le_rfl (by simp)).trans (by gcongr; linarith))) fun Λ m => (h N o c c0 Λ m).2.1 _ lo,
    fun Z z t => key (up a m _ (o.mul z) ?_) fun Λ m => (h N o a (c0.trans lo) Λ m).2.2 Z z⟩
  linarith [H.tilt_mul_le_two (T := 2 ^ a) o z (by positivity), tl lo hi]

variable (φ H d) in
structure IsPad (B : Sys Ω) (η δ K : ℝ) (𝒵 : Set (Sys Ω)) (c b : ℤ) (P : Sys Ω) (κ : ℝ) : Prop where
  «over» : P.Over k ⊤
  pos : 0 < κ
  small : H.tilt P (2 ^ b) ≤ K * 2 ^ c
  lo : ∀ a ∈ Icc c b, (1 - η) * ((2 ^ a) ^ d * κ) ≤ (P * φ.box B c a).hull k ((2 ^ a) ^ d * κ)
  hi : ∀ a ∈ Icc c b, ∀ Z ∈ 𝒵, Z.Over k ⊤ → H.tilt Z (2 ^ a) ≤ δ * 2 ^ a →
    (P * φ.box B c a * Z).hull k (η⁻¹ * ((2 ^ a) ^ d * κ)) ≤ (1 + η) * ((2 ^ a) ^ d * κ)

theorem IsPad.of_flow {B P : Sys Ω} {δ K κ : ℝ} {𝒵} {c b e : ℤ} (s : ∀ h ∈ H, φ.Scales h)
    (h : IsPad φ H d B η δ K (φ.flow (2 ^ e) '' 𝒵) (e + c) (e + b) P κ) : ∃ P κ, IsPad φ H d B η δ K 𝒵 c b P κ := by
  have p : (0 : ℝ) < 2 ^ e := by positivity
  obtain ⟨Q, o, rfl⟩ : ∃ Q : Sys Ω, Q.Over k ⊤ ∧ φ.flow (2 ^ e) Q = P :=
    ⟨_, φ.over_flow (2 ^ e)⁻¹ h.over, by rw [φ.flow_flow p (by positivity), mul_inv_cancel₀ p.ne', φ.flow_one]⟩
  have tl (X : Sys Ω) (a : ℤ) : H.tilt (φ.flow (2 ^ e) X) (2 ^ (e + a)) = 2 ^ e * H.tilt X (2 ^ a) := by
    rw [zpow_add₀ two_ne_zero, Sizes.tilt_flow s X p (by positivity)]
  have un (a : ℤ) : (2 ^ (e + a)) ^ d * κ = (2 ^ a) ^ d * ((2 ^ e) ^ d * κ) := by rw [zpow_add₀ two_ne_zero]; ring
  have := h.pos
  refine ⟨Q, (2 ^ e) ^ d * κ, o, by positivity, le_of_mul_le_mul_left ?_ p, fun a m => ?_, fun a m Z mem z t => ?_⟩
  · rw [← tl]; exact h.small.trans_eq (by rw [zpow_add₀ two_ne_zero]; ring)
  · simpa only [un, ← φ.flow_box, ← map_mul, φ.hull_flow] using h.lo (e + a) (by simpa using m)
  · simpa only [un, ← φ.flow_box, ← map_mul, φ.hull_flow] using h.hi (e + a) (by simpa using m) _ ⟨Z, mem, rfl⟩ (φ.over_flow _ z)
      (by rw [tl, zpow_add₀ two_ne_zero]; linear_combination 2 ^ e * t)

variable [Complete Ω] {B : I → Sys Ω} (r : Rough φ H 𝒰 d B)
include r

theorem Rough.exists_saturated : ∃ u > 0, ∃ G > 0, ∃ K, ∀ 𝓛 : Finset ℝ, (∀ Λ ∈ 𝓛, 0 ≤ Λ) → ∀ θ > 0, ∃ δ > 0, ∀ᶠ w : ℕ in atTop, ∃ c : ℤ, ∀ᶠ n in 𝒰,
    ∀ 𝒵 : Set (Sys Ω), 𝒵.Finite → ∃ (X : Sys Ω) (κ : ℝ), let U (a : ℤ) := (2 ^ a) ^ d * κ
      X.Over k ⊤ ∧ 0 < κ ∧ H.tilt X (2 ^ (c + w)) ≤ K * 2 ^ c ∧ 3 / 4 ≤ X.hull k (4 * u * U c) / (4 * u * U c) ∧ X.hull k (G * U c) / (G * U c) ≤ 1 / 4 ∧
      ∀ a ∈ Icc c (c + w), ∀ Λ ∈ 𝓛, X.hull k (Λ * U c) / U c ≤ (X * φ.box (B n) c a).hull k (Λ * U a) / U a + θ ∧
        ∀ Z ∈ 𝒵, Z.Over k ⊤ → H.tilt Z (2 ^ a) ≤ δ * 2 ^ a →
          (X * φ.box (B n) c a * Z).hull k (Λ * U a) / U a ≤ (X * φ.box (B n) c a).hull k (Λ * U a) / U a + θ := by
  obtain ⟨𝒯, u⟩ := r.upLow
  obtain ⟨K, K1, h⟩ := u.exists_rough r.rich
  choose X κ size pos full few using h
  obtain ⟨s, s0, box⟩ := r.bounded.exists_box r.scales
  obtain ⟨C, gains⟩ := r.gains
  obtain ⟨𝒱, late⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (Sys Ω)))
  have U0 (a : ℤ) (i) : 0 < (2 ^ a) ^ d * κ i := by have := pos i; positivity
  let g (n) (N : Sys Ω) (a : ℤ) := hullIn k 𝒱 (fun i => X i * (N * φ.box (B n) 0 a)) fun i => (2 ^ a) ^ d * κ i
  have ov {n} {N : Sys Ω} (b : (B n).Over k ⊤) (o : N.Over k ⊤) (a i) : (X i * (N * φ.box (B n) 0 a)).Over k ⊤ := (size i).over.mul (o.mul (φ.over_box b _ _))
  have lim {n} {N : Sys Ω} (b : (B n).Over k ⊤) (o : N.Over k ⊤) (a) {Λ} (l : 0 ≤ Λ) := tendsto_hullIn (𝒰 := 𝒱) (.of_forall (ov b o a)) (U0 a) l
  refine ⟨(1 / (4 ^ C * (1 + K))) ^ d / 4, by positivity, K * (K * (2 + 2 * s)) ^ d, by positivity, K + 2 * (1 + 2 * s), fun 𝓛 p θ θ0 => ?_⟩
  obtain ⟨δ, δ0, h⟩ := saturate (𝒰 := 𝒰) H 𝓛 g (by
    filter_upwards [r.bounded.systems, r.size_le] with n b rank N o a a0 Λ m
    have l := p Λ m
    refine ⟨⟨hullIn_nonneg (.of_forall (ov b o a)) (U0 a) l, hullIn_le (.of_forall (ov b o a)) (U0 a) l⟩,
      fun a' le => le_of_tendsto_of_tendsto' (lim b o a' l) (lim b o a l) fun i => ?_,
      fun Z z => le_of_tendsto_of_tendsto' (lim b o a l) (lim b (o.mul z) a l) fun i => ?_⟩
    · have := pos i
      have h := hull_mul_le_of_size r.rich (ov b o a i) (φ.over_box b a a') (φ.size_box rank le) (mul_nonneg l (U0 a i).le)
      rw [mul_assoc (X i), mul_assoc N, φ.box_mul_box _ a0 le, div_pow] at h
      rw [div_le_iff₀ (U0 _ _)]; convert h using 1
      · congr 1; field_simp
      · field_simp
    · exact div_le_div_of_nonneg_right ((Sys.hull_le_mul r.rich (ov b o a i).source z (mul_nonneg l (U0 a i).le)).trans_eq (by congr 1; ac_rfl)) (U0 a i).le) θ0
  refine ⟨δ, δ0, ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (K * (2 + 2 * s))).mono fun w wide => ?_⟩
  obtain ⟨a₀, gains⟩ := eventually_atTop.1 gains
  obtain ⟨c, h, big⟩ := ((h w).and_eventually (eventually_ge_atTop (a₀ : ℤ))).exists
  have c0 : 0 ≤ c := by omega
  have c1 : (1 : ℝ) ≤ 2 ^ c := one_le_zpow₀ one_le_two c0
  replace gains : ∀ᶠ n in 𝒰, H.Gains d C (φ.box (B n) 0 c) (2 ^ c) := by lift c to ℕ using c0; simpa using gains c (by omega)
  use c
  filter_upwards [h, gains, r.bounded.systems, box 0 c (2 ^ (c + w)) (by positivity)] with n ⟨N, o, tl, h⟩ gains b box 𝒵 fin
  replace tl : H.tilt (N * φ.box (B n) 0 c) (2 ^ (c + w)) ≤ (1 + 2 * s) * 2 ^ c := by
    linarith [H.tilt_mul_le_two (T := 2 ^ (c + w)) o box.1 (by positivity), box.2]
  have near := (eventually_all_finset (Icc c (c + w))).2 fun a m => (eventually_all_finset 𝓛).2 fun Λ mem =>
    ((lim b o c (p Λ mem)).eventually_lt ((lim b o a (p Λ mem)).add_const θ) (h a m Λ mem).1).and <| fin.eventually_all.2 fun Z _ =>
      eventually_imp_distrib_left.2 fun z => eventually_imp_distrib_left.2 fun t =>
        (lim b (o.mul z) a (p Λ mem)).eventually_lt ((lim b o a (p Λ mem)).add_const θ) ((h a m Λ mem).2 Z z t)
  obtain ⟨i, near, mem⟩ := (near.and (late (eventually_ge_atTop {N * φ.box (B n) 0 c}))).exists
  have := pos i
  refine ⟨_, κ i, ov b o c i, pos i, ?_, ?_, ?_, fun a m Λ mem => ?_⟩ <;> try dsimp only
  · linear_combination H.tilt_mul_le_two (T := 2 ^ (c + w)) (size i).over (o.mul box.1) (by positivity) + (size i).le (T := 2 ^ (c + w)) (by positivity) +
      2 * tl + K * c1
  · have h := (gains.mul_right r.rich o).le (K := 4) (T := 4 ^ C * (1 + K)) (size i).over (pos i) (full i) (by norm_num) (by positivity)
      (by gcongr; exact (size i).le (by positivity))
    rw [le_div_iff₀ (by positivity), mul_comm N]; convert h using 2 <;> ring
  · have h := few i _ (singleton_subset_iff.1 mem) (o.mul box.1) (K * (2 + 2 * s) * 2 ^ c) (by positivity) (by
      have := H.tilt_mono (N * φ.box (B n) 0 c) (T := K * (2 + 2 * s) * 2 ^ c) (T' := 2 ^ (c + w)) (by positivity)
        (by rw [add_comm c, zpow_add₀ two_ne_zero, zpow_natCast]; gcongr ?_ * _)
      linear_combination K * (this + tl + c1))
    rw [div_le_iff₀ (by positivity)]; rw [mul_pow _ (2 ^ c)] at h; convert h using 1
    · congr 1; ring
    · ring
  · have e : X i * (N * φ.box (B n) 0 c) * φ.box (B n) c a = X i * (N * φ.box (B n) 0 a) := by
      rw [mul_assoc, mul_assoc, φ.box_mul_box _ c0 (mem_Icc.1 m).1]
    rw [e]
    exact ⟨(near a m Λ mem).1.le, fun Z zm z t => by rw [mul_assoc (X i), mul_right_comm N]; exact ((near a m Λ mem).2 Z zm z t).le⟩

theorem Rough.exists_isPad (η0 : 0 < η) (η1 : η ≤ 1) : ∃ δ > 0, ∃ K, ∀ᶠ w : ℕ in atTop, ∀ c : ℤ, ∀ᶠ n in 𝒰, ∀ 𝒵 : Set (Sys Ω), 𝒵.Finite →
    ∃ P κ, IsPad φ H d (B n) η δ K 𝒵 c (c + w) P κ := by
  obtain ⟨u, u0, G, G0, K, h⟩ := r.exists_saturated
  obtain ⟨q, eq⟩ : ∃ q, q = 1 + η / 2 := ⟨_, rfl⟩
  have q1 : 1 < q := by linarith
  obtain ⟨J, big⟩ := pow_unbounded_of_one_lt (G / u) q1
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (a := η / 2 * u) (by positivity) (8 * J)
  obtain ⟨δ, δ0, h⟩ := h ((range J).biUnion fun j => {q ^ j * u, η⁻¹ * (q ^ j * u)})
    (by simp only [mem_biUnion, mem_insert, mem_singleton]; rintro _ ⟨j, -, rfl | rfl⟩ <;> positivity) θ θ0
  refine ⟨δ, δ0, 4 * J * K, h.mono fun w ⟨c, h⟩ c' => ?_⟩
  filter_upwards [h, r.bounded.systems, r.size_le] with n h b rank 𝒵 fin
  obtain ⟨X, κ, x, κ0, tl, lo, hi, near⟩ := h _ (fin.image (φ.flow (2 ^ (c - c'))))
  obtain ⟨j, lt, P, o, tp, layer⟩ := exists_layer (J := J) r.rich H x (by positivity) u0 q1.le lo
    ((hull_div_anti (by positivity) (by gcongr ?_ * _; exact ((div_lt_iff₀ u0).1 big).le)).trans hi)
  replace small : 8 * J * θ ≤ η / 2 * (q ^ j * u) := small.le.trans (by gcongr _ * ?_; exact le_mul_of_one_le_left u0.le (one_le_pow₀ q1.le))
  have key (a) (m : a ∈ Icc c (c + w)) := layer _ ((2 ^ a) ^ d * κ) θ (φ.over_box b c a) (by positivity) θ0.le
    ((φ.size_box rank (mem_Icc.1 m).1).trans_eq (by rw [div_pow]; field_simp)) (near a m _ (mem_biUnion.2 ⟨j, mem_range.2 lt, by simp⟩)).1
  refine IsPad.of_flow (e := c - c') (P := P) (κ := q ^ j * u * κ) r.scales ?_
  rw [← add_assoc, sub_add_cancel]
  refine ⟨o, by positivity, (tp _ (by positivity)).trans (by linear_combination (4 * J : ℝ) * tl), fun a m => ?_, fun a m Z mem z t => ?_⟩
  · rw [mul_left_comm _ (q ^ j * u)]
    have : 0 ≤ η * (q ^ j * u) := by positivity
    linear_combination (key a m).1 + (2 ^ a) ^ d * κ * (small / 2 + 3 / 4 * this)
  · have := (key a m).2 Z (η⁻¹ * (q ^ j * u)) z (le_mul_of_one_le_left (by positivity) ((one_le_inv₀ η0).2 η1))
      ((near a m _ (mem_biUnion.2 ⟨j, mem_range.2 lt, by simp⟩)).2 Z mem z t)
    rw [mul_left_comm _ (q ^ j * u), ← mul_assoc η⁻¹]
    linear_combination this + (2 ^ a) ^ d * κ * (small + q ^ j * u * eq.le)

end Grand.Count
