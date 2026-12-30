import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Medians

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Real Finset
open Grand.Variety (late)

section Tower
variable {M : Type*} [CommMonoid M] (σ : M →* M) {A B : ℕ} {N G : M}

def tower (B : ℕ) (G : M) : ℕ → M | 0 => 1 | i + 1 => G * σ (tower B G i) ^ B

theorem tower_mono (h : N ∣ G) (l : A ≤ B) : ∀ {i j}, i ≤ j → tower σ A N i ∣ tower σ B G j
  | 0, _, _ => one_dvd _
  | _ + 1, _ + 1, le => mul_dvd_mul h (pow_dvd_pow_of_dvd_of_le (map_dvd σ (tower_mono h l (Nat.le_of_succ_le_succ le))) l)

theorem tower_dvd (p : 0 < B) : ∀ i, tower σ B G i ∣ tower σ 1 G i ^ B ^ i
  | 0 => one_dvd _
  | i + 1 => by
    rw [tower, tower, pow_one, mul_pow]
    exact mul_dvd_mul (dvd_pow_self _ (by positivity)) (by rw [pow_succ, pow_mul, ← map_pow σ _ (B ^ i)]; exact pow_dvd_pow_of_dvd (map_dvd σ (tower_dvd p i)) _)

theorem sum_steps {x y : ℕ → ℝ} {K : ℕ} {g : ℝ} (mx : Monotone x) (my : Monotone y) (h : ∀ i, x (i + (K + 1)) + y i + g ≤ x (i + 1) + y (i + (K + 2))) :
    ∃ b, ∀ a : ℕ, K * x a + a * g ≤ (K + 2) * y (a + (K + 2)) + b := by
  have shift (f : ℕ → ℝ) (i K) : ∑ l ∈ range K, f (i + 1 + l) = ∑ l ∈ range K, f (i + l) + f (i + K) - f i := by
    rw [← sum_range_succ (f <| i + ·), sum_range_succ']; simp [add_assoc, add_comm 1]
  have anti : Antitone fun i : ℕ => ∑ l ∈ range K, x (i + 1 + l) + i * g - ∑ l ∈ range (K + 2), y (i + l) := antitone_nat_of_succ_le fun i => by
    rw [shift x (i + 1), shift y, add_right_comm i 1 K, add_assoc i]; push_cast; linarith [h i]
  refine ⟨∑ l ∈ range K, x (0 + 1 + l) - ∑ l ∈ range (K + 2), y (0 + l), fun a => ?_⟩
  have u := card_nsmul_le_sum (range K) (x <| a + 1 + ·) (x a) fun _ _ => mx (by omega)
  have v := sum_le_card_nsmul (range (K + 2)) (y <| a + ·) (y (a + (K + 2))) fun _ m => my (by have := mem_range.1 m; omega)
  have w := anti a.zero_le
  simp only [card_range, nsmul_eq_mul] at u v w; push_cast at v w; linarith

end Tower

theorem exists_gains {𝓕 : Factor} (h : 𝓕.IsSharp) : ∃ C : ℕ, ∀ t > 0, ∃ V, 𝓕.𝒯 V ∧ 𝓕.H.Size V (C * t) ∧ 𝓕.H.Gains 𝓕.d C V t := 𝓕.upLow.low.imp fun C often t t0 => by
  obtain ⟨u, ⟨V, tame, v, g⟩, l⟩ := (often.and_eventually (eventually_ge_atTop t)).exists
  obtain ⟨s, rfl⟩ := mul_left_surjective₀ t0.ne' u
  replace l : 1 ≤ s := (le_mul_iff_one_le_right t0).1 l
  have s0 : 0 < s := by positivity
  refine ⟨_, h.flow (inv_pos.2 s0) tame, (v.flow 𝓕.stable.scales (inv_pos.2 s0)).mono (le_of_eq (by field_simp)), 𝓕.φ.over_flow _ v.over, t0, fun {X Λ K T} x p full two T0 small => ?_⟩
  have := g.le (T := s * T) (𝓕.φ.over_flow s x) p (by simpa) two (by positivity) <| by
    rw [Sizes.tilt_flow 𝓕.stable.scales _ s0 T0.le]; linear_combination s * small + K ^ C * l
  rw [← 𝓕.φ.hull_flow s, map_mul, 𝓕.φ.flow_flow s0 (inv_pos.2 s0), mul_inv_cancel₀ s0.ne', 𝓕.φ.flow_one]
  simpa only [mul_comm t, mul_div_mul_left _ _ s0.ne'] using this

theorem level_sharp {𝓕 : Factor} (h : 𝓕.IsSharp) {ε : ℝ} (z : 0 < ε) {B : ℕ} (B0 : 0 < B) :
    ∀ᶠ u in atTop, ∀ N, 𝓕.𝒯 N → ∃ b, ∀ a : ℕ, level 𝓕.k (𝓕.φ.run N (exp u) a ^ B ^ a) ≤ (𝓕.d + ε) * (a * u) + b := by
  obtain ⟨η, η0, η1, small⟩ := ((eventually_lt_nhds one_pos).and (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun η : ℝ => 𝓕.d + 2 * η) (g := fun η => (1 - η) * (𝓕.d + ε))
    (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨⟨p, c, amp⟩, C, le⟩ := And.intro (exists_amplifies η0) (h.le η0)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (C * log B / η)] with u u0 big N tame
  obtain ⟨b, le⟩ := le N tame _ (one_lt_exp_iff.2 u0)
  rw [← sub_pos] at η1
  have := amp.pos
  refine ⟨c + |C * log p + b + 2| / (1 - η), fun a => le_of_not_gt fun lt => ?_⟩
  have o := (𝓕.φ.over_run (h.size tame).choose_spec.over (exp u) a).pow (B ^ a)
  have pos : 0 ≤ level 𝓕.k (𝓕.φ.run N (exp u) a ^ B ^ a) - c := by grw [← lt, add_left_comm, add_sub_cancel_left]; positivity
  have h₁ := hull_div_mul_log_le (o.pow p) (exp_pos (level 𝓕.k (𝓕.φ.run N (exp u) a ^ B ^ a) - c))
  have h₂ := le a (B ^ a * p) (by positivity)
  rw [← above, log_exp] at h₁
  push_cast at h₂; rw [pow_mul, log_exp, log_mul (by positivity) (by positivity), log_pow] at h₂
  have h₃ := mul_lt_mul_of_pos_left lt η1
  rw [mul_add, mul_add, mul_div_cancel₀ _ η1.ne'] at h₃
  linarith [mul_le_mul_of_nonneg_right (amp.lo 𝓕.stable.rich o) pos, mul_le_mul_of_nonneg_left ((div_le_iff₀ η0).1 big) a.cast_nonneg, le_abs_self (C * log p + b + 2),
    mul_le_mul_of_nonneg_right small.le (mul_nonneg a.cast_nonneg u0.le)]

variable {J : Type} {𝓕 : J → Factor} (sharp : ∀ j, (𝓕 j).IsSharp)

def tame : Submonoid (∀ j, Sys (𝓕 j).F) := ⟨⟨{N | ∀ j, (𝓕 j).𝒯 (N j)}, fun a b j => (𝓕 j).upLow.mul (a j) (b j)⟩, fun j => (sharp j).one⟩

namespace Tame
variable {sharp} {X Y : tame sharp} {s t : ℝ}

theorem «over» (X : tame sharp) (j) : (X.1 j).Over (𝓕 j).k ⊤ := ((sharp j).size (X.2 j)).choose_spec.over

def flow (t : ℝ) : tame sharp →* tame sharp :=
  ⟨⟨fun X => ⟨fun j => (𝓕 j).φ.flow t.exp (X.1 j), fun j => (sharp j).flow t.exp_pos (X.2 j)⟩, by ext; simp⟩, fun _ _ => by ext; simp⟩

@[simp] theorem flow_apply (j) : (flow t X).1 j = (𝓕 j).φ.flow t.exp (X.1 j) := rfl
@[simp] theorem flow_zero : flow 0 X = X := by ext; simp
@[simp] theorem flow_flow : flow s (flow t X) = flow (s + t) X := by ext; simp [Scaling.flow_flow _ s.exp_pos t.exp_pos, exp_add]

theorem flow_tower (u : ℝ) (j) : ∀ a : ℕ, (flow (a * u - u) (tower (flow (-u)) 1 X a)).1 j = (𝓕 j).φ.run (X.1 j) (exp u) a
  | 0 => by simp [tower]
  | a + 1 => by
    rw [Scaling.run_succ, ← flow_tower u j a, tower, pow_one, mul_comm X, map_mul, flow_flow, ← exp_nat_mul]
    simp [add_mul, sub_eq_add_neg]

def Size (X : tame sharp) (s : ℝ) : Prop := ∀ j, (𝓕 j).H.Size (X.1 j) s

theorem Size.mono (x : Size X s) (l : s ≤ t) : Size X t := fun j => (x j).mono l
theorem Size.mul (x : Size X s) (y : Size Y t) : Size (X * Y) (s + t) := fun j => (x j).mul (y j)
theorem Size.pow (x : Size X s) (p : ℕ) : Size (X ^ p) (p * s) := fun j => (x j).pow p
theorem Size.flow (x : Size X s) (t) : Size (flow t X) (t.exp * s) := fun j => (x j).flow (𝓕 j).stable.scales t.exp_pos

variable [Fintype J] {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Powers.Flow k} (𝓚 : Compositum 𝓕 φ)

theorem exists_size (X : tame sharp) : ∃ s ≥ 0, Size X s := ((eventually_ge_atTop 0).and (eventually_all.2 fun j =>
  let ⟨s, h⟩ := (sharp j).size (X.2 j); (eventually_ge_atTop s).mono fun _ => h.mono)).exists

def inner (X : tame sharp) : ℝ := level k (𝓚.prod X)

def outer (X : tame sharp) : ℝ := ∑ j, level (𝓕 j).k (X.1 j)

@[simp] theorem inner_flow : inner 𝓚 (flow t X) = inner 𝓚 X := by
  simp only [inner, level, above, show 𝓚.prod (flow t X) = _ from (𝓚.flow_prod t.exp_pos X).symm, φ.hull_flow t.exp_pos]

@[simp] theorem outer_flow : outer (flow t X) = outer X := by simp only [outer, level, above, flow_apply, Scaling.hull_flow]

theorem outer_mono : X ∣ Y → outer X ≤ outer Y | ⟨Z, e⟩ => e ▸ sum_le_sum fun j _ => level_le_mul (𝓕 j).stable.rich («over» X j) («over» Z j)

variable [Complete Ω] {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R))

theorem inner_mono (r : k.Rich) : X ∣ Y → inner 𝓚 X ≤ inner 𝓚 Y
  | ⟨Z, e⟩ => by simpa only [inner, e, Submonoid.coe_mul, map_mul] using level_le_mul r (𝓚.over_prod («over» X)) (𝓚.over_prod («over» Z))

variable (sharp) in
theorem exists_step : ∃ B > (0 : ℕ), ∃ C ≥ (0 : ℝ), ∀ s, ∃ c, ∀ᶠ t : ℝ in atTop, ∃ V O : tame sharp, Size V (C * t.exp) ∧ Size O 1 ∧ ∀ S T, Size S s → S ∣ T → V ∣ T →
    inner 𝓚 T + outer S + (∑ j, ((𝓕 j).d : ℝ) - 𝓢.D) * t ≤ inner 𝓚 ((O * S) ^ B) + outer (T ^ B) + c := by
  obtain ⟨⟨p, c, amp⟩, P, c₁, ruzsa⟩ := And.intro (exists_amplifies (η := 1 / 8) (by norm_num)) (exists_level_prod 𝓢.rich 𝓚)
  choose C gains using fun j => exists_gains (sharp j)
  obtain ⟨A, A0, big⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => eventually_ge_atTop (C j : ℝ))).exists
  obtain ⟨c₂, stable⟩ := exists_level_le 𝓢.rich 𝓚 sharp 𝓢 amp ((p * P * P : ℕ) * A)
  refine ⟨p + p * P * P * p + (2 * p * P + 1) * P, by have := amp.pos; omega, A, A0, fun s => ?_⟩
  choose c₃ gain using fun j => amp.gains (𝓕 j).stable.rich (𝓕 j).H (𝓕 j).d (C j) s
  refine ⟨c₁ + c₂ + ∑ j, c₃ j, (tendsto_exp_atTop.eventually stable).mono fun t stable => ?_⟩
  choose V mem v g using fun j => gains j _ t.exp_pos
  lift V to tame sharp using mem
  replace v : Size V (A * t.exp) := fun j => (v j).mono (by grw [big j])
  obtain ⟨O, o, mem, le⟩ := stable _ ((v.pow (p * P * P)).mono (mul_assoc ..).ge)
  lift O to tame sharp using mem
  refine ⟨V, O, v, o, fun S T size a b => ?_⟩
  have h₁ : inner 𝓚 T + outer ((S * V) ^ p) ≤ inner 𝓚 ((((S * V) ^ p) ^ P) ^ P) + outer ((((S * V) ^ p) ^ P * T) ^ P) + c₁ := ruzsa _ _ («over» ((S * V) ^ p)) («over» T)
  have h₂ : inner 𝓚 (V ^ (p * P * P) * S ^ (p * P * P)) ≤ inner 𝓚 ((O * S ^ (p * P * P)) ^ p) + 𝓢.D * t + c₂ := by
    simpa only [← map_mul, ← map_pow, log_exp] using! le _ (𝓚.over_prod («over» (S ^ (p * P * P))))
  have h₃ : outer S + (∑ j, ((𝓕 j).d : ℝ)) * t ≤ outer ((S * V) ^ p) + ∑ j, c₃ j := by
    simpa only [sum_add_distrib, log_exp, sum_mul] using! sum_le_sum (s := univ) fun j _ => gain j _ _ _ (size j) (g j)
  rw [← mul_pow, mul_comm V, pow_mul, pow_mul] at h₂
  grw [← inner_mono 𝓚 𝓢.rich (X := (O * S ^ (p * P * P)) ^ p) (Y := (O * S) ^ _), ← outer_mono (X := (((S * V) ^ p) ^ P * T) ^ P) (Y := T ^ _)]
  · linarith
  · refine (pow_dvd_pow_of_dvd (mul_dvd_mul_right (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (mul_dvd_mul a b) _) _) _) _).trans ?_
    simp only [← sq, ← pow_mul, ← pow_succ]; exact pow_dvd_pow _ (by omega)
  · rw [mul_pow, mul_pow, ← pow_mul]; exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))

theorem inner_run_le {ε : ℝ} (z : 0 < ε) : ∀ᶠ u in atTop, ∀ N : tame sharp, ∃ b, ∀ a : ℕ, inner 𝓚 (tower (flow (-u)) 1 N a) ≤ (𝓢.D + ε) * (a * u) + b := by
  obtain ⟨B, B0, C, C0, step⟩ := exists_step sharp 𝓚 𝓢
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt z (Fintype.card J)
  filter_upwards [eventually_all.2 fun j => level_sharp (sharp j) η0 B0, eventually_gt_atTop 0, tendsto_exp_atTop.eventually_ge_atTop (2 * B : ℝ)] with u grows u0 big N
  obtain ⟨s, s0, size⟩ := exists_size N
  replace big : B * exp (-u) ≤ 1 / 2 := by rw [exp_neg, mul_inv_le_iff₀ u.exp_pos]; linarith
  obtain ⟨c, step⟩ := step (2 * (C + 1 + s))
  set d := ∑ j, ((𝓕 j).d : ℝ) with ed
  obtain ⟨K, ⟨V, O, v, o, step⟩, K0, long⟩ := ((((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const u0).eventually step).and <|
    (eventually_gt_atTop 0).and <| (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (sub_pos.2 small) u0)).eventually_ge_atTop ((d + 𝓢.D + 2 * (Fintype.card J * η)) * u + c)).exists
  dsimp only [Function.comp] at v step
  let G := flow (-((K + 1 : ℕ) * u)) V * flow (-u) O ^ B * N
  let T := tower (flow (-u)) B G
  have sizes : ∀ i, Size (T i) (2 * (C + 1 + s)) := Nat.rec (fun _ => Sizes.Size.one.mono (by positivity)) fun i ih =>
    ((((v.flow _).mul ((o.flow _).pow B)).mul size).mul ((ih.flow _).pow B)).mono <| by
      rw [mul_left_comm (exp _), ← exp_add, neg_add_cancel, exp_zero]; linear_combination (1 + 2 * (C + 1 + s)) * big
  have next i : flow (-u) (T i) ^ B ∣ T (i + 1) := dvd_mul_left ..
  have later i (l : ℕ) : flow (-(l * u)) (T i) ∣ T (i + l) := by
    induction l with
    | zero => simp
    | succ l ih => exact .trans (by simpa [add_mul] using map_dvd (flow (-u)) ih) ((dvd_pow_self _ B0.ne').trans (next (i + l)))
  obtain ⟨b₁, sum⟩ := sum_steps (x := (inner 𝓚 <| T ·)) (y := (outer <| T ·)) (K := K) (g := (d - 𝓢.D) * ((K + 1 : ℕ) * u) - c)
    (fun _ _ l => inner_mono 𝓚 𝓢.rich (tower_mono _ dvd_rfl le_rfl l)) (fun _ _ l => outer_mono (tower_mono _ dvd_rfl le_rfl l)) fun i => by
      have h₁ := step (T i) (flow ((K + 1 : ℕ) * u) (T (i + (K + 1)))) (sizes i)
        (by simpa only [flow_flow, add_neg_cancel, flow_zero] using map_dvd (flow ((K + 1 : ℕ) * u)) (later i (K + 1)))
        (by simpa only [flow_flow, add_neg_cancel, flow_zero] using map_dvd (flow ((K + 1 : ℕ) * u)) (show _ ∣ T (i + (K + 1)) from ((dvd_mul_right ..).mul_right _).mul_right _))
      have h₂ := inner_mono 𝓚 𝓢.rich (show flow (-u) O ^ B * _ ∣ T (i + 1) from mul_dvd_mul_right ((dvd_mul_left ..).mul_right _) _)
      have h₃ := outer_mono (next (i + (K + 1)))
      rw [← mul_pow, ← map_mul] at h₂
      simp only [← map_pow, inner_flow, outer_flow, add_assoc i] at h₁ h₂ h₃
      linarith
  choose b₂ grows using fun j => grows j _ (G.2 j)
  have up (i : ℕ) : outer (T i) ≤ (d + Fintype.card J * η) * (i * u) + ∑ j, b₂ j := by
    grw [outer_mono (tower_dvd _ B0 i), ← outer_flow (t := i * u - u), map_pow]
    refine (sum_le_sum fun j _ => (flow_tower (X := G) u j i ▸ grows j i :)).trans ?_
    simp [sum_add_distrib, ← sum_mul, ed]
  refine ⟨((K + 2) * ((d + Fintype.card J * η) * ((K + 2) * u) + ∑ j, b₂ j) + b₁) / K, fun a => le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 K0)⟩
  grw [mul_add, mul_div_cancel₀ _ (by positivity), inner_mono 𝓚 𝓢.rich (show _ ∣ T a from tower_mono _ (dvd_mul_left ..) B0 le_rfl)]
  have h₁ := sum a
  have h₂ := up (a + (K + 2))
  push_cast at h₁ h₂
  linear_combination h₁ + (K + 2 : ℝ) * h₂ + (a : ℝ) * long

end Tame

include sharp in
theorem le_dim_of_run [Fintype J] {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {φ : Powers.Flow k} {𝓚 : Compositum 𝓕 φ} {R} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R))
    {N : ∀ j, Sys (𝓕 j).F} {q e b : ℝ} (mem : ∀ j, (𝓕 j).𝒯 (N j)) (q1 : 1 < q) (h : ∀ᶠ a : ℕ in atTop, e * (a * log q) ≤ level k (𝓚.prod fun j => (𝓕 j).φ.run (N j) q a) + b) : e ≤ 𝓢.D := by
  refine le_of_forall_pos_le_add fun ε z => not_lt.1 fun lt => ?_
  have ⟨q0, lq⟩ := And.intro (one_pos.trans q1) (log_pos q1)
  obtain ⟨s, le, s0⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const lq).eventually (Tame.inner_run_le (sharp := sharp) 𝓚 𝓢 z)).and (eventually_gt_atTop 0)).exists
  obtain ⟨X, eq⟩ : ∃ X : tame sharp, ∀ j, X.1 j = (𝓕 j).φ.run (N j) q s :=
    ⟨⟨fun j => (𝓕 j).φ.run (N j) q s, fun j => prod_induction _ _ (fun _ _ => (𝓕 j).upLow.mul) (sharp j).one fun _ _ => (sharp j).flow (by positivity) (mem j)⟩, fun _ => rfl⟩
  obtain ⟨b', le⟩ := le X
  obtain ⟨a, big, this⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < (e - (𝓢.D + ε)) * (s * log q) by have := sub_pos.2 lt; positivity)).eventually_gt_atTop
    (b + b')).and ((tendsto_id.const_mul_atTop' s0).eventually h)).exists
  specialize le a
  rw [← Tame.inner_flow (t := a * (s * log q) - s * log q), Tame.inner, show Subtype.val _ = _ from funext fun j => Tame.flow_tower (X := X) (s * log q) j a] at le
  simp only [eq, exp_nat_mul, exp_log q0, Scaling.run_run _ q0, id] at le this
  push_cast at this; linarith

end FormsAsCovers.Powers.Shtuka
