import Gln.GaussianModel.AllRanks.CountingFunctions.HullLimits
import Gln.GaussianModel.MaassForms.Variety.Degree.Block

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {α : Type*} {φ : Scaling k} {H H' : Sizes k} {T T' s s' t c : ℝ}

theorem tendsto_two_zpow : Tendsto (fun c : ℤ => (2 : ℝ) ^ c) atBot (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
  ⟨by simpa [Function.comp_def] using (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_intCast_atBot_iff.2 tendsto_id),
    .of_forall fun _ => Set.mem_Ioi.2 (by positivity)⟩

theorem eventually_mul_zpow_le (s : ℝ) (p : 0 < t) : ∀ᶠ c : ℤ in atBot, s * 2 ^ c ≤ t :=
  ((tendsto_two_zpow.mono_right nhdsWithin_le_nhds).const_mul s).eventually_le_const (by simpa)

theorem eventually_le_mul_zpow (s : ℝ) (p : 0 < t) : ∀ᶠ c : ℤ in atTop, s ≤ t * 2 ^ c :=
  (tendsto_neg_atTop_atBot.eventually (eventually_mul_zpow_le s p)).mono fun c h => by rwa [zpow_neg, mul_inv_le_iff₀ (by positivity)] at h

theorem Scaling.Scales.tilt {h : Height k ⊤} (e : φ.Scales h) (X : Sys Ω) (p : 0 < t) (l : 0 ≤ T) : h.tilt (φ.flow t X) (t * T) = t * h.tilt X T := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have i (N A : Ω.Sub Unit) : h.emb N ⊓ h.emb A = h.emb (N ⊓ A) := (h.emb.map_inf trivial trivial).symm
  rw [φ.flow_sys, h.tilt_sys trivial trivial, h.tilt_sys trivial trivial, i, i, ← (φ.emb t).toHom.map_inf, ← mul_div_assoc]
  exact congr($(e _ p l) / $((φ.emb t).toEmb.excess_hom_eq N A))

namespace Sizes

section
variable (H) {X Y K B : Sys Ω}

theorem tilt_nonneg (X : Sys Ω) (l : 0 ≤ T) : 0 ≤ H.tilt X T := sum_nonneg fun h _ => h.tilt_nonneg X l

@[gcongr] theorem tilt_mono (X : Sys Ω) (l : 0 ≤ T) (le : T ≤ T') : H.tilt X T ≤ H.tilt X T' := sum_le_sum fun h _ => h.tilt_mono X l le

theorem le_tilt {h} (m : h ∈ H) (X : Sys Ω) (l : 0 ≤ T) : h.tilt X T ≤ H.tilt X T := single_le_sum (fun h _ => h.tilt_nonneg X l) m

variable {H} in
theorem tilt_subset (le : H ⊆ H') (X : Sys Ω) (l : 0 ≤ T) : H.tilt X T ≤ H'.tilt X T :=
  sum_le_sum_of_subset_of_nonneg le fun h _ _ => h.tilt_nonneg X l

@[simp] theorem tilt_zero (X : Sys Ω) : H.tilt X 0 = 0 := by simp [tilt]

theorem tilt_one (l : 0 ≤ T) : H.tilt 1 T = 0 := sum_eq_zero fun h _ => h.tilt_one l

theorem tilt_le_card (x : X.Over k ⊤) (l : 0 ≤ T) : H.tilt X T ≤ #H * T := by
  simpa [tilt] using sum_le_card_nsmul H _ _ fun h _ => h.tilt_le_self x l

theorem tilt_scale (X : Sys Ω) (l : 0 ≤ T) (c1 : 1 ≤ c) : H.tilt X (c * T) ≤ c * H.tilt X T := by
  rw [tilt, tilt, mul_sum]
  refine sum_le_sum fun h _ => ?_
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' l (h.emb (X.source ⊓ X.kernel))
  rw [Height.tilt, Height.tilt, ← mul_div_assoc, ← e]
  exact div_le_div_of_nonneg_right ((tiltHt_le (by positivity) b _).trans (by nlinarith [Degrees.ht_nonneg b])) X.rank_nonneg

theorem tilt_div_anti (X : Sys Ω) (p : 0 < T) (l : T ≤ T') : H.tilt X T' / T' ≤ H.tilt X T / T := by
  have := H.tilt_scale X p.le ((one_le_div p).2 l)
  rw [div_mul_cancel₀ _ p.ne'] at this
  rw [div_le_iff₀ (p.trans_le l)]; exact this.trans_eq (by ring)

theorem tilt_le_max (X : Sys Ω) (l : 0 ≤ T) : H.tilt X T ≤ max T 1 * H.tilt X 1 :=
  (H.tilt_mono X l (by simp)).trans (H.tilt_scale X zero_le_one (le_max_right ..))

theorem tilt_mul_le (x : X.Over k ⊤) (y : Y.Over k ⊤) (l : 0 ≤ T) : H.tilt (X * Y) T ≤ H.tilt X T + H.tilt Y T + H.tilt X T * H.tilt Y T / T := by
  have e (h) (m : h ∈ H) : h.tilt (X * Y) T ≤ h.tilt X T + h.tilt Y T + h.tilt X T * H.tilt Y T / T := (h.tilt_mul_le x y l).trans <| by
    have := h.tilt_nonneg X l
    gcongr; exact H.le_tilt m Y l
  exact (sum_le_sum e).trans_eq (by simp only [sum_add_distrib, ← sum_div, ← sum_mul, tilt])

theorem tilt_mul_le_two (x : X.Over k ⊤) (y : Y.Over k ⊤) (l : 0 ≤ T) : H.tilt (X * Y) T ≤ H.tilt X T + 2 * H.tilt Y T := by
  simp only [tilt, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun h _ => h.tilt_mul_le_two x y l

theorem tilt_prod_le {A : Finset α} {X : α → Sys Ω} (x : ∀ a ∈ A, (X a).Over k ⊤) (l : 0 ≤ T) : H.tilt (∏ a ∈ A, X a) T ≤ 2 * ∑ a ∈ A, H.tilt (X a) T := by
  induction A using Finset.cons_induction with
  | empty => simp [H.tilt_one l]
  | cons a A n ih =>
    rw [forall_mem_cons] at x
    rw [prod_cons, sum_cons, mul_comm]; linarith [H.tilt_mul_le_two (.prod x.2) x.1 l, ih x.2]

theorem tilt_isSub (s : K.IsSub k X) (x : X.Over k ⊤) (l : 0 ≤ T) : K.rank * H.tilt K T ≤ X.rank * H.tilt X T := by
  simp only [tilt, mul_sum]; exact sum_le_sum fun h _ => h.tilt_isSub s x l

theorem tilt_of_share (s : K.IsSub k X) (x : X.Over k ⊤) (le : c * X.rank ≤ K.rank) (l : 0 ≤ T) : c * H.tilt K T ≤ H.tilt X T :=
  le_of_mul_le_mul_left (by nlinarith [H.tilt_isSub s x l, H.tilt_nonneg K l]) x.pos

theorem tilt_pieces {N C : Ω.Sub Unit} (n : k N) (c : k C) (le : C ≤ N) (A : Ω.Sub Unit) (l : 0 ≤ T) :
    exc C A * H.tilt (sys C A) T + exc N (A ⊔ C) * H.tilt (sys N (A ⊔ C)) T ≤ exc N A * H.tilt (sys N A) T := by
  simp only [tilt, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun h _ => h.tilt_pieces n trivial c le l

theorem sum_tilt {m P} (c : Varieties.Printed.Counting.Pieces k X m P) (x : X.Over k ⊤) (l : 0 ≤ T) :
    ∑ i ∈ range m, (P i).rank * H.tilt (P i) T ≤ X.rank * H.tilt X T := by
  simp only [tilt, mul_sum]; rw [sum_comm]; exact sum_le_sum fun h _ => c.sum_tilt h x l

theorem tilt_le_mul [Complete Ω] (r : k.Rich) (w : k.Swaps ⊤) (x : X.Over k ⊤) (y : Y.Over k ⊤) (l : 0 ≤ T) : H.tilt X T ≤ H.tilt (X * Y) T :=
  sum_le_sum fun h _ => by simpa using h.tilt_incl r (Sys.incl_mul r w X y) x (x.mul y) l

variable {H} (e : ∀ h ∈ H, φ.Scales h)
include e

theorem tilt_flow (X : Sys Ω) (p : 0 < t) (l : 0 ≤ T) : H.tilt (φ.flow t X) (t * T) = t * H.tilt X T := by
  simp only [tilt, mul_sum]; exact sum_congr rfl fun h m => (e h m).tilt X p l

theorem tilt_flow' (X : Sys Ω) (p : 0 < t) (l : 0 ≤ T) : H.tilt (φ.flow t X) T = t * H.tilt X (T / t) := by
  rw [← tilt_flow e X p (by positivity), mul_div_cancel₀ _ p.ne']

theorem tilt_box (x : B.Over k ⊤) (a b : ℤ) (l : 0 ≤ T) : H.tilt (φ.box B a b) T ≤ 2 * 2 ^ b * H.tilt B (T / 2 ^ a) := by
  have := H.tilt_nonneg B (T := T / 2 ^ a) (by positivity)
  have low {b} (h : b ≤ a) : H.tilt (φ.box B a b) T ≤ 2 * 2 ^ b * H.tilt B (T / 2 ^ a) := by
    rw [Scaling.box, Ico_eq_empty_of_le h, prod_empty, H.tilt_one l]; positivity
  obtain h | h := le_total b a
  · exact low h
  induction b, h using Int.leInduction with
  | base => exact low le_rfl
  | succ b h ih =>
    have : 2 ^ b * H.tilt B (T / 2 ^ b) ≤ 2 ^ b * H.tilt B (T / 2 ^ a) := by gcongr; norm_num
    rw [φ.box_succ B h, zpow_add_one₀ two_ne_zero]
    linarith [H.tilt_mul_le_two (φ.over_box x a b) (φ.over_flow (2 ^ b) x) l, tilt_flow' e B (t := 2 ^ b) (by positivity) l]

end

namespace Size
variable {X Y : Sys Ω}

theorem nonneg (x : H.Size X s) : 0 ≤ s := by simpa using x.le le_rfl

theorem mono (x : H.Size X s) (l : s ≤ t) : H.Size X t := ⟨x.over, fun p => (x.le p).trans l⟩

theorem subset (x : H'.Size X s) (l : H ⊆ H') : H.Size X s := ⟨x.over, fun p => (tilt_subset l X p).trans (x.le p)⟩

protected theorem one : H.Size 1 0 := ⟨.one, fun p => (H.tilt_one p).le⟩

protected theorem mul (x : H.Size X s) (y : H.Size Y t) : H.Size (X * Y) (s + t) := by
  refine ⟨x.over.mul y.over, fun {T} p => ?_⟩
  have := (tendsto_const_nhds (x := s * t)).div_atTop tendsto_id |>.const_add (s + t)
  refine ge_of_tendsto (by simpa using this) ((eventually_ge_atTop T).mono fun T' l => ?_)
  have p' := p.trans l
  refine (H.tilt_mono _ p l).trans ((H.tilt_mul_le x.over y.over p').trans ?_)
  exact add_le_add (add_le_add (x.le p') (y.le p')) (div_le_div_of_nonneg_right (mul_le_mul (x.le p') (y.le p') (H.tilt_nonneg _ p') x.nonneg) p')

protected theorem prod {A : Finset α} {X : α → Sys Ω} {s : α → ℝ} (x : ∀ a ∈ A, H.Size (X a) (s a)) : H.Size (∏ a ∈ A, X a) (∑ a ∈ A, s a) := by
  induction A using Finset.cons_induction with
  | empty => exact .one
  | cons a A n ih => rw [forall_mem_cons] at x; rw [prod_cons, sum_cons]; exact x.1.mul (ih x.2)

protected theorem pow (x : H.Size X s) (m : ℕ) : H.Size (X ^ m) (m * s) := by simpa using Size.prod (A := range m) fun _ _ => x

protected theorem flow (x : H.Size X s) (e : ∀ h ∈ H, φ.Scales h) (p : 0 < t) : H.Size (φ.flow t X) (t * s) :=
  ⟨φ.over_flow t x.over, fun l => by rw [tilt_flow' e X p l]; exact mul_le_mul_of_nonneg_left (x.le (by positivity)) p.le⟩

theorem of_ht {N A : Ω.Sub Unit} (x : (sys N A).Over k ⊤) (b : ∀ h ∈ H, Bdl (h.emb A)) : H.Size (sys N A) ((∑ h ∈ H, ht (h.emb A)) / exc N A) :=
  ⟨x, fun l => by
    rw [sum_div]; refine sum_le_sum fun h m => ?_
    rw [h.tilt_sys trivial trivial, inf_comm]
    exact div_le_div_of_nonneg_right ((tiltHt_inf_neutral l (h.neutral (Sys.over_sys.1 x).1) _).trans (tiltHt_le_ht l (b h m))) (by simp)⟩

theorem bounded (x : H.Size X s) (𝒰 : Ultrafilter I) : H.Bounded 𝒰 fun _ => X := ⟨s, fun _ p => .of_forall fun _ => ⟨x.over, x.le p.le⟩⟩

end Size

variable {𝒰 : Ultrafilter I} {X Y K : I → Sys Ω}

namespace Within
variable (x : H.Within 𝒰 X T s)
include x

theorem systems : Systems k 𝒰 X := Eventually.mono x fun _ h => h.1

theorem nonneg (l : 0 ≤ T) : 0 ≤ s := have ⟨_, h⟩ := x.exists; (H.tilt_nonneg _ l).trans h.2

protected theorem mono (l : s ≤ s') : H.Within 𝒰 X T s' := Eventually.mono x fun _ h => ⟨h.1, h.2.trans l⟩

theorem anti (p : 0 ≤ T') (l : T' ≤ T) : H.Within 𝒰 X T' s := Eventually.mono x fun _ h => ⟨h.1, (H.tilt_mono _ p l).trans h.2⟩

theorem scale (p : 0 ≤ T) (c1 : 1 ≤ c) : H.Within 𝒰 X (c * T) (c * s) :=
  Eventually.mono x fun _ h => ⟨h.1, (H.tilt_scale _ p c1).trans (mul_le_mul_of_nonneg_left h.2 (by linarith))⟩

theorem subset (p : 0 ≤ T) (l : H' ⊆ H) : H'.Within 𝒰 X T s := Eventually.mono x fun _ h => ⟨h.1, (tilt_subset l _ p).trans h.2⟩

protected theorem congr (e : ∀ᶠ n in 𝒰, X n = Y n) : H.Within 𝒰 Y T s := (x.and e).mono fun _ h => h.2 ▸ h.1

protected theorem mul (y : H.Within 𝒰 Y T s') (p : 0 ≤ T) : H.Within 𝒰 (X * Y) T (s + 2 * s') :=
  (x.and y).mono fun _ ⟨x, y⟩ => ⟨x.1.mul y.1, (H.tilt_mul_le_two x.1 y.1 p).trans (by linarith [x.2, y.2])⟩

protected theorem flow (e : ∀ h ∈ H, φ.Scales h) (p : 0 < t) (l : 0 ≤ T) : H.Within 𝒰 (fun n => φ.flow t (X n)) (t * T) (t * s) :=
  Eventually.mono x fun _ h => ⟨φ.over_flow t h.1, by rw [tilt_flow e _ p l]; exact mul_le_mul_of_nonneg_left h.2 p.le⟩

theorem part (p : 0 < c) (h : ∀ᶠ n in 𝒰, (K n).IsSub k (X n) ∧ c * (X n).rank ≤ (K n).rank) (l : 0 ≤ T) : H.Within 𝒰 K T (s / c) := by
  filter_upwards [x, h, IsPart.systems ⟨c, p, h⟩ x.systems] with n x h o
  exact ⟨o, (le_div_iff₀' p).2 ((H.tilt_of_share h.1 x.1 h.2 l).trans x.2)⟩

end Within

protected theorem Within.prod {A : Finset α} {X : α → I → Sys Ω} {s : α → ℝ} (x : ∀ a ∈ A, H.Within 𝒰 (X a) T (s a)) (l : 0 ≤ T) :
    H.Within 𝒰 (∏ a ∈ A, X a) T (2 * ∑ a ∈ A, s a) := ((eventually_all_finset A).2 x).mono fun n h => by
  rw [Finset.prod_apply]
  exact ⟨.prod fun a m => (h a m).1, (H.tilt_prod_le (fun a m => (h a m).1) l).trans (by gcongr with a m; exact (h a m).2)⟩

namespace Bounded

theorem systems (x : H.Bounded 𝒰 X) : Systems k 𝒰 X := have ⟨_, h⟩ := x; (h 1 one_pos).systems

theorem subset (x : H.Bounded 𝒰 X) (l : H' ⊆ H) : H'.Bounded 𝒰 X := x.imp fun _ h T p => (h T p).subset p.le l

protected theorem one : H.Bounded 𝒰 1 := Size.one.bounded 𝒰

protected theorem mul : H.Bounded 𝒰 X → H.Bounded 𝒰 Y → H.Bounded 𝒰 (X * Y) := fun ⟨_, x⟩ ⟨_, y⟩ => ⟨_, fun T p => (x T p).mul (y T p) p.le⟩

protected theorem prod {A : Finset α} {X : α → I → Sys Ω} (h : ∀ a ∈ A, H.Bounded 𝒰 (X a)) : H.Bounded 𝒰 (∏ a ∈ A, X a) :=
  prod_induction _ _ (fun _ _ => .mul) .one h

protected theorem pow (x : H.Bounded 𝒰 X) (m : ℕ) : H.Bounded 𝒰 (X ^ m) := by simpa using Bounded.prod (A := range m) fun _ _ => x

theorem part (x : H.Bounded 𝒰 X) (h : IsPart k 𝒰 K X) : H.Bounded 𝒰 K :=
  have ⟨_, x⟩ := x; have ⟨_, p, h⟩ := h; ⟨_, fun T q => (x T q).part p h q.le⟩

theorem exists_flow (x : H.Bounded 𝒰 X) (e : ∀ h ∈ H, φ.Scales h) : ∃ s, ∀ t > 0, ∀ T > 0, H.Within 𝒰 (fun n => φ.flow t (X n)) T (t * s) :=
  x.imp fun s x t p T q => by simpa only [mul_div_cancel₀ _ p.ne'] using (x (T / t) (by positivity)).flow e p (by positivity)

protected theorem flow (x : H.Bounded 𝒰 X) (e : ∀ h ∈ H, φ.Scales h) (p : 0 < t) : H.Bounded 𝒰 fun n => φ.flow t (X n) :=
  have ⟨_, h⟩ := x.exists_flow e; ⟨_, h t p⟩

theorem eventually_flow (x : H.Bounded 𝒰 X) (e : ∀ h ∈ H, φ.Scales h) (p : 0 < T) (q : 0 < s) :
    ∀ᶠ t in 𝓝[>] 0, H.Within 𝒰 (fun n => φ.flow t (X n)) T s := by
  obtain ⟨c, h⟩ := x.exists_flow e
  have : ∀ᶠ t in 𝓝 (0 : ℝ), t * c ≤ s := ((continuous_mul_const c).tendsto 0).eventually_le_const (by simpa)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with t z l using (h t z T p).mono l

theorem exists_box (x : H.Bounded 𝒰 X) (e : ∀ h ∈ H, φ.Scales h) :
    ∃ s > 0, ∀ a b, ∀ T > 0, H.Within 𝒰 (fun n => φ.box (X n) a b) T (s * 2 ^ b) := by
  obtain ⟨s, x⟩ := x
  have := (x 1 one_pos).nonneg zero_le_one
  refine ⟨2 * s + 1, by positivity, fun a b T p => Eventually.mono (x (T / 2 ^ a) (by positivity)) fun n h =>
    ⟨φ.over_box h.1 a b, (tilt_box e h.1 a b p.le).trans ?_⟩⟩
  nlinarith [h.2, show (0 : ℝ) < 2 ^ b by positivity]

theorem exists_slow_box [Unbounded (𝒰 : Filter I)] (x : H.Bounded 𝒰 X) (e : ∀ h ∈ H, φ.Scales h) :
    ∃ s > 0, ∀ᶠ l in slow (𝒰 : Filter I), ∀ b, ∀ T > 0, H.Within 𝒰 (fun n => φ.box (X n) (-l n) b) T (s * 2 ^ b) := by
  obtain ⟨s, x⟩ := x
  have := (x 1 one_pos).nonneg zero_le_one
  refine ⟨2 * s + 1, by positivity, ?_⟩
  filter_upwards [slow_tendsto, slow_of_eventually (l := (𝒰 : Filter I)) (.of_forall fun m : ℕ => x ((m + 1) / 2 ^ (-m : ℤ)) (by positivity))] with l t h b T p
  filter_upwards [h, t.eventually_ge_atTop ⌈T⌉₊] with n h big
  refine ⟨φ.over_box h.1 _ b, (tilt_box e h.1 _ b p.le).trans ?_⟩
  have : H.tilt (X n) (T / 2 ^ (-l n : ℤ)) ≤ s := le_trans (by gcongr; linarith [Nat.ceil_le.1 big]) h.2
  nlinarith [show (0 : ℝ) < 2 ^ b by positivity]

end Bounded

namespace Negligible

theorem within (x : H.Negligible 𝒰 X) (l : 0 ≤ T) (p : 0 < s) : H.Within 𝒰 X T s :=
  (((x (s / max T 1) (by positivity)).scale zero_le_one (le_max_right T 1)).anti l (by simp)).mono (mul_div_cancel₀ _ (by positivity)).le

theorem of_within (p : 0 < T) (h : ∀ s > 0, H.Within 𝒰 X T s) : H.Negligible 𝒰 X := fun s q =>
  (((h (s / max T⁻¹ 1) (by positivity)).scale p.le (le_max_right T⁻¹ 1)).anti zero_le_one
    ((inv_mul_cancel₀ p.ne').ge.trans (by gcongr; simp))).mono (mul_div_cancel₀ _ (by positivity)).le

theorem bounded (x : H.Negligible 𝒰 X) : H.Bounded 𝒰 X := ⟨1, fun _ p => x.within p.le one_pos⟩

theorem systems (x : H.Negligible 𝒰 X) : Systems k 𝒰 X := x.bounded.systems

theorem subset (x : H.Negligible 𝒰 X) (l : H' ⊆ H) : H'.Negligible 𝒰 X := fun s p => (x s p).subset zero_le_one l

protected theorem one : H.Negligible 𝒰 1 := fun _ p => .of_forall fun _ => ⟨.one, (H.tilt_one zero_le_one).trans_le p.le⟩

protected theorem mul (x : H.Negligible 𝒰 X) (y : H.Negligible 𝒰 Y) : H.Negligible 𝒰 (X * Y) := fun s p =>
  ((x (s / 3) (by positivity)).mul (y (s / 3) (by positivity)) zero_le_one).mono (by linarith)

protected theorem prod {A : Finset α} {X : α → I → Sys Ω} (h : ∀ a ∈ A, H.Negligible 𝒰 (X a)) : H.Negligible 𝒰 (∏ a ∈ A, X a) :=
  prod_induction _ _ (fun _ _ => .mul) .one h

protected theorem pow (x : H.Negligible 𝒰 X) (m : ℕ) : H.Negligible 𝒰 (X ^ m) := by simpa using Negligible.prod (A := range m) fun _ _ => x

theorem part (x : H.Negligible 𝒰 X) (h : IsPart k 𝒰 K X) : H.Negligible 𝒰 K := fun s q =>
  have ⟨c, p, h⟩ := h
  ((x (s * c) (by positivity)).part p h zero_le_one).mono (mul_div_cancel_right₀ _ p.ne').le

protected theorem flow (x : H.Negligible 𝒰 X) (e : ∀ h ∈ H, φ.Scales h) (p : 0 < t) : H.Negligible 𝒰 fun n => φ.flow t (X n) :=
  of_within (T := t * 1) (by positivity) fun s q => ((x (s / t) (by positivity)).flow e p zero_le_one).mono (mul_div_cancel₀ _ p.ne').le

end Negligible
end Sizes
end Grand.Count
