import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.ZeroBound
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.Hensel
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Transfer

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Surf
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter Topology Real
open Integers (placesOver log_prime_pos)

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {C : FullCurve D Z} {p : Nat.Primes}
  {v : L.Place} {a a' d h x y lo hi ξ : ℝ} {χ φ α : Z → ℝ} {U : Set Z.ker} {X : L.Sub Unit}

variable (C p v) in
structure At : Prop where
  good : p ∈ C.good
  lies : LiesOver D p v
  sharp : C.SharpAt p v
  chain (a h ξ ξ' : ℝ) (U : Set Z.ker) : 0 < h → ξ' ∈ Icc ξ (ξ + 1 / 2) → a ∈ Ioc (h * log p) 1 →
    ReductionLE v ((a - h * log p) * exp ξ * D.ord p v) (power C p a) (C.K 1 (bar h ξ ξ' U))
  finite (a : ℝ) {α : Z → ℝ} : IsOpenProfile α → mass α < 1 → FiniteAt v (power C p a) (C.K 1 α)

theorem ae_at [Finite Z.ker] (good : p ∈ C.good) [C.Sharp] : ∀ᵐ v ∂placesOver D p, At C p v := by
  filter_upwards [ae_liesOver D p, C.sharp good, ae_power good, (withDensity_absolutelyContinuous ..).ae_le
    (ae_finiteAt ((GaloisCurveConstruction.isSeparable_chain (antitone_power good)).union (GaloisCurveConstruction.isSeparable_K C 1)))] with v l s c f
  exact ⟨good, l, s, c, fun a α o m => f _ (.inl ⟨a, rfl⟩) _ (.inr ⟨⟨α, o, by simpa⟩, rfl⟩)⟩

theorem half_lt_log (p : Nat.Primes) : 1 / 2 < log p := by linarith [log_two_gt_d9, log_le_log two_pos (show (2 : ℝ) ≤ p from mod_cast p.2.two_le)]

theorem rk_K (o : IsOpenProfile α) (m : mass α < 1) : rk (C.K 1 α) = 1 - mass α := by simpa using C.rk_K (w := 1) o (by simpa)

def fullPeriodProfile (p : Nat.Primes) (a ξ : ℝ) (U : Set Z.ker) : Z → ℝ := bar (a / log p) ξ (ξ + log p) U

theorem isOpenProfile_band₂ [Finite Z.ker] (a0 : 0 ≤ a) : IsOpenProfile (fullPeriodProfile p a ξ U) := isOpen_bar (div_nonneg a0 (log_prime_pos p).le)

theorem mass_whole [Finite Z.ker] (a0 : 0 ≤ a) : mass (fullPeriodProfile p a ξ (univ : Set Z.ker)) = a := by
  have := log_prime_pos p
  rw [fullPeriodProfile, mass_bar_univ (by positivity) (by linarith), add_sub_cancel_left, div_mul_cancel₀ _ this.ne']

namespace At
variable (k : At C p v)
include k

theorem ex_twist (c : IsOpenProfile χ) (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass χ + mass φ + mass α < 1) (d) :
    ex v d (C.K 1 (χ + φ)) (C.K 1 (χ + α)) = ex v d (C.K 1 φ) (C.K 1 α) := by
  have := mass_sup_le o o'; have := mass_nonneg c.profile; have := mass_nonneg o.profile; have := mass_nonneg o'.profile
  have e := k.sharp.twist (w := 1) (w' := 1) c o o' (by push_cast; linarith) (by push_cast; linarith)
  simp only [Nat.cast_one, one_mul] at e
  by_cases q : 0 < d
  · refine mul_left_cancel₀ q.ne' ?_
    simp only [← excTo_eq_ex k.lies.regular q, excessUpToDepth, e]
  · rw [ex, ex, ite_eq_right q, ite_eq_right q, ← k.sharp.excAt_zero (c.add o) (c.add o'), ← k.sharp.excAt_zero o o', e] <;>
      simp only [mass_add c.profile o.profile, mass_add c.profile o'.profile, Nat.cast_one] <;> linarith

theorem ex_apart (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass φ + mass α < 1)
    (s : ∀ (n : ℤ) z, 0 < φ z → α (z * C.frob (p, v) ^ n) = 0) (d) : ex v d (C.K 1 φ) (C.K 1 α) = mass α := by
  have r := rk_K (C := C) o' (by linarith [mass_nonneg o.profile])
  refine le_antisymm ((ex_le_excess ..).trans ((Values.exc_le_one_sub_rk _ le_rfl).trans (by linarith)))
    (le_trans ?_ (ex_mono k.lies.regular (min_le_left d 0) ..))
  rw [ex, ite_eq_right (by simp), exc, k.sharp.apart o o' (by simpa using (mass_sup_le o o').trans_lt m) s, Spec.rk_eq, r]; simp

theorem ex_within (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass φ + mass α < 1) (s : ∀ z, φ z ≠ 0 → Z.pos z ∈ Ioo ξ (ξ + log p))
    (s' : ∀ z, α z ≠ 0 → Z.pos z ∈ Ioo ξ (ξ + log p)) (dis : ∀ z, φ z ≠ 0 → α z = 0) (d) : ex v d (C.K 1 φ) (C.K 1 α) = mass α :=
  k.ex_apart o o' m (d := d) fun n z q => by
    by_contra ne
    have i := s z q.ne'; have j := s' _ ne; have P := log_prime_pos p
    simp only [Z.pos_mul, Flow.pos_zpow, C.pos_frob, mem_Ioo] at i j
    have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (mod_cast this)
    exact ne (by simpa using dis z q.ne')

variable [Finite Z.ker]

theorem ex_next (h0 : 0 ≤ h) (l : lo ≤ x) (l' : x ≤ y) (s : y ≤ lo + log p) (m : mass (bar h lo y U) < 1) (d) :
    ex v d (C.K 1 (bar h lo x U)) (C.K 1 (bar h x y U)) = mass (bar h x y U) :=
  k.ex_within (ξ := lo) (isOpen_bar h0) (isOpen_bar h0) (by rwa [mass_split h0 l l'])
    (fun z n => ⟨(mem_bar n).1.1, by linarith [(mem_bar n).1.2]⟩) (fun z n => ⟨l.trans_lt (mem_bar n).1.1, (mem_bar n).1.2.trans_le s⟩)
    (fun z n => by_contra fun m => (mem_bar n).1.2.not_gt (mem_bar m).1.1) d

theorem ex_split (h0 : 0 ≤ h) (l : lo ≤ x) (l' : x ≤ y) (s : y ≤ lo + log p) (m : h * log p < 1) :
    ex v d X (C.K 1 (bar h lo y U)) ≤ ex v d X (C.K 1 (bar h lo x U)) + ex v d X (C.K 1 (bar h x y U)) := by
  have m' : mass (bar h lo y U) < 1 := (mass_bar_le h0 (l.trans l')).trans_lt (by nlinarith)
  rw [K_split C h0 l l' m']
  refine (ex_inf_le ..).trans (add_le_of_nonpos_right (sub_nonpos.2 ((Values.exc_le_one_sub_rk _ le_rfl).trans ?_)))
  rw [k.ex_next h0 l l' s m', rk_K (isOpen_bar h0) ((mass_bar_le h0 l').trans_lt (by nlinarith)), sub_sub_cancel]

theorem ex_power (h0 : 0 ≤ h) (l : lo ≤ hi) (s : hi ≤ lo + log p) (m : h * log p < a) (a1 : a ≤ 1)
    (le : d ≤ (a - h * log p) * exp lo * D.ord p v) : ex v d (power C p a) (C.K 1 (bar h lo hi U)) = 0 := by
  obtain rfl | q := h0.eq_or_lt
  · rw [bar_zero, C.K_zero one_pos, ex_of_le le_top]
  refine le_antisymm (of_pieces (Q := fun x y => ex v d (power C p a) (C.K 1 (bar h x y U)) ≤ 0) one_half_pos l (fun x y i j _ n => ?_)
    fun x y i j n e f => (k.ex_split h0 i j (n.trans s) (m.trans_le a1)).trans (add_nonpos e f)) (ex_nonneg ..)
  have := k.lies.pos; have := sub_pos.2 m
  refine (ex_mono k.lies.regular (b := (a - h * log p) * exp x * D.ord p v) (le.trans (by gcongr)) ..).trans ?_
  rw [ex_pos (by positivity), excess_eq_zero₂.2 ((k.chain a h x y U q ⟨j, by linarith⟩ ⟨m, a1⟩).le k.lies.regular (by positivity))]

theorem near_K_band_power (a0 : 0 ≤ a) (a1 : a < 1) : Near v (fun ξ => C.K 1 (fullPeriodProfile p a ξ univ)) (power C p a) := by
  have r ξ : rk (C.K 1 (fullPeriodProfile p a ξ univ)) = rk (power C p a) := by
    rw [rk_K (isOpenProfile_band₂ a0) (by rwa [mass_whole a0]), mass_whole a0, rk_power k.good a0 a1.le]
  refine .of_le k.lies.regular r fun d _ ε ε0 => ?_
  have P := log_prime_pos p
  have lt : a < min 1 (a + ε) := lt_min a1 (by linarith)
  filter_upwards [((tendsto_exp_atTop.const_mul_atTop (sub_pos.2 lt)).atTop_mul_const k.lies.pos).eventually_ge_atTop d] with ξ big
  have z : ex v d (power C p (min 1 (a + ε))) (C.K 1 (fullPeriodProfile p a ξ univ)) = 0 :=
    k.ex_power (by positivity) (by linarith) le_rfl (by rwa [div_mul_cancel₀ _ P.ne']) (min_le_left ..) (by rwa [div_mul_cancel₀ _ P.ne'])
  have e := (ex_le_excess v d ..).trans (excess_of_ge₂ (antitone_power k.good lt.le)).le
  rw [rk_power k.good a0 a1.le, rk_power k.good (a0.trans lt.le) (min_le_left ..)] at e
  rw [ex_swap, r]
  linarith [ex_triangle v d (power C p a) (power C p (min 1 (a + ε))) (C.K 1 (fullPeriodProfile p a ξ univ)), min_le_right 1 (a + ε)]

variable [Gentle C]

theorem near_add (a0 : 0 ≤ a) (o : IsOpenProfile α) (b : Bdl (C.K 1 α)) (m : a + mass α < 1) :
    Near v (fun ξ => C.K 1 (fullPeriodProfile p a ξ univ + α)) (C.K 1 α ⊓ power C p a) := by
  have := mass_nonneg o.profile
  have e ξ : mass (fullPeriodProfile p a ξ univ + α) = a + mass α := by rw [mass_add (isOpenProfile_band₂ a0).profile o.profile, mass_whole a0]
  have s ξ := (isOpenProfile_band₂ (p := p) (ξ := ξ) (U := univ) a0).add o
  rw [inf_comm]
  refine (k.near_K_band_power a0 (by linarith)).inf k.lies.regular (k.finite a o (by linarith)) (fun ξ => ?_) fun ξ =>
    le_inf (C.K_anti (isOpenProfile_band₂ a0) (s ξ) (by simpa [e]) (le_add_of_nonneg_right o.nonneg))
      (C.K_anti o (s ξ) (by simpa [e]) (le_add_of_nonneg_left (isOpenProfile_band₂ a0).nonneg))
  rw [rk_K (s ξ) (by rwa [e]), e, inf_comm, rk_inf_power k.good o (by linarith) b a0 m.le, sub_sub]

theorem ex_inf_power (a0 : 0 ≤ a) (o : IsOpenProfile φ) (o' : IsOpenProfile α) (b : Bdl (C.K 1 φ)) (b' : Bdl (C.K 1 α))
    (m : a + mass φ + mass α < 1) (d) : ex v d (C.K 1 φ ⊓ power C p a) (C.K 1 α ⊓ power C p a) = ex v d (C.K 1 φ) (C.K 1 α) :=
  tendsto_nhds_unique ((k.near_add a0 o b (by linarith [mass_nonneg o'.profile])).tendsto_ex
    (k.near_add a0 o' b' (by linarith [mass_nonneg o.profile])) d)
    (tendsto_const_nhds.congr fun ξ => (k.ex_twist (isOpenProfile_band₂ a0) o o' (by rwa [mass_whole a0]) d).symm)

theorem ex_power_add (a0 : 0 ≤ a) (a0' : 0 ≤ a') (o : IsOpenProfile α) (b : Bdl (C.K 1 α)) (m : a + a' + mass α < 1) (d) :
    ex v d (power C p (a + a')) (C.K 1 α ⊓ power C p a) = ex v d (power C p a') (C.K 1 α) := by
  have := mass_nonneg o.profile
  refine tendsto_nhds_unique ((k.near_K_band_power (add_nonneg a0 a0') (by linarith)).tendsto_ex (k.near_add a0 o b (by linarith)) d)
    (((k.near_K_band_power a0' (by linarith)).tendsto_ex (.const (C.K 1 α)) d).congr fun ξ => ?_)
  rw [← k.ex_twist (isOpenProfile_band₂ (p := p) (ξ := ξ) (U := univ) a0) (isOpenProfile_band₂ a0') o (by rwa [mass_whole a0, mass_whole a0']) d]
  simp only [fullPeriodProfile, bar_add, add_div]

theorem ex_split_inf (a0 : 0 ≤ a) (h0 : 0 ≤ h) (l : lo ≤ x) (l' : x ≤ y) (s : y ≤ lo + log p) (m : a + h * (y - lo) < 1) :
    ex v d X (C.K 1 (bar h lo y U) ⊓ power C p a) ≤
      ex v d X (C.K 1 (bar h lo x U) ⊓ power C p a) + ex v d X (C.K 1 (bar h x y U) ⊓ power C p a) := by
  have m' := mass_bar_le (U := U) h0 (l.trans l')
  have e := mass_split (U := U) h0 l l'
  have n x y := mass_nonneg (isOpen_bar (a := x) (b := y) (U := U) h0).profile
  have m₁ : mass (bar h lo x U) < 1 := by linarith [n x y]
  have m₂ : mass (bar h lo y U) < 1 := by linarith
  have := ex_inf_le v d X (C.K 1 (bar h lo x U) ⊓ power C p a) (C.K 1 (bar h x y U) ⊓ power C p a)
  rw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, ← K_split C h0 l l' m₂,
    k.ex_inf_power a0 (isOpen_bar h0) (isOpen_bar h0) (bdl_K_bar_of_mass_lt_one C h0 m₁) (bdl_K_bar_of_mass_lt_one C h0 (by linarith [n lo x])) (by linarith),
    k.ex_next h0 l l' s m₂, rk_inf_power k.good (isOpen_bar h0) m₁ (bdl_K_bar_of_mass_lt_one C h0 m₁) a0 (by linarith [n x y]),
    rk_inf_power k.good (isOpen_bar h0) m₂ (bdl_K_bar_of_mass_lt_one C h0 m₂) a0 (by linarith)] at this
  linarith

theorem vanish (a0 : 0 ≤ a) (h0 : 0 ≤ h) (l : lo ≤ hi) (s : hi ≤ lo + log p) (m : a + h * log p < a') (a1 : a' ≤ 1)
    (le : d ≤ (a' - a - h * log p) * exp lo * D.ord p v) : ex v d (power C p a') (C.K 1 (bar h lo hi U) ⊓ power C p a) = 0 := by
  obtain rfl | q := a1.eq_or_lt
  · rw [power_one k.good, ex_of_le bot_le]
  have P := mul_nonneg h0 (log_prime_pos p).le
  refine le_antisymm (of_pieces (Q := fun x y => ex v d (power C p a') (C.K 1 (bar h x y U) ⊓ power C p a) ≤ 0)
    (δ := (1 - a') / 2) (by linarith) l (fun x y i j t n => ?_)
    fun x y i j n e f => (k.ex_split_inf a0 h0 i j (n.trans s) (by nlinarith)).trans (add_nonpos e f)) (ex_nonneg ..)
  have h2 : h < 2 := by nlinarith [half_lt_log p]
  have small : mass (bar h x y U) < 1 - a' := (mass_bar_le h0 j).trans_lt (by nlinarith)
  have := k.lies.pos; have : 0 < a' - a - h * log p := by linarith
  rw [← add_sub_cancel a a', k.ex_power_add a0 (by linarith) (isOpen_bar h0) (bdl_K_bar_of_mass_lt_one C h0 (by linarith)) (by linarith),
    k.ex_power h0 j (by linarith) (by linarith) (by linarith) (le.trans (by gcongr))]

theorem cross (a0 : 0 ≤ a) (h0 : 0 ≤ h) (l : lo ≤ hi) (s : hi < lo + log p) (m : a + h * log p ≤ 1) (σ : Z.ker) :
    val v (C.K 1 (bar h (lo + log p) (hi + log p) {σ * colour (C.frob (p, v))}) ⊓ power C p a) = val v (C.K 1 (bar h lo hi {σ}) ⊓ power C p a) := by
  obtain rfl | q := h0.eq_or_lt
  · simp only [bar_zero]
  have lt : a + h * (hi - lo) < 1 := by nlinarith
  have e x y : bar h (x + log p) (y + log p) {σ * colour (C.frob (p, v))} = Z.shift (C.frob (p, v)) (bar h x y {σ}) := by rw [shift_bar, C.pos_frob]
  have me x y : mass (bar h (x + log p) (y + log p) {σ * colour (C.frob (p, v))}) = mass (bar h x y {σ}) := by rw [e, mass_shift]
  have m₁ := mass_bar_le (U := {σ}) h0 l
  have m₂ : mass (bar h lo hi {σ}) < 1 := by linarith
  refine eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))) (by
    rw [Spec.rk_eq, Spec.rk_eq, rk_inf_power k.good (isOpen_bar h0) m₂ (bdl_K_bar_of_mass_lt_one C h0 m₂) a0 (by linarith),
      rk_inf_power k.good (isOpen_bar h0) (by rwa [me]) (bdl_K_bar_of_mass_lt_one C h0 (by rwa [me])) a0 (by rw [me]; linarith), me])
  rw [← ex_zero]
  refine of_pieces (Q := fun x y => ex v 0 (C.K 1 (bar h (lo + log p) (hi + log p) {σ * colour (C.frob (p, v))}) ⊓ power C p a)
    (C.K 1 (bar h x y {σ}) ⊓ power C p a) ≤ 0) (δ := 1 / 4) (by simp) l (fun x y i j t n => ?_)
    fun x y i j n e f => (k.ex_split_inf a0 h0 i j (n.trans s.le) (by nlinarith)).trans (add_nonpos e f)
  have small : a + 2 * mass (bar h x y {σ}) < 1 := by nlinarith [mass_bar_le (U := {σ}) h0 j, half_lt_log p]
  have m₃ : mass (bar h x y {σ}) < 1 := by linarith
  refine (ex_mono_left (inf_le_inf_right _ (C.K_anti (isOpen_bar h0) (isOpen_bar h0) (by rwa [me, Nat.cast_one])
    (bar_mono (a := x + log p) (b := y + log p) h0 le_rfl (by linarith) (by linarith) subset_rfl)))).trans ?_
  rw [k.ex_inf_power a0 (isOpen_bar h0) (isOpen_bar h0) (bdl_K_bar_of_mass_lt_one C h0 (by rwa [me])) (bdl_K_bar_of_mass_lt_one C h0 m₃) (by rw [me]; linarith), ex_zero, e,
    ← zpow_one (C.frob (p, v)), k.sharp.period 1 (isOpen_bar h0) (by simpa), excess_self₃]

theorem onto {ι : Type} (s : Finset ι) {α : ι → Z → ℝ} (a0 : 0 ≤ a) (o : ∀ i ∈ s, IsOpenProfile (α i) ∧ Bdl (C.K 1 (α i)))
    (w : ∀ i ∈ s, ∀ z, α i z ≠ 0 → Z.pos z ∈ Ioo ξ (ξ + log p)) (dis : ∀ i ∈ s, ∀ j ∈ s, ∀ z, α i z ≠ 0 → α j z ≠ 0 → i = j)
    (m : a + ∑ i ∈ s, mass (α i) < 1) : exc (val v (power C p a)) (s.inf fun i => val v (C.K 1 (α i) ⊓ power C p a)) = ∑ i ∈ s, mass (α i) := by
  classical
  have n := Finset.sum_nonneg fun i m => mass_nonneg (o i m).1.profile
  suffices IsOpenProfile (∑ i ∈ s, α i) ∧ Bdl (C.K 1 (∑ i ∈ s, α i)) ∧ mass (∑ i ∈ s, α i) = ∑ i ∈ s, mass (α i) ∧
      val v (power C p a) ⊓ (s.inf fun i => val v (C.K 1 (α i) ⊓ power C p a)) = val v (C.K 1 (∑ i ∈ s, α i) ⊓ power C p a) by
    obtain ⟨o, b, e, f⟩ := this
    rw [excess_eq_rank_sub_rank_inf₂, f, Spec.rk_eq, Spec.rk_eq, rk_inf_power k.good o (by linarith) b a0 (by linarith), rk_power k.good a0 (by linarith), e]; ring
  clear n
  induction s using Finset.induction with
  | empty => simpa [C.K_zero] using IsOpenProfile.zero
  | insert i s out ih =>
    rw [Finset.sum_insert out] at m
    have mem {j} (m : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem m
    obtain ⟨o', b'⟩ := o i (by simp)
    have n' := mass_nonneg o'.profile
    obtain ⟨o, b, e, f⟩ := ih (fun j m => o j (mem m)) (fun j m => w j (mem m)) (fun j m l n => dis j (mem m) l (mem n)) (by linarith)
    have n := mass_nonneg o.profile
    have some {z} (ne : (∑ j ∈ s, α j) z ≠ 0) : ∃ j ∈ s, α j z ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by simpa using ne)
    have d z (ne : α i z ≠ 0) : (∑ j ∈ s, α j) z = 0 := by_contra fun h => (some h).elim fun j h => out (dis i (by simp) j (mem h.1) z ne h.2 ▸ h.1)
    have K := (C.K_add (w := 1) o' o (fun z q => (d z q.ne').not_gt) (by push_cast; linarith)).1
    have b'' : Bdl (C.K 1 (α i + ∑ j ∈ s, α j)) := K ▸ Class.inf _ b' b
    have sum := mass_add o'.profile o.profile
    have x := (k.ex_inf_power a0 o' o b' b (by linarith) 0).trans
      (k.ex_within o' o (by linarith) (w i (by simp)) (fun z h => (some h).elim fun j h => w j (mem h.1) z h.2) d 0)
    rw [ex_zero, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, rk_inf_power k.good o' (by linarith) b' a0 (by linarith)] at x
    rw [Finset.sum_insert out, Finset.sum_insert out, Finset.inf_insert, inf_left_comm, f]
    refine ⟨o'.add o, b'', by rw [sum, e], (eq_of_le_of_rk_le (by rw [K, inf_inf_distrib_right]; exact (val v).inf_le ..) ?_).symm⟩
    rw [Spec.rk_eq, rk_inf_power k.good (o'.add o) (by linarith) b'' a0 (by linarith)]; linarith

end At
end FiniteCoverTheory.DivisibilityMarkings.Surf
