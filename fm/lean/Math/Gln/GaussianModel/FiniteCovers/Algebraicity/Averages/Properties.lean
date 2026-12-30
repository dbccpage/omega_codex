import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.LocalTerms
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.Product
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open Shtuka₂ FiniteCoverTheory.Flags
open scoped ENNReal
variable {G : Type} {Split Good : ℕ → Prop} {A A' : Finset ℕ} {α β γ : Type*} [Zero α] [Zero β] [Zero γ]

def Supp (f : ℕ × G → α) : Prop := ∃ A : Finset ℕ, ∀ v : ℕ × G, v.1 ∉ A → f v = 0

section
variable {f : ℕ × G → α} {g : ℕ × G → β}

theorem Supp.map (h : Supp f) (φ : ℕ × G → α → β) (z : ∀ v, φ v 0 = 0 := by simp) : Supp fun v => φ v (f v) :=
  h.imp fun _ h v k => by simp only [h v k, z]

theorem Supp.map₂ (h : Supp f) (k : Supp g) (φ : ℕ × G → α → β → γ) (z : ∀ v, φ v 0 0 = 0 := by simp) :
    Supp fun v => φ v (f v) (g v) := by
  obtain ⟨A, h⟩ := h
  obtain ⟨B, k⟩ := k
  refine ⟨A ∪ B, fun v m => ?_⟩
  rw [Finset.notMem_union] at m
  simp only [h v m.1, k v m.2, z]

theorem Supp.finite [Finite G] (h : Supp f) : (Function.support f).Finite :=
  let ⟨A, h⟩ := h
  (A.finite_toSet.prod Set.finite_univ).subset fun v k => ⟨by_contra fun m => k (h v m), trivial⟩

theorem IsMarking.toSupp (h : IsMarking Split f) : Supp f := h.supp

theorem IsMarking.zero : IsMarking Split fun _ : ℕ × G => (0 : α) := ⟨⟨∅, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem IsMarking.map (h : IsMarking Split f) (φ : α → β) (z : φ 0 = 0 := by simp) : IsMarking Split fun v => φ (f v) :=
  ⟨h.toSupp.map (fun _ => φ) fun _ => z, fun p a b n => congrArg φ (h.unsplit p a b n)⟩

theorem IsMarking.map₂ (h : IsMarking Split f) (k : IsMarking Split g) (φ : α → β → γ) (z : φ 0 0 = 0 := by simp) :
    IsMarking Split fun v => φ (f v) (g v) :=
  ⟨h.toSupp.map₂ k.toSupp (fun _ => φ) fun _ => z, fun p a b n => congrArg₂ φ (h.unsplit p a b n) (k.unsplit p a b n)⟩

theorem MarkedAt.isMarking (h : MarkedAt Split Good A f) : IsMarking Split f := ⟨⟨A, h.zero⟩, h.unsplit⟩

theorem MarkedAt.map (h : MarkedAt Split Good A f) (φ : α → β) (z : φ 0 = 0 := by simp) :
    MarkedAt Split Good A fun v => φ (f v) :=
  ⟨h.good, fun v k => by simp only [h.zero v k, z], (h.isMarking.map φ z).unsplit⟩

theorem MarkedAt.map₂ (h : MarkedAt Split Good A f) (k : MarkedAt Split Good A g) (φ : α → β → γ)
    (z : φ 0 0 = 0 := by simp) : MarkedAt Split Good A fun v => φ (f v) (g v) :=
  ⟨h.good, fun v m => by simp only [h.zero v m, k.zero v m, z], (h.isMarking.map₂ k.isMarking φ z).unsplit⟩

theorem MarkedAt.mono (h : MarkedAt Split Good A f) (le : A ⊆ A') (good : ∀ q ∈ A', Good q) : MarkedAt Split Good A' f :=
  ⟨good, fun v k => h.zero v fun m => k (le m), h.unsplit⟩

theorem IsMarking.colour (h : IsMarking Split f) (φ : G → G) : IsMarking Split fun v : ℕ × G => f (v.1, φ v.2) :=
  ⟨h.supp.imp fun _ h _ k => h _ k, fun p _ _ n => h.unsplit p _ _ n⟩

theorem MarkedAt.colour (h : MarkedAt Split Good A f) (φ : G → G) : MarkedAt Split Good A fun v : ℕ × G => f (v.1, φ v.2) :=
  ⟨h.good, fun _ k => h.zero _ k, fun p _ _ n => h.unsplit p _ _ n⟩

end

section
variable {f g : ℕ × G → ℝ}

@[simp] theorem mass_zero : (mass fun _ : ℕ × G => 0) = 0 := by simp [mass]

theorem mass_nonneg (h : ∀ v, 0 ≤ f v) : 0 ≤ mass f := div_nonneg (finsum_nonneg h) (Nat.cast_nonneg _)

theorem mass_const_mul (a : ℝ) (f : ℕ × G → ℝ) : (mass fun v => a * f v) = a * mass f := by
  simp only [mass, ← mul_finsum, mul_div_assoc]

theorem mass_mul_const (f : ℕ × G → ℝ) (a : ℝ) : (mass fun v => f v * a) = mass f * a := by
  simp only [mul_comm _ a, mass_const_mul]

theorem mass_neg (f : ℕ × G → ℝ) : (mass fun v => -f v) = -mass f := by simp only [mass, finsum_neg_distrib, neg_div]

theorem mass_colour [Group G] (f : ℕ × G → ℝ) (σ : G) : (mass fun v : ℕ × G => f (v.1, v.2 * σ)) = mass f :=
  congrArg (· / _) (finsum_comp_equiv ((Equiv.refl ℕ).prodCongr (.mulRight σ)) (f := f))

theorem mass_eq_sum [Fintype G] (h : ∀ v : ℕ × G, v.1 ∉ A → f v = 0) : mass f = ∑ p ∈ A, (∑ γ, f (p, γ)) / Nat.card G := by
  rw [← Finset.sum_div, ← Finset.sum_product, mass, finsum_eq_sum_of_support_subset]
  exact fun v k => by simpa using by_contra fun m => k (h v m)

variable [Finite G]

theorem mass_add (h : Supp f) (k : Supp g) : (mass fun v => f v + g v) = mass f + mass g := by
  simp only [mass, finsum_add_distrib h.finite k.finite, add_div]

theorem mass_sub (h : Supp f) (k : Supp g) : (mass fun v => f v - g v) = mass f - mass g := by
  simp only [mass, finsum_sub_distrib h.finite k.finite, sub_div]

theorem mass_le_mass (h : Supp f) (k : Supp g) (le : ∀ v, f v ≤ g v) : mass f ≤ mass g :=
  sub_nonneg.1 (mass_sub k h ▸ mass_nonneg fun v => sub_nonneg.2 (le v))

theorem abs_mass_le (k : Supp g) (le : ∀ v, |f v| ≤ g v) : |mass f| ≤ mass g := by
  have h : Supp f := k.imp fun _ h v m => abs_nonpos_iff.1 (h v m ▸ le v)
  exact abs_le'.2 ⟨mass_le_mass h k fun v => (abs_le'.1 (le v)).1,
    mass_neg f ▸ mass_le_mass (h.map fun _ x => -x) k fun v => (abs_le'.1 (le v)).2⟩

theorem le_card_mul_mass (h : Supp f) (k : ∀ v, 0 ≤ f v) (v : ℕ × G) : f v ≤ Nat.card G * mass f := by
  have : Nonempty G := ⟨v.2⟩
  rw [mass, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  exact single_le_finsum v h.finite k

theorem mass_le_card [Nonempty G] {b : ℝ} (h : ∀ v : ℕ × G, v.1 ∉ A → f v = 0) (le : ∀ v, f v ≤ b) : mass f ≤ A.card * b := by
  have := Fintype.ofFinite G
  rw [mass_eq_sum h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p _ => (div_le_iff₀' (Nat.cast_pos.2 Nat.card_pos)).2 ?_
  simpa using Finset.sum_le_card_nsmul .univ _ _ fun γ _ => le (p, γ)

end

variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {C C' : ℕ × G → GaussianFoundations.Flag L} {x y z c c' : GaussianFoundations.Flag L} {s t : ℝ}

theorem IsMarking.turn [Group G] (h : IsMarking Split C) (s : ℝ) (σ : G) : IsMarking Split (turn C s σ) :=
  (h.colour (· * σ⁻¹)).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul s)

theorem MarkedAt.turn [Group G] (h : MarkedAt Split Good A C) (s : ℝ) (σ : G) : MarkedAt Split Good A (turn C s σ) :=
  (h.colour (· * σ⁻¹)).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul s)

theorem turn_one [Group G] (C : ℕ × G → GaussianFoundations.Flag L) (s : ℝ) : turn C s 1 = fun v => ((s : ℝ) • C v) := funext fun v => by simp [turn]

theorem turn_turn [Group G] (C : ℕ × G → GaussianFoundations.Flag L) (hs : 0 ≤ s) (ht : 0 ≤ t) (σ τ : G) :
    turn (turn C s σ) t τ = turn C (t * s) (σ * τ) := funext fun v => by simp [turn, GaussianFoundations.Flag.smul_smul, hs, ht, mul_assoc]

theorem pair_opposite_le (h : (c + c') = 0) (x : GaussianFoundations.Flag L) : GaussianFoundations.Flag.pair x c + GaussianFoundations.Flag.pair x c' ≤ 0 := by
  simpa [h, GaussianFoundations.Flag.pair_comm] using GaussianFoundations.Flag.le_pair_add_left c c' x

theorem add_add_cancel_of_pair_add_pair (h : (c + c') = 0) (k : GaussianFoundations.Flag.pair x c + GaussianFoundations.Flag.pair x c' = 0) : ((x + c) + c') = x := by
  have a := GaussianFoundations.Flag.pair_add_self c c'
  have b := pair_add_self_right c c'
  rw [h, GaussianFoundations.Flag.pair_zero_left] at a b
  refine (eq_add_of_norm_sq_le_pair ?_).symm
  linarith [pair_opposite_le h (x + c), pair_add_self_right x c, GaussianFoundations.Flag.pair_add_self x c, GaussianFoundations.Flag.norm_add_sq x c, GaussianFoundations.Flag.pair_comm x c']

theorem add_smul_add_smul_cancel (h : (c + c') = 0) (k : GaussianFoundations.Flag.pair x c + GaussianFoundations.Flag.pair x c' = 0) (ht : 0 ≤ t) :
    ((x + ((t : ℝ) • c)) + ((t : ℝ) • c')) = x :=
  add_add_cancel_of_pair_add_pair (by rw [← flag_smul_add, h, GaussianFoundations.Flag.smul_zero]) (by rw [GaussianFoundations.Flag.pair_smul_right _ _ ht, GaussianFoundations.Flag.pair_smul_right _ _ ht, ← mul_add, k, mul_zero])

variable [inst : Averages G Split L]
include inst

theorem rate_one : GaussianFoundations.rk (⊤ : L) = 1 := (rfl).trans total_one

@[simp] theorem height_zero : height (0 : GaussianFoundations.Flag L) = 0 := height_neutral neutral_zero

theorem neutral_anchor (a : ℝ) : Neutral (GaussianFoundations.Flag.const a : GaussianFoundations.Flag L) := by rw [const_eq_shift]; exact neutral_shift a neutral_zero

theorem neutral_clip_of_neutral (h : Neutral y) (a b : ℝ) : Neutral (clip y a b) :=
  neutral_sup (neutral_inf h (neutral_anchor b)) (neutral_anchor a)

theorem height_ne_top (h : Neutral y) : height y ≠ ∞ := height_neutral h ▸ ENNReal.zero_ne_top

theorem height_dil_ne_top (h : height y ≠ ∞) (ht : 0 ≤ t) : height ((t : ℝ) • y) ≠ ∞ :=
  height_dil y ht ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top h

theorem height_add_le₂_ne_top (h : height y ≠ ∞) (k : height z ≠ ∞) : height (y + z) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, k⟩) (height_add_le₂ y z)

attribute [simp] Averages.J_zero

@[simp] theorem J_zero_left (v : ℕ × G) (m : GaussianFoundations.Flag L) : J v 0 m = 0 := by simpa using J_dil v (0 : GaussianFoundations.Flag L) m le_rfl

theorem J_shift_left (v : ℕ × G) (y m : GaussianFoundations.Flag L) (a : ℝ) : J v (GaussianFoundations.Flag.shift y a) m = J v y m + a * GaussianFoundations.Flag.mean m := by
  simpa using J_shift v y m a 0

theorem J_shift_right (v : ℕ × G) (y m : GaussianFoundations.Flag L) (b : ℝ) : J v y (GaussianFoundations.Flag.shift m b) = J v y m + b * GaussianFoundations.Flag.mean y := by
  simpa using J_shift v y m 0 b

@[simp] theorem J_anchor_left (v : ℕ × G) (a : ℝ) (m : GaussianFoundations.Flag L) : J v (GaussianFoundations.Flag.const a) m = a * GaussianFoundations.Flag.mean m := by
  rw [← shift_origin, J_shift_left, J_zero_left, zero_add]

@[simp] theorem J_anchor (v : ℕ × G) (y : GaussianFoundations.Flag L) (b : ℝ) : J v y (GaussianFoundations.Flag.const b) = b * GaussianFoundations.Flag.mean y := by
  rw [← shift_origin, J_shift_right, J_zero, zero_add]

theorem abs_J_sub_left (v : ℕ × G) (y y' m : GaussianFoundations.Flag L) : |J v y m - J v y' m| ≤ dist y y' * ‖m‖ := by
  simpa [dist_origin] using J_quad v y y' m 0

theorem abs_J_sub_right (v : ℕ × G) (y m m' : GaussianFoundations.Flag L) : |J v y m - J v y m'| ≤ ‖y‖ * dist m m' := by
  simpa [dist_origin] using J_quad v y 0 m m'

theorem abs_J_le (v : ℕ × G) (y m : GaussianFoundations.Flag L) : |J v y m| ≤ ‖y‖ * ‖m‖ := by
  simpa [dist_origin] using abs_J_sub_right v y m 0

theorem continuous_J (v : ℕ × G) : Continuous fun x : GaussianFoundations.Flag L × GaussianFoundations.Flag L => J v x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (g := fun y => dist y.1 x.1 * ‖(y.2 : GaussianFoundations.Flag _)‖ + ‖(x.1 : GaussianFoundations.Flag _)‖ * dist y.2 x.2) (fun y => ?_) (Continuous.tendsto' ?_ _ _ (by simp)))
  · exact (abs_sub_le _ (J v x.1 y.2) _).trans (add_le_add (abs_J_sub_left ..) (abs_J_sub_right ..))
  · fun_prop

theorem loc_dil (C : ℕ × G → GaussianFoundations.Flag L) (y : GaussianFoundations.Flag L) (ht : 0 ≤ t) : loc C ((t : ℝ) • y) = t * loc C y := by
  simp only [loc, J_dil _ _ _ ht, mass_const_mul]

theorem deg_dil (C : ℕ × G → GaussianFoundations.Flag L) (y : GaussianFoundations.Flag L) (ht : 0 ≤ t) : deg C ((t : ℝ) • y) = t * deg C y := by
  simp [deg, loc_dil C y ht, height_dil y ht, ht, mul_sub]

@[simp] theorem loc_zero (C : ℕ × G → GaussianFoundations.Flag L) : loc C 0 = 0 := by simp [loc]

@[simp] theorem loc_zero_left (y : GaussianFoundations.Flag L) : loc (fun _ : ℕ × G => 0) y = 0 := by simp [loc]

@[simp] theorem deg_zero (C : ℕ × G → GaussianFoundations.Flag L) : deg C 0 = 0 := by simp [deg]

theorem deg_neutral (C : ℕ × G → GaussianFoundations.Flag L) (h : Neutral y) : deg C y = loc C y := by simp [deg, height_neutral h]

variable [Finite G]

theorem IsMarking.supp_J (h : IsMarking Split C) (y : GaussianFoundations.Flag L) : Supp fun v => J v y (C v) := h.toSupp.map fun v => J v y

theorem IsMarking.supp_dist (h : IsMarking Split C) (k : IsMarking Split C') : Supp fun v => dist (C v) (C' v) :=
  (h.map₂ k dist).toSupp

theorem loc_quad (h : IsMarking Split C) (k : IsMarking Split C') (y z : GaussianFoundations.Flag L) :
    |loc C y - loc C' y - loc C z + loc C' z| ≤ dist y z * mass fun v => dist (C v) (C' v) := by
  have s (y) := (h.supp_J y).map₂ (k.supp_J y) fun _ a b => a - b
  rw [sub_add, ← mass_const_mul]
  simp only [loc, ← mass_sub (h.supp_J _) (k.supp_J _), ← mass_sub (s y) (s z)]
  exact abs_mass_le ((h.supp_dist k).map fun _ a => dist y z * a) fun v => by rw [← sub_add]; exact J_quad ..

theorem abs_loc_sub_left (h : IsMarking Split C) (k : IsMarking Split C') (y : GaussianFoundations.Flag L) :
    |loc C y - loc C' y| ≤ ‖y‖ * mass fun v => dist (C v) (C' v) := by simpa [dist_origin] using loc_quad h k y 0

theorem abs_loc_sub_right (h : IsMarking Split C) (y z : GaussianFoundations.Flag L) : |loc C y - loc C z| ≤ dist y z * mass fun v => ‖C v‖ := by
  simpa [dist_origin] using loc_quad h .zero y z

theorem pair_le_loc (h : IsMarking Split C) (y : GaussianFoundations.Flag L) : (mass fun v => GaussianFoundations.Flag.pair y (C v)) ≤ loc C y :=
  mass_le_mass (h.map (GaussianFoundations.Flag.pair y)).toSupp (h.supp_J y) fun v => pair_le_J v y _

theorem loc_shift (h : IsMarking Split C) (y : GaussianFoundations.Flag L) (a : ℝ) : loc C (GaussianFoundations.Flag.shift y a) = loc C y + a * mass fun v => GaussianFoundations.Flag.mean (C v) := by
  simp only [loc, J_shift_left, ← mass_const_mul]
  exact mass_add (h.supp_J y) (h.map fun m => a * GaussianFoundations.Flag.mean m).toSupp

theorem deg_shift (h : IsMarking Split C) (y : GaussianFoundations.Flag L) (a : ℝ) : deg C (GaussianFoundations.Flag.shift y a) = deg C y + a * mass fun v => GaussianFoundations.Flag.mean (C v) := by
  rw [deg, deg, loc_shift h, height_shift]; ring

theorem deg_twist {b : ℕ × G → ℝ} (h : IsMarking Split C) (k : IsMarking Split b) (y : GaussianFoundations.Flag L) :
    deg (fun v => GaussianFoundations.Flag.shift (C v) (b v)) y = deg C y + mass b * GaussianFoundations.Flag.mean y := by
  simp only [deg, loc, J_shift_right]
  rw [mass_add (h.supp_J y) (k.map (· * GaussianFoundations.Flag.mean y)).toSupp, mass_mul_const]; ring

theorem dist_average_sq_le (h : IsMarking Split C) (k : height y ≠ ∞) :
    dist y (av C) ^ 2 ≤ ‖av C‖ ^ 2 - (2 * deg C y - ‖y‖ ^ 2) := by
  linarith [deg_le h k, dist_sq_eq y (av C)]

theorem av_eq_of_norm_sq_le_deg (h : IsMarking Split C) (k : height y ≠ ∞) (a : ‖y‖ ^ 2 ≤ deg C y) (b : deg C (av C) ≤ GaussianFoundations.Flag.pair (av C) y) :
    av C = y := eq_of_pair (deg_average h ▸ b) (GaussianFoundations.Flag.pair_comm y _ ▸ a.trans (deg_le h k))

theorem le_pair_average (h : IsMarking Split C) (k : height y ≠ ∞) :
    (mass fun v => GaussianFoundations.Flag.pair y (C v)) - (height y).toReal ≤ GaussianFoundations.Flag.pair y (av C) :=
  (sub_le_sub_right (pair_le_loc h y) _).trans (deg_le h k)

theorem le_pair_average_neutral (h : IsMarking Split C) (k : Neutral y) : (mass fun v => GaussianFoundations.Flag.pair (C v) y) ≤ GaussianFoundations.Flag.pair (av C) y := by
  simpa [height_neutral k, GaussianFoundations.Flag.pair_comm y] using le_pair_average h (height_ne_top k)

theorem dist_average_le₂ (h : IsMarking Split C) (k : IsMarking Split C') : dist (av C) (av C') ≤ mass fun v => dist (C v) (C' v) := by
  have a := deg_average h
  have b := deg_average k
  have c := deg_le h (heightAverageNeTop k)
  have d := deg_le k (heightAverageNeTop h)
  have e := (abs_le.1 (loc_quad h k (av C) (av C'))).2
  have p : 0 ≤ mass fun v => dist (C v) (C' v) := mass_nonneg fun _ => dist_nonneg
  simp only [deg] at a b c d
  nlinarith [dist_sq_eq (av C) (av C'), GaussianFoundations.Flag.pair_comm (av C) (av C'), dist_nonneg (x := av C) (y := av C')]

theorem norm_av_sq_sub_mem_Icc (h : IsMarking Split C) (k : IsMarking Split C') :
    ‖av C'‖ ^ 2 - ‖av C‖ ^ 2 - 2 * (loc C' (av C) - loc C (av C)) ∈
      Set.Icc 0 ((mass fun v => dist (C v) (C' v)) ^ 2) := by
  have a := deg_average h
  have b := deg_average k
  have c := dist_average_sq_le h (heightAverageNeTop k)
  have d := dist_average_sq_le k (heightAverageNeTop h)
  have e := (abs_le.1 (loc_quad h k (av C) (av C'))).2
  simp only [deg, dist_comm (av C')] at a b c d
  constructor <;> nlinarith [sq_nonneg (dist (av C) (av C') - mass fun v => dist (C v) (C' v))]

@[simp] theorem av_fun_zero : av (fun _ : ℕ × G => (0 : GaussianFoundations.Flag L)) = 0 :=
  av_eq_of_norm_sq_le_deg (Split := Split) .zero (by simp) (by simp) (by simp [deg])

theorem norm_av_le (h : IsMarking Split C) : ‖av C‖ ≤ mass fun v => ‖C v‖ := by
  simpa [dist_origin] using dist_average_le₂ h .zero

theorem mean_av (h : IsMarking Split C) : GaussianFoundations.Flag.mean (av C) = mass fun v => GaussianFoundations.Flag.mean (C v) := by
  have (a : ℝ) := le_pair_average_neutral h (neutral_anchor a)
  simp only [GaussianFoundations.Flag.pair_const_right, mass_const_mul] at this
  linarith [this 1, this (-1)]

theorem average_shift {b : ℕ × G → ℝ} (h : IsMarking Split C) (k : IsMarking Split b) :
    av (fun v => GaussianFoundations.Flag.shift (C v) (b v)) = GaussianFoundations.Flag.shift (av C) (mass b) := by
  have m := h.map₂ k GaussianFoundations.Flag.shift
  refine av_eq_of_norm_sq_le_deg m (height_shift (av C) _ ▸ heightAverageNeTop h) ?_ ?_
  · rw [deg_twist h k, deg_shift h, deg_average h, GaussianFoundations.Flag.norm_shift_sq, GaussianFoundations.Flag.mean_shift, rate_one, mean_av h]; linarith
  · rw [deg_twist h k, GaussianFoundations.Flag.pair_shift_right]; linarith [deg_le h (heightAverageNeTop m)]

theorem average_const_eq_const_mass {b : ℕ × G → ℝ} (k : IsMarking Split b) : av (fun v => (GaussianFoundations.Flag.const (b v) : GaussianFoundations.Flag L)) = GaussianFoundations.Flag.const (mass b) := by
  simpa [shift_origin] using average_shift (L := L) .zero k

theorem av_mem_Icc {a b : ℕ × G → ℝ} (h : IsMarking Split C) (ha : IsMarking Split a) (hb : IsMarking Split b)
    (k : ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (a v)) (GaussianFoundations.Flag.const (b v)))) : av C ∈ Set.Icc (GaussianFoundations.Flag.const (mass a)) (GaussianFoundations.Flag.const (mass b)) :=
  ⟨average_const_eq_const_mass (L := L) ha ▸ averageMono (ha.map GaussianFoundations.Flag.const) h fun v => (k v).1,
    average_const_eq_const_mass (L := L) hb ▸ averageMono h (hb.map GaussianFoundations.Flag.const) fun v => (k v).2⟩

theorem av_smul_of_neutral {b : ℕ × G → ℝ} (k : IsMarking Split b) (p : ∀ v, 0 ≤ b v) (n : Neutral y) :
    av (fun v => ((b v : ℝ) • y)) = ((mass b : ℝ) • y) := by
  have h := k.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul · y)
  have q := mass_nonneg p
  have a := norm_av_le h
  have c := le_pair_average_neutral h n
  simp only [GaussianFoundations.Flag.norm_smul _ (p _), GaussianFoundations.Flag.pair_smul_left _ _ (p _), mass_mul_const, GaussianFoundations.Flag.pair_self] at a c
  have d := mul_le_mul_of_nonneg_left c q
  refine eq_of_pair ?_ ?_ <;> rw [GaussianFoundations.Flag.pair_smul_right _ _ q]
  · nlinarith [GaussianFoundations.Flag.norm_nonneg (av fun v => ((b v : ℝ) • y))]
  · rw [GaussianFoundations.Flag.norm_smul _ q]; linarith

theorem pair_average_split (h : IsMarking Split C) (n : Neutral c) (n' : Neutral c') (o : (c + c') = 0)
    (k : ∀ v, GaussianFoundations.Flag.pair (C v) c + GaussianFoundations.Flag.pair (C v) c' = 0) :
    GaussianFoundations.Flag.pair (av C) c = (mass fun v => GaussianFoundations.Flag.pair (C v) c) ∧ GaussianFoundations.Flag.pair (av C) c + GaussianFoundations.Flag.pair (av C) c' = 0 := by
  have a := le_pair_average_neutral h n
  have b := le_pair_average_neutral h n'
  simp only [fun v => eq_neg_of_add_eq_zero_right (k v), mass_neg] at b
  constructor <;> linarith [pair_opposite_le o (av C)]

theorem av_add_smul {b : ℕ × G → ℝ} (h : IsMarking Split C) (hb : IsMarking Split b) (p : ∀ v, 0 ≤ b v) (nC : ∀ v, Neutral (C v))
    (n : Neutral c) (n' : Neutral c') (o : (c + c' : GaussianFoundations.Flag _) = 0) (k : ∀ v, GaussianFoundations.Flag.pair (C v) c + GaussianFoundations.Flag.pair (C v) c' = 0) :
    av (fun v => (C v + ((b v : ℝ) • c : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)) = (av C + ((mass b : ℝ) • c : GaussianFoundations.Flag _) : GaussianFoundations.Flag _) := by
  have m := h.map₂ hb fun x t => (x + ((t : ℝ) • c : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)
  have q := mass_nonneg p
  have up {C : ℕ × G → GaussianFoundations.Flag L} {c} (h : IsMarking Split C) (nC : ∀ v, Neutral (C v)) (n : Neutral c) (y) :
      deg C y + mass b * GaussianFoundations.Flag.pair y c ≤ deg (fun v => (C v + ((b v : ℝ) • c : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)) y := by
    have s := (hb.map (· * GaussianFoundations.Flag.pair y c)).toSupp
    rw [deg, deg, sub_add_eq_add_sub, ← mass_mul_const, loc, ← mass_add (h.supp_J y) s]
    refine sub_le_sub_right (mass_le_mass ((h.supp_J y).map₂ s fun _ a b => a + b)
      ((h.map₂ hb fun x t => (x + ((t : ℝ) • c : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)).supp_J y) fun v => ?_) _
    exact GaussianFoundations.Flag.pair_smul_right y c (p v) ▸ J_add_pair_le v y (nC v) (neutral_dil (p v) n)
  have hc := height_ne_top (neutral_dil q n)
  refine av_eq_of_norm_sq_le_deg m (height_add_le₂_ne_top (heightAverageNeTop h) hc) ?_ ?_
  · have a := deg_flag_add h (heightAverageNeTop h) hc
    have d := mul_le_mul_of_nonneg_left (pair_le_loc h c) q
    simp only [GaussianFoundations.Flag.pair_comm c, ← (pair_average_split h n n' o k).1] at d
    rw [deg_average h, deg_dil _ _ q, deg_neutral _ n] at a
    have e := up h nC n (av C + ((mass b : ℝ) • c : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)
    rw [← GaussianFoundations.Flag.pair_smul_right _ _ q] at d e
    linarith [GaussianFoundations.Flag.norm_add_sq (av C) ((mass b : ℝ) • c : GaussianFoundations.Flag _), pair_add_self_right (av C) ((mass b : ℝ) • c : GaussianFoundations.Flag _)]
  · have sp := (pair_average_split m n n' o fun v => le_antisymm (pair_opposite_le o _) <| by
      have a := GaussianFoundations.Flag.pair_add_self c c'
      rw [o, GaussianFoundations.Flag.pair_zero_left] at a
      have d := GaussianFoundations.Flag.le_pair_add_left (C v) ((b v : ℝ) • c : GaussianFoundations.Flag _) c
      have e := GaussianFoundations.Flag.le_pair_add_left (C v) ((b v : ℝ) • c : GaussianFoundations.Flag _) c'
      rw [GaussianFoundations.Flag.pair_smul_left _ _ (p v)] at d e
      nlinarith [k v, GaussianFoundations.Flag.pair_self c, p v]).2
    set y := av fun v => (C v + ((b v : ℝ) • c : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)
    have e := up m (fun v => neutral_flag_add (nC v) (neutral_dil (p v) n)) n' y
    simp only [add_smul_add_smul_cancel o (k _) (p _), eq_neg_of_add_eq_zero_right sp] at e
    have a := GaussianFoundations.Flag.le_pair_add_left (av C) ((mass b : ℝ) • c : GaussianFoundations.Flag _) y
    simp only [GaussianFoundations.Flag.pair_comm _ y, GaussianFoundations.Flag.pair_smul_right _ _ q] at a
    linarith [deg_le h (heightAverageNeTop m)]

variable [Group G]

@[simp] theorem translateAverage_one (C : ℕ × G → GaussianFoundations.Flag L) : translateAverage C 1 1 = av C := by simp [translateAverage, turn_one]

theorem dil_translateAverage (C : ℕ × G → GaussianFoundations.Flag L) (hs : 0 < s) (σ : G) : ((s : ℝ) • translateAverage C s σ) = av (turn C s σ) := dil_inv_dil hs _

theorem translateAverage_turn (C : ℕ × G → GaussianFoundations.Flag L) (hs : 0 < s) (ht : 0 < t) (σ τ : G) :
    translateAverage (turn C t σ) s τ = ((t : ℝ) • translateAverage C (s * t) (σ * τ)) := by
  rw [translateAverage, translateAverage, turn_turn C ht.le hs.le, GaussianFoundations.Flag.smul_smul _ ht.le (by positivity)]
  congr 1; field_simp

theorem translateAverage_dil (C : ℕ × G → GaussianFoundations.Flag L) (hs : 0 < s) (ht : 0 < t) (σ : G) :
    translateAverage (fun v => ((t : ℝ) • C v)) s σ = ((t : ℝ) • translateAverage C (s * t) σ) := by rw [← turn_one, translateAverage_turn C hs ht, one_mul]

theorem dist_translateAverage_le (h : IsMarking Split C) (k : IsMarking Split C') (hs : 0 < s) (σ : G) :
    dist (translateAverage C s σ) (translateAverage C' s σ) ≤ mass fun v => dist (C v) (C' v) := by
  have := dist_average_le₂ (h.turn s σ) (k.turn s σ)
  rw [← dil_translateAverage _ hs, ← dil_translateAverage _ hs] at this
  simp only [turn, dist_dil_all, max_eq_left hs.le, mass_const_mul] at this
  exact (le_of_mul_le_mul_left this hs).trans_eq (mass_colour (fun v => dist (C v) (C' v)) _)

@[simp] theorem translateAverage_zero (s : ℝ) (σ : G) : translateAverage (fun _ : ℕ × G => (0 : GaussianFoundations.Flag L)) s σ = 0 := by
  unfold translateAverage turn; simp

theorem norm_translateAverage_le_mass (h : IsMarking Split C) (hs : 0 < s) (σ : G) : ‖translateAverage C s σ‖ ≤ mass fun v => ‖C v‖ := by
  simpa [dist_origin] using dist_translateAverage_le h .zero hs σ

theorem mass_pair_le_pair_translateAverage (h : IsMarking Split C) (k : Neutral y) (hs : 0 < s) (σ : G) :
    (mass fun v => GaussianFoundations.Flag.pair (C v) y) ≤ GaussianFoundations.Flag.pair (translateAverage C s σ) y := by
  have := le_pair_average_neutral (h.turn s σ) k
  rw [← dil_translateAverage _ hs] at this
  simp only [turn, GaussianFoundations.Flag.pair_smul_left _ _ hs.le, mass_const_mul] at this
  exact (mass_colour (fun v => GaussianFoundations.Flag.pair (C v) y) _).ge.trans (le_of_mul_le_mul_left this hs)

theorem len_translateAverage (h : IsMarking Split C) (hs : 0 < s) (σ : G) : GaussianFoundations.Flag.mean (translateAverage C s σ) = mass fun v => GaussianFoundations.Flag.mean (C v) := by
  have (a : ℝ) := mass_pair_le_pair_translateAverage h (neutral_anchor a) hs σ
  simp only [GaussianFoundations.Flag.pair_const_right, mass_const_mul] at this
  linarith [this 1, this (-1)]

theorem translateAverage_shift {b : ℕ × G → ℝ} (h : IsMarking Split C) (k : IsMarking Split b) (hs : 0 < s) (σ : G) :
    translateAverage (fun v => GaussianFoundations.Flag.shift (C v) (b v)) s σ = GaussianFoundations.Flag.shift (translateAverage C s σ) (mass b) := by
  have := average_shift (h.turn s σ) ((k.colour (· * σ⁻¹)).map (s * ·))
  rw [mass_const_mul, mass_colour b] at this
  rw [translateAverage, translateAverage, show turn (fun v => GaussianFoundations.Flag.shift (C v) (b v)) s σ = _ from funext fun v => GaussianFoundations.Flag.smul_shift _ hs.le _]
  exact (congrArg _ this).trans (by rw [GaussianFoundations.Flag.smul_shift _ (inv_pos.2 hs).le, inv_mul_cancel_left₀ hs.ne'])

theorem translateAverage_mono (h : IsMarking Split C) (k : IsMarking Split C') (le : ∀ v, C v ≤ C' v) (s : ℝ) (σ : G) :
    translateAverage C s σ ≤ translateAverage C' s σ := dil_mono _ (averageMono (h.turn s σ) (k.turn s σ) fun _ => dil_mono _ (le _))

theorem inCap_translateAverage {a b : ℕ × G → ℝ} (h : IsMarking Split C) (ha : IsMarking Split a) (hb : IsMarking Split b)
    (k : ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (a v)) (GaussianFoundations.Flag.const (b v)))) (hs : 0 < s) (σ : G) : translateAverage C s σ ∈ Set.Icc (GaussianFoundations.Flag.const (mass a)) (GaussianFoundations.Flag.const (mass b)) := by
  have e {b : ℕ × G → ℝ} (k : IsMarking Split b) : translateAverage (fun v => (GaussianFoundations.Flag.const (b v) : GaussianFoundations.Flag L)) s σ = GaussianFoundations.Flag.const (mass b) := by
    simpa [shift_origin] using translateAverage_shift (L := L) .zero k hs σ
  exact ⟨e ha ▸ translateAverage_mono (ha.map GaussianFoundations.Flag.const) h (fun v => (k v).1) s σ, e hb ▸ translateAverage_mono h (hb.map GaussianFoundations.Flag.const) (fun v => (k v).2) s σ⟩

theorem continuous_average_turn (h : IsMarking Split C) (σ : G) : Continuous fun s => av (turn C s σ) := by
  refine (LipschitzWith.of_dist_le' (K := mass fun v => ‖C v‖) fun s t =>
    (dist_average_le₂ (h.turn s σ) (h.turn t σ)).trans ?_).continuous
  simp only [turn, dist_dil_self_all, mass_const_mul]
  rw [mass_colour fun v => ‖C v‖, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs ..) (mass_nonneg fun _ => GaussianFoundations.Flag.norm_nonneg _)

theorem continuous_translateAverage (h : IsMarking Split C) (σ : G) : Continuous fun ξ => translateAverage C (Real.exp ξ) σ :=
  (Real.continuous_exp.inv₀ Real.exp_ne_zero).dil ((continuous_average_turn h σ).comp Real.continuous_exp)

end FiniteCoverTheory.DivisibilityMarkings.Av
