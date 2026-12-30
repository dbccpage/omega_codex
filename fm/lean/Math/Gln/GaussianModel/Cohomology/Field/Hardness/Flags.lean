import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.Foundations.Flag.Steps
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main
import Gln.GaussianModel.Ramanujan.Pigeonhole.Width
noncomputable section
namespace GaussianCohomology.Fields
open Filter MeasureTheory Set GaussianFoundations GaussianFoundations.Laurent RamanujanBound Matrix
open scoped BigOperators

section
variable {N N' α : Type} [Ring N] [Norm N] [Fintype α]

def gap (p q : ℝ → N) : ℝ := 2 * ∫ s, ∫ t in Iio s, ‖(1 - q t) * p s‖ + ‖(1 - p t) * q s‖
def levels (H : α → N) (f : α → ℝ) (t : ℝ) : N := ∑ a with t ≤ f a, H a
def width (ν : ℝ → N) (H : α → N) (f : α → ℝ) : ℝ :=
  (gap ν (levels H f) + gap ν (levels H (-f))) / 2 - gap ν (levels H 0) - ∑ a, ‖H a‖ * f a ^ 2

def excess (p q : ℝ → N) (u : ℝ × ℝ) : ℝ := if u.2 < u.1 then ‖(1 - q u.2) * p u.1‖ + ‖(1 - p u.2) * q u.1‖ else 0

theorem gap_eq {p q : ℝ → N} (h : Integrable (excess p q)) : gap p q = 2 * ∫ u, excess p q u := by
  rw [Measure.volume_eq_prod, integral_prod _ h]; simp only [gap, ← integral_indicator measurableSet_Iio, indicator_apply, excess, mem_Iio]

structure IsFlag (p : ℝ → N) : Prop where
  le {s t} : s ≤ t → p s * p t = p t
  bounded : ∃ b, p (-b) = 1 ∧ p b = 0

omit [Norm N] in
theorem isFlag_levels {H : α → N} (h : CompleteOrthogonalIdempotents H) (f) : IsFlag (levels H f) := by
  obtain ⟨b, l⟩ := (eventually_all.2 fun a => (eventually_gt_atTop (f a)).and (eventually_ge_atTop (-f a))).exists
  refine ⟨fun {s t} l => ?_, b, by simp [levels, neg_le.1 (l _).2, h.complete], by simp [levels, (l _).1.not_ge]⟩
  classical
  simp only [levels, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a m => by simp [Finset.sum_mul, h.mul_eq, l.trans (Finset.mem_filter.1 m).2]

variable [Ring N'] (φ : N →+* N')

omit [Norm N] in
theorem IsFlag.map {p : ℝ → N} (h : IsFlag p) : IsFlag fun t => φ (p t) :=
  ⟨fun l => by rw [← map_mul, h.le l], h.bounded.imp (by simp +contextual)⟩

variable [Neumann N] [Norm N'] [Neumann N']

theorem norm_map_step (x y : N) : ‖(1 - φ x) * φ y‖ = ‖(1 - x) * y‖ := by simpa using Neumann.norm_map φ ((1 - x) * y)

theorem gap_map (p q : ℝ → N) : gap (fun t => φ (p t)) (fun t => φ (q t)) = gap p q := by simp only [gap, norm_map_step]

theorem width_map (ν : ℝ → N) (H : α → N) (f) : width (fun t => φ (ν t)) (fun a => φ (H a)) f = width ν H f := by
  have (f : α → ℝ) : levels (fun a => φ (H a)) f = fun t => φ (levels H f t) := by ext; simp [levels]
  simp only [width, this, gap_map, Neumann.norm_map]
end

theorem volume_triangle (a b : ℝ) : volume {u : ℝ × ℝ | u.2 < u.1 ∧ u.1 ≤ a ∧ b < u.2} = .ofReal (max (a - b) 0 ^ 2 / 2) := by
  have e : {u : ℝ × ℝ | u.2 < u.1 ∧ u.1 ≤ a ∧ b < u.2} = regionBetween (fun _ => b) id (Ioc b a) := by ext; simp [regionBetween]; grind
  rw [e, Measure.volume_eq_prod, volume_regionBetween_eq_integral continuous_const.integrableOn_Ioc continuous_id.integrableOn_Ioc
    measurableSet_Ioc fun _ h => h.1.le]
  obtain l | l := le_total a b
  · simp [l]
  · rw [← intervalIntegral.integral_of_le l]; congr 1; simp [l]; ring

theorem integral_relDim_eq {A : Type*} [Lattice A] [BoundedOrder A] [RankLattice A] (y z : GaussianFoundations.Flag A) :
    Integrable (fun p => max (p.1 - p.2) 0 ^ 2 / 2) (y.joint z) ∧ Integrable (fun u : ℝ × ℝ => if u.2 < u.1 then exc (y u.1) (z u.2) else 0) ∧
    (∫ u : ℝ × ℝ, if u.2 < u.1 then exc (y u.1) (z u.2) else 0) = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂y.joint z := by
  have i := (y.memLp_sub z).pos_part.integrable_sq.div_const 2
  have m : MeasurableSet {w : (ℝ × ℝ) × ℝ × ℝ | w.1.2 < w.1.1 ∧ w.1.1 ≤ w.2.1 ∧ w.2.2 < w.1.2} := by measurability
  have e := (Measure.prod_apply (μ := volume) (ν := y.joint z) m).symm.trans (Measure.prod_apply_symm m)
  have n := (measurable_measure_prodMk_left (ν := y.joint z) m).aemeasurable (μ := volume)
  simp only [preimage_ofPred_eq, volume_triangle] at e n
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => by positivity)] at e
  have (u : ℝ × ℝ) : (if u.2 < u.1 then exc (y u.1) (z u.2) else 0) = (y.joint z {p | u.2 < u.1 ∧ u.1 ≤ p.1 ∧ p.2 < u.2}).toReal := by
    rw [← Measure.real]; split <;> simp [*]
  simp only [this]
  exact ⟨i, integrable_toReal_of_lintegral_ne_top n (e ▸ ENNReal.ofReal_ne_top), by
    rw [integral_toReal n (.of_forall fun _ => measure_lt_top ..), e, ENNReal.toReal_ofReal (by positivity)]⟩

open Converse
variable {R α κ β : Type} [OpField R] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] {A E : Matrix α α R} {v : α → R}

def act (A : Matrix α α R) : Module.End Rᵐᵒᵖ (α → R) := mulVecBilin R Rᵐᵒᵖ A

def col (A : Matrix α α R) : (lin R).Sub α := ⟨_, _, (fg_mod ⊤).map (act A), rfl⟩

omit [DecidableEq α] in
theorem mem_col : v ∈ col A ↔ ∃ w, A *ᵥ w = v := exists_congr fun _ => and_iff_right trivial

omit [DecidableEq α] in
theorem mem_col_idem (i : E * E = E) : v ∈ col E ↔ E *ᵥ v = v := mem_col.trans ⟨by rintro ⟨w, rfl⟩; simp [i], fun h => ⟨v, h⟩⟩

theorem col_le (i : E * E = E) : col A ≤ col E ↔ E * A = A :=
  ⟨fun h => mulVec_injective (funext fun w => by simpa using (mem_col_idem i).1 (h (mem_col.2 ⟨w, rfl⟩))),
    fun e v m => by obtain ⟨w, rfl⟩ := mem_col.1 m; simp [mem_col_idem i, e]⟩

@[simp] theorem col_one : col (1 : Matrix α α R) = ⊤ := by ext; simp [mem_col]
omit [DecidableEq α] in
@[simp] theorem col_zero : col (0 : Matrix α α R) = ⊥ := by ext; simp [mem_col, eq_comm]

theorem exists_col (X : (lin R).Sub α) : ∃ E : Matrix α α R, E * E = E ∧ X = col E := by
  obtain ⟨p, h⟩ := Converse.exists_proj (fg_mod X)
  obtain ⟨E, e⟩ : ∃ E : Matrix α α R, ∀ v, E *ᵥ v = p v := ⟨.of fun i j => p (Pi.single j 1) i, fun v => by
    have : v = ∑ j, MulOpposite.op (v j) • Pi.single j 1 := by ext; simp [Pi.single_apply]
    conv_rhs => rw [this]
    ext; simp [mulVec, dotProduct]⟩
  have i : E * E = E := mulVec_injective (funext fun v => by rw [← mulVec_mulVec, e, e, h.map_id _ (h.map_mem v)])
  exact ⟨E, i, by ext v; rw [mem_col_idem i, e]; exact h.mem_iff_map_id⟩

omit [DecidableEq α] in
theorem rk_col_mul (E A : Matrix α α R) : Converse.dim (mod (col A) ⊓ LinearMap.ker (act E)) + rk (col (E * A)) = rk (col A) := by
  rw [rk_eq_dim, rk_eq_dim, ← dim_exact (fg_mod (col A)) (act E)]; congr 2; ext; simp [mem_col, act]

theorem rk_col [Nonempty α] (A : Matrix α α R) : rk (col A) = mrank A := by
  have le {A D : Matrix α α R} (h : mrank A ≤ mrank D) : rk (col A) ≤ rk (col D) := by
    obtain ⟨P, Q, rfl⟩ := exists_factor_of_mrank_le h
    have a := rk_mono (show col (D * Q) ≤ col D from fun _ m => let ⟨w, e⟩ := mem_col.1 m; mem_col.2 ⟨Q *ᵥ w, by simpa⟩)
    have b := dim_mono (show mod ⊥ ≤ mod (col (D * Q)) ⊓ LinearMap.ker (act P) from fun v m => (show v = 0 by simpa using m) ▸ zero_mem _)
    rw [← rk_eq_dim, rk_bot] at b; rw [Matrix.mul_assoc]; linarith [rk_col_mul P (D * Q)]
  obtain ⟨e, -, h⟩ := Laurent.exists_idempotent R (r := mrank A / Fintype.card α) (div_nonneg (by simp) (by simp))
    (div_le_one_of_le₀ (mrank_le_width A) (by simp))
  have d : mrank (diagonal fun _ : α => e) = mrank A := by simp [h, mul_div_cancel₀]
  have c : col (diagonal fun _ : α => e) = (line fun _ => e).pow α := by
    ext; simp [mem_col, mem_line, funext_iff, mulVec_diagonal, Classical.skolem, -diagonal_const_mulVec]
  rw [(le d.ge).antisymm (le d.le), c]; simp [h, mul_div_cancel₀]

theorem relDim_col [Nonempty α] (i : E * E = E) (A) : exc (col A) (col E) = Fintype.card α * ‖(1 - E) * A‖ := by
  have := rk_col_mul (1 - E) A
  rw [show mod (col A) ⊓ LinearMap.ker (act (1 - E)) = mod (col A ⊓ col E) by ext; simp [act, mem_col_idem i, sub_eq_zero, eq_comm], ← rk_eq_dim, rk_col] at this
  rw [show ‖(1 - E) * A‖ = mrank ((1 - E) * A) / Fintype.card α from rfl, mul_div_cancel₀ _ (by simp), exc]
  linarith [rk_sup_add_inf (col A) (col E)]

structure Presents (y : GaussianFoundations.Flag ((lin R).Sub α)) (p : ℝ → Matrix α α R) : Prop where
  idem (t) : p t * p t = p t
  eq : ∀ᵐ t, y t = col (p t)

variable {y z : GaussianFoundations.Flag ((lin R).Sub α)} {p q : ℝ → Matrix α α R}

theorem IsFlag.exists_presents (h : IsFlag p) : ∃ y, IsBdd y ∧ Presents y p := by
  obtain ⟨b, o, z⟩ := h.bounded
  have t : Flag.Tame fun t => col (p t) := .of_bounded (a := -b) (b := b) (fun _ _ l => (col_le (h.le le_rfl)).2 (h.le l)) (by simp [o]) (by simp [z])
  exact ⟨.reg _ t, ⟨b + 1, top_unique (by simpa [o] using (Flag.near_reg t (s := -(b + 1)) (t := -b) (by simp)).2),
    bot_unique (by simpa [z] using Flag.reg_le t (lt_add_one b))⟩, fun _ => h.le le_rfl, Flag.reg_ae t⟩

theorem exists_isFlag (h : IsBdd y) : ∃ p, IsFlag p ∧ Presents y p := by
  choose p i e using fun t => exists_col (y t)
  refine ⟨p, ⟨fun l => (col_le (i _)).1 (by simpa only [e] using y.antitone l), h.imp fun b h => ⟨?_, ?_⟩⟩, i, .of_forall e⟩
  · simpa using (col_le (A := 1) (i (-b))).1 (by simp [← e, h])
  · simpa using ((col_le (A := p b) (mul_zero 0)).1 (by simp [← e, h])).symm

variable (R) in
def fibre [DecidableEq β] (π : α → β) (b : β) : Matrix α α R := diagonal fun a => if π a = b then 1 else 0

theorem presents_obs_levels_fibre [Fintype β] [DecidableEq β] (π : α → β) (f : β → ℝ) : Presents (obs fun a => f (π a)) (levels (fibre R π) f) := by
  have (t : ℝ) : levels (fibre R π) f t = diagonal fun a => if t ≤ f (π a) then 1 else 0 := by
    ext a b; by_cases a = b <;> simp [levels, fibre, Matrix.sum_apply, *]
  have i (t) : levels (fibre R π) f t * levels (fibre R π) f t = levels (fibre R π) f t := by simp +contextual [this]
  exact ⟨i, .of_forall fun t => by ext; rw [mem_col_idem (i t)]; simp [this, funext_iff, mulVec_diagonal, eq_comm (a := (0 : R))]⟩

namespace Presents
variable (h : Presents y p)
include h

protected theorem rep : Presents (rep κ y) fun t => compRingEquiv κ α R (scalar κ (p t)) := by
  have i (t) : compRingEquiv κ α R (scalar κ (p t)) * compRingEquiv κ α R (scalar κ (p t)) = compRingEquiv κ α R (scalar κ (p t)) := by
    rw [← map_mul, ← map_mul, h.idem]
  refine ⟨i, h.eq.mono fun t e => ?_⟩
  ext v; rw [mem_col_idem (i t)]
  simp [e, mem_col_idem (h.idem t), funext_iff, mulVec, dotProduct, Fintype.sum_prod_type_right, diagonal_apply, Matrix.ite_apply]

protected theorem move (e : α ≃ κ) : Presents (move e y) fun t => (p t).submatrix e.symm e.symm := by
  have i (t) : (p t).submatrix e.symm e.symm * (p t).submatrix e.symm e.symm = (p t).submatrix e.symm e.symm := by simp [h.idem]
  refine ⟨i, h.eq.mono fun t r => ?_⟩
  ext v; rw [mem_col_idem (i t)]
  simp [r, mem_col_idem (h.idem t), submatrix_mulVec_equiv, Equiv.comp_symm_eq]; rfl

variable [Nonempty α]

theorem excess (k : Presents z q) : Integrable (excess p q) ∧ gap p q = normalisedDist y z ^ 2 := by
  obtain ⟨i, j, a⟩ := integral_relDim_eq y z
  obtain ⟨i', j', b⟩ := integral_relDim_eq z y
  have e : (fun u : ℝ × ℝ => ((if u.2 < u.1 then exc (y u.1) (z u.2) else 0) + if u.2 < u.1 then exc (z u.1) (y u.2) else 0) / Fintype.card α)
      =ᵐ[volume] Fields.excess p q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.eq.and k.eq), Measure.quasiMeasurePreserving_snd.ae (h.eq.and k.eq)] with u s t
    unfold Fields.excess; split <;> simp [s, t, relDim_col (h.idem _), relDim_col (k.idem _), add_div]
  have int := ((j.add j').div_const _).congr e
  rw [Flag.joint_swap] at i'
  refine ⟨int, ?_⟩
  rw [gap_eq int, ← integral_congr_ae e, integral_div, integral_add j j', a, b, Flag.integral_swap y z, ← integral_add i (by exact i'.comp_measurable measurable_swap),
    normalisedDist, div_pow, Real.sq_sqrt (by simp), Flag.d2_sq_eq_integral, ← mul_div_assoc, ← integral_const_mul, Nat.card_eq_fintype_card]
  congr 2; ext u; obtain l | l := le_total u.1 u.2 <;> simp [l] <;> ring

theorem gap_zero [Fintype β] [DecidableEq β] (π : α → β) : gap p (levels (fibre R π) 0) = normalisedDist y 0 ^ 2 := by
  rw [(h.excess (presents_obs_levels_fibre π 0)).2]; congr; ext t; by_cases l : t ≤ 0 <;> simp [l, funext_iff, Flag.zero_apply]

theorem width [Fintype β] [DecidableEq β] (π : α → β) (f) : width p (fibre R π) f = wid y fun a => f (π a) := by
  have : ∑ b, ‖fibre R π b‖ * f b ^ 2 = (∑ a, f (π a) ^ 2) / Fintype.card α := by
    simp only [show ∀ A : Matrix α α R, ‖A‖ = mrank A / Fintype.card α from fun _ => rfl, fibre, mrank_diagonal, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]; simp [apply_ite]
  rw [Fields.width, h.gap_zero, (h.excess (presents_obs_levels_fibre π f)).2, (h.excess (presents_obs_levels_fibre π (-f))).2, this]
  simp [normalisedDist, div_pow, Flag.d2_sq, wid, norm_observable_sq, Pi.neg_def]; ring

end Presents
end GaussianCohomology.Fields
