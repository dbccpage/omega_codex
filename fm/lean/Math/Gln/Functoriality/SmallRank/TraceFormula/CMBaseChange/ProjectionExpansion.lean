import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
open scoped Topology ComplexConjugate InnerProductSpace Classical
open Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.TraceProjectionExpansion
open SimpleTraceFormula
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
structure IsCompleteOrthogonalProjections (P : κ → E →L[ℂ] E) : Prop where
  st : ∀ a, star (P a) = P a
  sq : ∀ a, P a * P a = P a
  orth : ∀ a b, a ≠ b → P a * P b = 0
  cm : ∀ y, (∀ a, P a y = 0) → y = 0
variable {P : κ → E →L[ℂ] E} (h : IsCompleteOrthogonalProjections P)
include h
theorem IsCompleteOrthogonalProjections.sa (a) (x y : E) : ⟪P a x, y⟫_ℂ = ⟪x, P a y⟫_ℂ := by
  have := ContinuousLinearMap.adjoint_inner_left (P a) y x
  rwa [← ContinuousLinearMap.star_eq_adjoint, h.st] at this
theorem IsCompleteOrthogonalProjections.idem (a) (x : E) : P a (P a x) = P a x :=
  congrArg (fun T : E →L[ℂ] E => T x) (h.sq a)
theorem IsCompleteOrthogonalProjections.zero {a b} (q : a ≠ b) (x : E) : P a (P b x) = 0 :=
  congrArg (fun T : E →L[ℂ] E => T x) (h.orth a b q)
theorem IsCompleteOrthogonalProjections.ip {a b} (q : a ≠ b) (x y : E) : ⟪P a x, P b y⟫_ℂ = 0 := by
  rw [h.sa, h.zero q, inner_zero_right]
theorem IsCompleteOrthogonalProjections.ip2 (a) (x y : E) : ⟪P a x, P a y⟫_ℂ = ⟪x, P a y⟫_ℂ := by rw [h.sa, h.idem]
theorem IsCompleteOrthogonalProjections.norm_sum_proj_sq (S : Finset κ) (v : E) : ‖∑ a ∈ S, P a v‖ ^ 2 = ∑ a ∈ S, ‖P a v‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), ih]
    have : ⟪P a v, ∑ b ∈ S, P b v⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun b hb => h.ip (fun e : a = b => ha (by rw [e]; exact hb)) v v
    rw [this]; simp
theorem IsCompleteOrthogonalProjections.bessel (S : Finset κ) (v : E) : ∑ a ∈ S, ‖P a v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have k := norm_sub_sq (𝕜 := ℂ) v (∑ a ∈ S, P a v)
  have e : RCLike.re ⟪v, ∑ a ∈ S, P a v⟫_ℂ = ∑ a ∈ S, ‖P a v‖ ^ 2 := by
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h.ip2, inner_self_eq_norm_sq]
  rw [e, h.norm_sum_proj_sq] at k
  nlinarith [sq_nonneg ‖v - ∑ a ∈ S, P a v‖]
theorem IsCompleteOrthogonalProjections.one (a) (v : E) : ‖P a v‖ ^ 2 ≤ ‖v‖ ^ 2 := by simpa using h.bessel {a} v
theorem IsCompleteOrthogonalProjections.sm (v : E) : Summable fun a => ‖P a v‖ ^ 2 :=
  summable_of_sum_le (fun _ => by positivity) fun S => h.bessel S v
theorem IsCompleteOrthogonalProjections.tsm (v : E) : ∑' a, ‖P a v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
  (h.sm v).tsum_le_of_sum_le fun S => h.bessel S v
theorem IsCompleteOrthogonalProjections.auxiliary_fact₃ (v : E) : Summable fun a => P a v := by
  refine summable_iff_vanishing_norm.2 fun ε ε0 => ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (h.sm v) (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have := hs t ht
  rw [← h.norm_sum_proj_sq, Real.norm_of_nonneg (by positivity)] at this
  exact lt_of_pow_lt_pow_left₀ 2 ε0.le this
theorem IsCompleteOrthogonalProjections.hs (v : E) : HasSum (fun a => P a v) v := by
  have s := h.auxiliary_fact₃ v
  have z : v - ∑' a, P a v = 0 := h.cm _ fun b => by
    rw [map_sub, (P b).map_tsum s, tsum_eq_single b fun a q => h.zero q.symm v, h.idem, sub_self]
  have k := s.hasSum
  rwa [← sub_eq_zero.1 z] at k
def AA (P : κ → E →L[ℂ] E) (u w : ℕ → E) (q : ℕ × κ) : ℂ := ⟪w q.1, P q.2 (u q.1)⟫_ℂ
def BB (P : κ → E →L[ℂ] E) (u w : ℕ → E) (q : ℕ × κ) : ℝ := (‖P q.2 (w q.1)‖ ^ 2 + ‖P q.2 (u q.1)‖ ^ 2) / 2
theorem IsCompleteOrthogonalProjections.norm_expansionTerm_le_majorant (u w : ℕ → E) (q) : ‖AA P u w q‖ ≤ BB P u w q := by
  have := norm_inner_le_norm (𝕜 := ℂ) (P q.2 (w q.1)) (P q.2 (u q.1))
  rw [h.ip2] at this
  refine this.trans ?_
  show _ ≤ (_ + _) / 2
  nlinarith [sq_nonneg (‖P q.2 (w q.1)‖ - ‖P q.2 (u q.1)‖)]
theorem IsCompleteOrthogonalProjections.sB {u w : ℕ → E} (su : Summable fun i => ‖u i‖ ^ 2) (sw : Summable fun i => ‖w i‖ ^ 2) :
    Summable (BB P u w) := by
  have b0 : 0 ≤ BB P u w := fun q => by
    show 0 ≤ (‖P q.2 (w q.1)‖ ^ 2 + ‖P q.2 (u q.1)‖ ^ 2) / 2
    positivity
  have f1 : ∀ i, Summable fun a => BB P u w (i, a) := fun i => by
    have : Summable fun a => (‖P a (w i)‖ ^ 2 + ‖P a (u i)‖ ^ 2) / 2 := ((h.sm (w i)).add (h.sm (u i))).div_const 2
    exact this
  have f2 : ∀ i, ∑' a, BB P u w (i, a) ≤ (‖w i‖ ^ 2 + ‖u i‖ ^ 2) / 2 := fun i => by
    show ∑' a, (‖P a (w i)‖ ^ 2 + ‖P a (u i)‖ ^ 2) / 2 ≤ _
    rw [tsum_div_const, (h.sm _).tsum_add (h.sm _)]
    linarith [h.tsm (w i), h.tsm (u i)]
  have f3 : Summable fun i => (‖w i‖ ^ 2 + ‖u i‖ ^ 2) / 2 := (sw.add su).div_const 2
  have f4 : Summable fun i => ∑' a, BB P u w (i, a) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun a => b0 (i, a)) f2 f3
  exact (summable_prod_of_nonneg b0).2 ⟨f1, f4⟩
theorem IsCompleteOrthogonalProjections.sA {u w : ℕ → E} (su : Summable fun i => ‖u i‖ ^ 2) (sw : Summable fun i => ‖w i‖ ^ 2) :
    Summable fun q => ‖AA P u w q‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h.norm_expansionTerm_le_majorant u w) (h.sB su sw)
theorem IsCompleteOrthogonalProjections.fib (u w : ℕ → E) (i) : HasSum (fun a => AA P u w (i, a)) ⟪w i, u i⟫_ℂ :=
  (innerSL ℂ (w i)).hasSum (h.hs (u i))
theorem IsCompleteOrthogonalProjections.tr {T : E →L[ℂ] E} {u w : ℕ → E} (su : Summable fun i => ‖u i‖ ^ 2) (sw : Summable fun i => ‖w i‖ ^ 2)
    (hv : ∀ v, HasSum (fun i => ⟪w i, v⟫_ℂ • u i) (T v)) (a) {t : ℂ} (ft : HasSum (fun i => AA P u w (i, a)) t) :
    HasTr (P a * T * P a) t := by
  refine ⟨fun i => P a (u i), fun i => P a (w i), ?_, ?_, fun v => ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => h.one a _) su
  · exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => h.one a _) sw
  · have k := (P a).hasSum (hv (P a v))
    have e : (fun i => ⟪P a (w i), v⟫_ℂ • P a (u i)) = fun i => P a (⟪w i, P a v⟫_ℂ • u i) := funext fun i => by
      rw [map_smul, h.sa]
    rw [e]; exact k
  · have e : (fun i => ⟪P a (w i), P a (u i)⟫_ℂ) = fun i => AA P u w (i, a) := funext fun i => h.ip2 a _ _
    rw [e]; exact ft
theorem IsCompleteOrthogonalProjections.exp {T : E →L[ℂ] E} {x : ℂ} (hT : HasTr T x) : ∃ t : κ → ℂ, (∀ a, HasTr (P a * T * P a) (t a)) ∧
    (Summable fun a => ‖t a‖) ∧ HasSum t x := by
  obtain ⟨u, w, su, sw, hv, hx⟩ := hT
  have sA := h.sA su sw
  have sA' : Summable (AA P u w) := sA.of_norm
  have tot : HasSum (fun i => ⟪w i, u i⟫_ℂ) (∑' q, AA P u w q) := sA'.hasSum.prod_fiberwise (h.fib u w)
  have ex : ∑' q, AA P u w q = x := tot.unique hx
  have sS : Summable fun q : κ × ℕ => AA P u w q.swap := sA'.prod_symm
  have sN : Summable fun q : κ × ℕ => ‖AA P u w q.swap‖ := sA.prod_symm
  have ft : ∀ a, HasSum (fun i => AA P u w (i, a)) (∑' i, AA P u w (i, a)) := fun a => (sS.prod_factor a).hasSum
  have k := (summable_prod_of_nonneg fun _ => norm_nonneg _).1 sN
  refine ⟨fun a => ∑' i, AA P u w (i, a), fun a => h.tr su sw hv a (ft a), ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => norm_tsum_le_tsum_norm (k.1 a)) k.2
  · have k2 := sS.hasSum.prod_fiberwise ft
    rw [← ex]
    have e : ∑' q : κ × ℕ, AA P u w q.swap = ∑' q, AA P u w q := (Equiv.prodComm κ ℕ).tsum_eq (AA P u w)
    rwa [e] at k2
end UnitaryWhittaker.R.TraceProjectionExpansion
