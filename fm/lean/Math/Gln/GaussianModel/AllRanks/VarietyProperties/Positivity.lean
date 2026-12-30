import Gln.GaussianModel.AllRanks.Defs.Shtukas
import Gln.GaussianModel.AllRanks.Toric.Chow
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.Places

noncomputable section
namespace Grand.Export
open Filter Topology Limit Limit.Build
open Chow (of)
variable {n : ℕ}

variable (n) in
theorem exists_majorant (k : ℕ) : ∀ᶠ s in atTop, ∀ K ≥ (1 : ℝ), ∃ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) ∧
    ∀ {c : Chain n} {m}, c.HasMajorant φ m → HasOrder s c ∧ K * maj s c ≤ m := by
  obtain ⟨l, -, ψ, sum, cube⟩ := Build.exists_cube n k
  filter_upwards [eventually_ge_atTop l] with s le C one
  have hC := one_pos.trans_le one
  refine ⟨fun i => C • ψ i, (sum.mul_left |C|).of_nonneg_of_le (fun _ => Test.gauge_nonneg ..) fun i => (gauge_le_size ..).trans_eq (size_smul ..), fun {c m} h => ?_⟩
  obtain ⟨o, b⟩ := hasOrder_and_majorant_le (k := l) (c := c) (M := m / C) fun φ s => let ⟨a, b, e⟩ := cube ⟨φ, s⟩; hasSum_le (fun i => (le_abs_self _).trans <| by
    simpa [abs_of_pos hC, hC.ne'] using mul_le_of_le_one_left (abs_nonneg (c.val (ψ i))) (b i)) (e c) (HasSum.div_const h C)
  exact (o.mono le).imp id fun l => (le_div_iff₀' hC).1 (l.trans b)

theorem eventually_abs_toric_le_mul_maj {D : Val (Exponent n) → ℝ} (a : IsToric D) (s) : ∀ᶠ K in atTop, ∀ c : Chain n, HasOrder s c → |D c.val| ≤ K * maj s c := by
  obtain ⟨t, h⟩ := a.exists_abs_le
  filter_upwards [eventually_ge_atTop (2 * ∑ φ ∈ t, size s φ)] with K l c o
  have := o.nonneg
  grw [h, ← l, mul_assoc, Finset.sum_mul]; gcongr; exact o.abs_le le_rfl

variable [HasField n]

def IsPositive (Y : Numbers (Exponent n) (2 * frank n)) (s : ℕ) : Prop :=
  ∀ K ≥ (1 : ℝ), ∃ C : ℝ, ∀ m, m = 2 * frank n - 1 → ∀ ε ≥ 0, ∀ (D) (Δ : Fin m → Val (Exponent n) → ℝ), IsToric D → (∀ j, IsPolytope (Δ j)) →
    (∀ c : Chain n, c.IsFixed → HasOrder s c → -(ε * maj s c) ≤ D c.val ∧ ∀ j, |Δ j c.val| ≤ K * maj s c) → -(C * ε) ≤ Y.num (of D * ∏ j, of (Δ j))

theorem isPositive {Y : Numbers (Exponent n) (2 * frank n)} (places : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) → Y.SeesChains φ) :
    ∀ᶠ s in atTop, IsPositive Y s := by
  obtain ⟨k, sees⟩ := places
  filter_upwards [exists_majorant n k] with s h K one
  obtain ⟨φ, sum, under⟩ := h K one
  refine (sees φ sum).imp fun C h => ?_
  rintro _ rfl ε z D Δ a p l
  refine le_of_tendsto (f := fun δ => -(C * δ)) (x := 𝓝[>] ε) (Continuous.continuousWithinAt (by fun_prop)) <|
    eventually_nhdsWithin_of_forall fun δ (k : ε < δ) => h δ D Δ (z.trans_lt k) a p fun c m f hm => ?_
  obtain ⟨o, u⟩ := under hm
  exact (l c f o).imp (le_trans (neg_le_neg (mul_le_mul k.le ((le_mul_of_one_le_left o.nonneg one).trans u) o.nonneg (z.trans k.le)))) fun b j => (b j).trans u

structure Approximates (s : ℕ) (D : ℕ → Val (Exponent n) → ℝ) (E : Chain n → ℝ) : Prop where
  toric (j) : IsToric (D j)
  near : ∀ ε > 0, ∀ᶠ j in atTop, ∀ c : Chain n, c.IsFixed → HasOrder s c → |E c - D j c.val| ≤ ε * maj s c

namespace IsPositive
variable {Y : Numbers (Exponent n) (2 * frank n)} {s : ℕ} (y : IsPositive Y s) {P H Z Z' : Val (Exponent n) → ℝ} (h : IsPolytope H)
include y h

theorem exists_le (p : IsPolytope P) : ∃ C > 0, ∀ ε ≥ 0, ∀ {D}, IsToric D → (∀ c : Chain n, c.IsFixed → HasOrder s c → -(ε * maj s c) ≤ D c.val) →
    -(C * ε) ≤ Y.num (of P * of D * of H ^ (2 * frank n - 2)) := by
  obtain ⟨K, one, u, v⟩ := ((eventually_ge_atTop 1).and ((eventually_abs_toric_le_mul_maj p.toric s).and (eventually_abs_toric_le_mul_maj h.toric s))).exists
  obtain ⟨C, y⟩ := y K one
  refine ⟨max C 1, by positivity, fun ε z D a l => ?_⟩
  grw [← le_max_left]
  simpa [Fin.prod_univ_succ, mul_left_comm, mul_assoc] using y (2 * frank n - 2 + 1) (by have := fieldRank_pos n; omega) ε z D (Fin.cons P fun _ => H) a
    (Fin.cases p fun _ => h) fun c f o => ⟨l c f o, Fin.cases (u c o) fun _ => v c o⟩

theorem eq_mul {a : ℝ} (z : IsToric Z) (z' : IsToric Z') (e : ∀ c : Chain n, c.IsFixed → Z' c.val = a * Z c.val) {D} (t : IsToric D) :
    Y.num (of Z' * of D * of H ^ (2 * frank n - 2)) = a * Y.num (of Z * of D * of H ^ (2 * frank n - 2)) := by
  let _ : Module ℚ (Exponent n) := .compHom _ (algebraMap ℚ ℝ)
  have le {P Z'} {a : ℝ} (p : IsPolytope P) (z' : IsToric Z') (e : ∀ c : Chain n, c.IsFixed → Z' c.val = a * Z c.val) :
      a * Y.num (of P * of Z * of H ^ (2 * frank n - 2)) ≤ Y.num (of P * of Z' * of H ^ (2 * frank n - 2)) := by
    obtain ⟨C, -, y⟩ := y.exists_le h p
    obtain ⟨K, k, b⟩ := ((eventually_ge_atTop 0).and (eventually_abs_toric_le_mul_maj z s)).exists
    suffices ∀ q : ℝ, -(C * (|a - q| * K)) ≤ Y.num (of P * of Z' * of H ^ (2 * frank n - 2)) - q * Y.num (of P * of Z * of H ^ (2 * frank n - 2)) by
      simpa using this a
    refine fun q => Rat.denseRange_cast.induction_on q (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
    have t : IsToric ((q : ℝ) • Z) := by fun_prop
    simpa [Chow.of_sub z' t, Chow.of_ratCast_smul z, mul_sub, sub_mul] using y (|a - q| * K) (by positivity) (z'.sub t) fun c f o => neg_le_of_abs_le <| by
      grw [Pi.sub_apply, e c f, Pi.smul_apply, smul_eq_mul, ← sub_mul, abs_mul, b c o, mul_assoc]
  have eq {P} (p : IsPolytope P) : Y.num (of P * of Z' * of H ^ (2 * frank n - 2)) = a * Y.num (of P * of Z * of H ^ (2 * frank n - 2)) :=
    le_antisymm (by simpa [Chow.of_neg] using le (a := -a) p z'.neg fun c f => by simp [e c f]) (le p z' e)
  obtain ⟨P, p, p'⟩ := isToric_iff.1 t
  simpa only [Chow.of_add t p.toric, add_mul, map_add, mul_add, eq p, add_left_inj, mul_comm (of D)] using eq p'

theorem exists_tendsto (p : IsPolytope P) {D E} (a : Approximates s D E) (pos : 0 ≤ E) :
    ∃ r ≥ 0, Tendsto (fun j => Y.num (of P * of (D j) * of H ^ (2 * frank n - 2))) atTop (𝓝 r) := by
  obtain ⟨C, c0, y⟩ := y.exists_le h p
  obtain ⟨r, t⟩ := cauchySeq_tendsto_of_complete (u := fun j => Y.num (of P * of (D j) * of H ^ (2 * frank n - 2))) <| Metric.cauchySeq_iff.2 fun δ z => by
    obtain ⟨ε, e, l⟩ := exists_pos_mul_lt z C
    refine (eventually_atTop.1 (a.near _ (half_pos e))).imp fun N b i u j v => ?_
    have key {i j} (u : i ≥ N) (v : j ≥ N) := y ε e.le ((a.toric i).sub (a.toric j)) fun c f o => by
      rw [Pi.sub_apply]; linarith [le_of_abs_le (b i u c f o), neg_le_of_abs_le (b j v c f o)]
    simp only [Chow.of_sub (a.toric _) (a.toric _), mul_sub, sub_mul, map_sub] at key
    exact abs_lt.2 ⟨by linarith [key u v], by linarith [key v u]⟩
  refine ⟨r, le_of_forall_lt_imp_le_of_dense fun δ z => ?_, t⟩
  have e := div_pos (neg_pos.2 z) c0
  refine ge_of_tendsto t ((a.near _ e).mono fun j b => le_of_eq_of_le (by field_simp) (y _ e.le (a.toric j) fun c f o => ?_))
  linarith [le_of_abs_le (b c f o), show 0 ≤ E c from pos c]
end IsPositive
end Grand.Export
