import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.TubeBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.SmallConstantBounds

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
open Grand.Limit (majorant majorant_pos)
variable {P I J : Type} [Divisors P] {l : I → ℕ} {u v : I → P → ℝ} {b c : I → ℝ} {φ : ℝ → ℝ} {H : P → ℝ}

variable (l) in
def Slow (c : I → ℝ) : Prop := ∃ k : ℕ, ∀ i, |c i| ≤ (l i + 2) ^ k

theorem one_le_size (n : ℕ) : (1 : ℝ) ≤ n + 2 := by linarith [n.cast_nonneg (α := ℝ)]

theorem slow_of_le (C : ℝ) (k : ℕ) (h : ∀ i, |c i| ≤ C * (l i + 2) ^ k) : Slow l c :=
  let ⟨j, big⟩ := pow_unbounded_of_one_lt C one_lt_two
  ⟨j + k, fun i => by grw [h, big, pow_add]; gcongr; simp⟩

namespace Slow
theorem const (C : ℝ) : Slow l fun _ => C := slow_of_le |C| 0 (by simp)
theorem size : Slow l fun i => l i := ⟨1, by simp⟩
theorem of_le (h : Slow l c) (le : ∀ i, |b i| ≤ c i) : Slow l b := h.imp fun _ h i => (le i).trans (le_of_abs_le (h i))
theorem abs (h : Slow l c) : Slow l (|c ·|) := by simpa [Slow] using h
theorem neg (h : Slow l c) : Slow l (-c ·) := by simpa [Slow] using h
theorem comp (h : Slow l c) (e : J → I) : Slow (fun j => l (e j)) fun j => c (e j) := h.imp fun _ h _ => h _
theorem mul : Slow l b → Slow l c → Slow l fun i => b i * c i
  | ⟨j, h⟩, ⟨k, x⟩ => ⟨j + k, fun i => by grw [abs_mul, h, x, pow_add]⟩
theorem add : Slow l b → Slow l c → Slow l fun i => b i + c i
  | ⟨j, h⟩, ⟨k, x⟩ => slow_of_le 2 (j + k) fun i => by grw [abs_add_le, h, x, two_mul]; gcongr <;> simp [one_le_size]
theorem sub (h : Slow l b) (k : Slow l c) : Slow l fun i => b i - c i := h.add k.neg
theorem pow (h : Slow l c) (n : ℕ) : Slow l (c · ^ n) := let ⟨k, h⟩ := h; ⟨k * n, fun i => by grw [abs_pow, h, pow_mul]⟩
theorem power (k : ℕ) : Slow l fun i => (l i + 2) ^ k := (size.add (const 2)).pow k

theorem temperate (h : Slow l c) (t : φ.HasTemperateGrowth) : Slow l fun i => φ (c i) :=
  let ⟨k, C, le⟩ := t.2 0; ((const C).mul (((const 1).add h.abs).pow k)).of_le fun i => by simpa using le (c i)
end Slow

variable (l) in
abbrev Capped (f : I → P → ℝ) : Prop := Slow (fun x : I × P => l x.1) fun x => f x.1 x.2

variable (l) in
abbrev Sized (u : I → P → ℝ) : Prop := Capped l fun i p => u i p / majorant p

variable (l) in
def Semi (u : I → P → ℝ) : Prop := ∃ H, IsConvex H ∧ ∃ c, Slow l c ∧ ∀ i, IsConvex fun p => c i * H p + u i p

theorem Semi.eventually (h : Semi l u) : ∀ᶠ H in Polar.large P, ∀ᶠ k : ℕ in atTop, ∀ i, IsConvex fun p => (l i + 2) ^ k * H p + u i p := by
  obtain ⟨G, cG, c, ⟨j, s⟩, h⟩ := h
  refine (Polar.eventually_above cG).mono fun H a => (eventually_ge_atTop j).mono fun k le i => ?_
  exact (((h i).add (a.const_mul (show 0 ≤ (l i + 2 : ℝ) ^ k by positivity))).add
    (cG.const_mul (sub_nonneg.2 ((le_of_abs_le (s i)).trans (pow_le_pow_right₀ (one_le_size _) le))))).congr fun _ => by ring

theorem eventually_convex : ∀ᶠ H in Polar.large P, IsConvex H := by simpa using Polar.eventually_above (IsConvex.zero (P := P))

theorem Semi.of (h : ∀ i, IsConvex (u i)) : Semi l u := ⟨_, .zero, _, .const 0, by simpa⟩
theorem Semi.congr (h : Semi l u) (e : ∀ i p, v i p = u i p) : Semi l v := by rwa [funext₂ e]

theorem Semi.add (h : Semi l u) (k : Semi l v) : Semi l fun i p => u i p + v i p := by
  obtain ⟨H, c, h, k⟩ := (eventually_convex.and (h.eventually.and k.eventually)).exists
  obtain ⟨j, h, k⟩ := (h.and k).exists
  exact ⟨H, c, _, (Slow.const 2).mul (.power j), fun i => ((h i).add (k i)).congr fun _ => by ring⟩

variable (P l) in
def moderate : Submodule ℝ (I → P → ℝ) where
  carrier := {u | Sized l u ∧ ∀ c, Slow l c → Semi l fun i p => c i * u i p}
  zero_mem' := ⟨⟨0, by simp⟩, fun _ _ => .of fun _ => by simpa using .zero⟩
  add_mem' h k := ⟨by simpa only [Sized, Capped, Pi.add_apply, add_div] using h.1.add k.1, fun c s => ((h.2 c s).add (k.2 c s)).congr fun _ _ => mul_add ..⟩
  smul_mem' a _ h := ⟨by simpa [Sized, mul_div_assoc] using (Slow.const a).mul h.1, fun _ s => (h.2 _ (s.mul (.const a))).congr fun _ _ => (mul_assoc ..).symm⟩

theorem semi_of_mem (h : u ∈ moderate P l) : Semi l u := by simpa using h.2 _ (.const 1)

theorem Semi.both (h : Semi l u) (k : Semi l (-u)) : ∀ᶠ H in Polar.large P, ∀ᶠ j : ℕ in atTop, ∀ i a b, |a| ≤ b → IsConvex fun p => b * ((l i + 2) ^ j * H p) + a * u i p :=
  (h.eventually.and k.eventually).mono fun _ x => (x.1.and x.2).mono fun _ x i a b le =>
    (((x.1 i).const_mul (show 0 ≤ (b + a) / 2 by linarith [abs_le.1 le])).add ((x.2 i).const_mul (show 0 ≤ (b - a) / 2 by linarith [abs_le.1 le]))).congr fun _ => by dsimp; ring

theorem moderate_of_semi (s : Sized l u) (h : Semi l u) (k : Semi l (-u)) : u ∈ moderate P l := by
  obtain ⟨H, cH, h⟩ := (eventually_convex.and (h.both k)).exists
  obtain ⟨j, h⟩ := h.exists
  exact ⟨s, fun c s => ⟨H, cH, _, s.abs.mul (.power j), fun i => by simpa only [mul_assoc] using h i _ _ le_rfl⟩⟩

theorem moderate_congr (h : u ∈ moderate P l) (e : ∀ i p, v i p = u i p) : v ∈ moderate P l := by rwa [funext₂ e]

theorem moderate_div (h : u ∈ moderate P l) (i) : u i ∈ (whole P).Div := by
  obtain ⟨H, cH, c, -, h⟩ := semi_of_mem h
  convert sub_mem (Space.mem_div (Y := whole P) (h i)) (Submodule.smul_mem _ (c i) (Space.mem_div (Y := whole P) cH)) using 1; ext; simp

theorem sized_const (h : IsConvex H) : Sized l fun _ => H :=
  let ⟨M, s⟩ := h.exists_size; (Slow.const M).of_le fun x => by rw [abs_div, abs_of_pos (majorant_pos _), div_le_iff₀ (majorant_pos _)]; exact s _

theorem moderate_const {u : P → ℝ} (d : u ∈ (whole P).Div) : (fun _ => u) ∈ moderate P l :=
  (Submodule.span_le (p := (moderate P l).comap LinearMap.const)).2 (fun H (c : IsConvex H) =>
    moderate_of_semi (sized_const c) (.of fun _ => c) ⟨H, c, _, .const 1, fun _ => by simpa using .zero⟩) d

theorem moderate_smul (s : Slow l c) (h : u ∈ moderate P l) : (fun i => c i • u i) ∈ moderate P l :=
  ⟨by simpa [Sized, mul_div_assoc] using (s.comp Prod.fst).mul h.1, fun _ t => (h.2 _ (t.mul s)).congr fun _ _ => (mul_assoc ..).symm⟩

theorem moderate_comp (h : u ∈ moderate P l) (e : J → I) : (fun j => u (e j)) ∈ moderate P fun j => l (e j) :=
  have key {u} (h : u ∈ moderate P l) : Semi (fun j => l (e j)) fun j => u (e j) := let ⟨H, c, _, s, h⟩ := semi_of_mem h; ⟨H, c, _, s.comp e, fun _ => h _⟩
  moderate_of_semi (h.1.comp (Prod.map e id)) (key h) (key (neg_mem h))

variable (P) in
abbrev growing : Submodule ℝ (ℕ → P → ℝ) := moderate P id

theorem growing_of_semi {u : ℕ → P → ℝ} (s : Sized id u) (h : Semi id u) : u ∈ growing P := by
  obtain ⟨H, cH, c, slow, h⟩ := h
  have base := moderate_smul slow (moderate_const (Space.mem_div (Y := whole P) cH))
  have size : Sized id fun n p => c n * H p + u n p := by simpa [Sized, Capped, add_div] using base.1.add s
  have two (n : ℕ) : (2 : ℝ) ≤ n + 2 := by simp
  have grows : Infinity.True.Grows (fun n : ℕ => (n + 2 : ℝ)) fun n p => c n * H p + u n p := size.elim fun k le => (eventually_ge_atTop k).mono fun a big n =>
    have s : Grand.Limit.SizeLE (fun p => c n * H p + u n p) ((n + 2) ^ a) := fun p => by
      have := (le (n, p)).trans (pow_le_pow_right₀ (one_le_size _) big)
      rwa [abs_div, abs_of_pos (majorant_pos _), div_le_iff₀ (majorant_pos _)] at this
    ⟨s, _, s, (h n).dominates⟩
  obtain ⟨G, cG, k⟩ := (eventually_convex.and (grows.eventually two (mod_cast (summable_nat_add_iff 2).2 (Real.summable_nat_pow_inv.2 one_lt_two)))).exists
  obtain ⟨a, k⟩ := k.exists
  exact moderate_congr (sub_mem (moderate_of_semi size (.of h) ⟨G, cG, _, .power a, fun n => (k n).2⟩) base) (by simp)

theorem growing_sup {u v} (h : u ∈ growing P) (k : v ∈ growing P) : u ⊔ v ∈ growing P := by
  obtain ⟨H, c, a, b⟩ := (eventually_convex.and ((semi_of_mem h).eventually.and (semi_of_mem k).eventually)).exists
  obtain ⟨j, a, b⟩ := (a.and b).exists
  refine growing_of_semi ((h.1.abs.add k.1.abs).of_le fun x => ?_) ⟨H, c, _, .power j, fun i => ((a i).max (b i)).congr fun _ => max_add_add_left ..⟩
  obtain e | e := max_choice (u x.1 x.2) (v x.1 x.2) <;> simp [e]

theorem growing_inf {u v} (h : u ∈ growing P) (k : v ∈ growing P) : u ⊓ v ∈ growing P := by simpa [neg_sup] using neg_mem (growing_sup (neg_mem h) (neg_mem k))

theorem temperate_deriv (t : φ.HasTemperateGrowth) : (deriv φ).HasTemperateGrowth :=
  ⟨(contDiff_infty_iff_deriv.1 t.1).2, fun n => by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ'] using t.2 (n + 1)⟩

theorem temperate_sigmoid : Real.sigmoid.HasTemperateGrowth := by
  have poly n : ∃ q : Polynomial ℝ, iteratedDeriv n Real.sigmoid = fun x => q.eval (Real.sigmoid x) := by
    induction n with
    | zero => exact ⟨.X, by simp⟩
    | succ n ih =>
      obtain ⟨q, e⟩ := ih
      exact ⟨q.derivative * (.X * (1 - .X)), funext fun x => by simpa [iteratedDeriv_succ, e, Function.comp_def] using ((q.hasDerivAt _).comp x (Real.hasDerivAt_sigmoid x)).deriv⟩
  refine ⟨contDiff_sigmoid.of_le le_top, fun n => ?_⟩
  obtain ⟨q, e⟩ := poly n
  obtain ⟨C, h⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn q.continuousOn
  exact ⟨0, C, fun x => by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, e] using h _ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩⟩

theorem deriv_softplus : deriv (fun x => Real.log (1 + Real.exp x)) = Real.sigmoid := funext fun x => by
  rw [(((Real.hasDerivAt_exp x).const_add 1).log (by positivity)).deriv, Real.sigmoid_def, Real.exp_neg]; field_simp; ring

theorem temperate_softplus : (fun x => Real.log (1 + Real.exp x)).HasTemperateGrowth := by
  refine ⟨.log (by fun_prop) fun _ => by positivity, fun n => ?_⟩
  obtain _ | n := n
  · refine ⟨1, 1, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.log_nonneg (by simp [Real.exp_nonneg])), Real.log_le_iff_le_exp (by positivity), one_mul, pow_one, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1, Real.one_le_exp (norm_nonneg x), Real.exp_le_exp.2 (Real.le_norm_self x)]
  · simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', deriv_softplus] using temperate_sigmoid.2 n

theorem exists_temperate {s K : Set ℝ} (o : IsOpen s) (h : ContDiffOn ℝ (⊤ : ℕ∞) φ s) (k : IsCompact K) (sub : K ⊆ s) : ∃ ψ : ℝ → ℝ, ψ.HasTemperateGrowth ∧ ∀ x ∈ K, ψ =ᶠ[𝓝 x] φ := by
  obtain ⟨L, cL, inner, outer⟩ := exists_compact_between k o sub
  obtain ⟨χ, one, zero, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (modelWithCornersSelf ℝ ℝ) (n := ⊤) k.isClosed inner
  refine ⟨fun x => χ x * φ x, (HasCompactSupport.intro cL zero).mul_right.hasTemperateGrowth (contDiff_iff_contDiffAt.2 fun x => ?_),
    fun x m => (one.filter_mono (nhds_le_nhdsSet m)).mono fun _ e => by simp [e]⟩
  by_cases m : x ∈ L
  · exact χ.contMDiff.contDiff.contDiffAt.mul (h.contDiffAt (o.mem_nhds (outer m)))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (mem_of_superset (cL.isClosed.compl_mem_nhds m) fun y m => by simp [zero y m])

end FormsAsCovers.Summit.Height
