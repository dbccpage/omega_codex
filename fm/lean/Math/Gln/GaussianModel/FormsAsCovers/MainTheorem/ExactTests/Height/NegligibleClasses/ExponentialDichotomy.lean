import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.GreenChainRule

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
variable {P I : Type} [Divisors P] {φ ψ : ℝ → ℝ}

theorem temperate_step : Real.smoothTransition.HasTemperateGrowth := by
  refine ⟨Real.smoothTransition.contDiff, fun n => ?_⟩
  obtain _ | n := n
  · exact ⟨0, 1, fun x => by simp [abs_of_nonneg, Real.smoothTransition.nonneg, Real.smoothTransition.le_one]⟩
  have compact : HasCompactSupport (deriv Real.smoothTransition) := .intro (isCompact_Icc (a := 0) (b := 1)) fun x out => (not_and_or.1 out).elim
    (fun h => IsLocalMin.deriv_eq_zero (.of_forall fun _ => by simp [Real.smoothTransition.zero_of_nonpos (le_of_not_ge h), Real.smoothTransition.nonneg]))
    fun h => IsLocalMax.deriv_eq_zero (.of_forall fun _ => by simp [Real.smoothTransition.one_of_one_le (le_of_not_ge h), Real.smoothTransition.le_one])
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ'] using (compact.hasTemperateGrowth (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2).2 n

theorem temperate_div (a : φ.HasTemperateGrowth) (b : ψ.HasTemperateGrowth) (one : ∀ x, 1 ≤ ψ x) : (φ / ψ).HasTemperateGrowth := by
  refine ⟨a.1.div b.1 fun x => by linarith [one x], fun n => ?_⟩
  induction n generalizing φ ψ with
  | zero => exact (a.2 0).imp fun _ => .imp fun _ h x => (h x).trans' (by simpa using div_le_self (abs_nonneg (φ x)) ((one x).trans (le_abs_self _)))
  | succ n ih =>
    have e : deriv (φ / ψ) = (deriv φ * ψ - φ * deriv ψ) / ψ ^ 2 := funext fun x => deriv_div (a.1.differentiable (by simp) x) (b.1.differentiable (by simp) x) (by linarith [one x])
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', e] using ih (((temperate_deriv a).mul b).sub (a.mul (temperate_deriv b))) (b.pow 2) fun x => one_le_pow₀ (one x)

theorem exists_inverse : ∃ φ : ℝ → ℝ, φ.HasTemperateGrowth ∧ ∀ x ≥ 2, x * φ x = 1 :=
  ⟨_, temperate_div (ψ := fun x => x ^ 2 + Real.smoothTransition (2 - x ^ 2)) .id' (.add (by fun_prop) (temperate_step.comp (f := fun x : ℝ => 2 - x ^ 2) (by fun_prop))) fun x =>
    (le_total 1 (x ^ 2)).elim (le_add_of_le_of_nonneg · (Real.smoothTransition.nonneg _)) fun _ => le_add_of_nonneg_of_le (sq_nonneg x) (Real.smoothTransition.one_of_one_le (by linarith)).ge,
    fun x two => by rw [Pi.div_apply, Real.smoothTransition.zero_of_nonpos (by nlinarith), add_zero]; field_simp⟩

namespace Scope
variable (S : Scope P I) (Ω : Set (I × P))

def germ : S.C →ₐ[ℂ] ComplexifiedQuotient (S.tiny (S.filter ⊓ 𝓟 Ω)) := ComplexifiedQuotient.map (.id ..) fun _ h k => (h k).filter_mono inf_le_left

theorem germ_of (f) : S.germ Ω (ComplexifiedQuotient.of _ f) = ComplexifiedQuotient.of _ f := ComplexifiedQuotient.map_of ..

def within : Ideal (S.A ⊗[ℂ] S.C) where
  carrier := {ω | ∀ χ : S.reals, (∀ x ∉ Ω, χ.1 x.1 x.2 = 0) → 1 ⊗ₜ ComplexifiedQuotient.of _ χ * ω ∈ S.greens.null}
  zero_mem' := by simp
  add_mem' h k χ s := mul_add (1 ⊗ₜ[ℂ] ComplexifiedQuotient.of _ χ : S.A ⊗[ℂ] S.C) .. ▸ add_mem (h χ s) (k χ s)
  smul_mem' c _ h χ s := by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c (h χ s)

def stalk : S.greens.Stalk where
  K := RingHom.ker (S.germ Ω)
  J := S.within Ω
  null _ h _ _ := Ideal.mul_mem_left _ _ h
  zero {f} h := by
    have real {f χ : S.reals} (h : f ∈ S.tiny (S.filter ⊓ 𝓟 Ω)) (s : ∀ x ∉ Ω, χ.1 x.1 x.2 = 0) :
        ComplexifiedQuotient.of (S.tiny S.filter) χ * ComplexifiedQuotient.of _ f = 0 ∧ ∀ k, S.green (ComplexifiedQuotient.of _ f) * S.green (ComplexifiedQuotient.of _ k * ComplexifiedQuotient.of _ χ) = 0 := by
      replace h k := (eventually_inf_principal.1 (h k)).mono fun x h => (em _).symm.imp (s x) h
      simp only [← map_mul, green_of]
      refine ⟨ComplexifiedQuotient.of_eq_zero.2 (tiny_of_slow χ.2.1.abs fun k => (h k).mono fun x h p => h.elim (by simp [·]) fun h => (abs_mul ..).trans_le (by grw [h p])),
        fun g => cl_mul_small (moderate_reals f.2) (moderate_reals (g * χ).2) fun k => (h k).mono fun x h => ?_⟩
      have pos := S.z_nonneg x.2
      dsimp; split_ifs with e
      · simp; positivity
      simp only [mul_eq_zero, not_or] at e
      grw [abs_mul, h.resolve_left e.2.2 (pos.lt_of_ne' e.1), abs_of_nonneg pos, mul_one_div]
    obtain ⟨a, b, rfl⟩ := ComplexifiedQuotient.exists_eq f
    simp only [RingHom.mem_ker, map_add, map_smul, germ_of, ComplexifiedQuotient.eq_zero_iff] at h
    refine ⟨fun χ s => by simp [mul_add, (real h.1 s).1, (real h.2 s).1], fun χ s => GreenClassMap.null_of_eval fun k => ?_⟩
    obtain ⟨c, d, rfl⟩ := ComplexifiedQuotient.exists_eq k
    simp [GreenClassMap.eval, greens, mul_add, add_mul, (real h.1 s).2, (real h.2 s).2]
  real {ι _ f} h i := by
    choose a b e using fun i => ComplexifiedQuotient.exists_eq (f i)
    simp only [e, ComplexifiedQuotient.mul_star, ← map_sum, RingHom.mem_ker, germ_of, ComplexifiedQuotient.of_eq_zero] at h
    simp only [e, RingHom.mem_ker, map_add, map_smul, germ_of, ComplexifiedQuotient.eq_zero_iff]
    constructor <;> refine fun k => (h (k * 2)).mono fun x h p => abs_le_of_sq_le_sq (le_trans ?_ ((le_of_abs_le (h p)).trans_eq (by rw [pow_mul, one_div_pow]))) (by positivity) <;>
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] <;>
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => (a i).1 x.1 x.2 ^ 2 + (b i).1 x.1 x.2 ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))
    exacts [le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)]

variable {S Ω} {ω : S.A ⊗[ℂ] S.C}

theorem exists_local (ω : S.A ⊗[ℂ] S.C) : ∃ A B : S.reals → S.normed, (∀ χ, S.greens.eval (1 ⊗ₜ ComplexifiedQuotient.of _ χ * ω) = ComplexifiedQuotient.of _ (A χ) + Complex.I • ComplexifiedQuotient.of _ (B χ)) ∧
    ∀ χ χ' i, χ.1 i = χ'.1 i → (A χ).1 i = (A χ').1 i ∧ (B χ).1 i = (B χ').1 i := by
  induction ω with
  | add _ _ h k =>
    obtain ⟨⟨A, B, e, h⟩, C, D, f, k⟩ := And.intro h k
    exact ⟨A + C, B + D, fun χ => by simp only [mul_add, map_add, e, f, Pi.add_apply]; module, fun _ _ i e => by simp [h _ _ i e, k _ _ i e]⟩
  | tmul x f =>
    obtain ⟨⟨θ, ξ, rfl⟩, a, b, rfl⟩ := And.intro (ComplexifiedQuotient.exists_eq x) (ComplexifiedQuotient.exists_eq f)
    let v (f : S.reals) := var (moderate_reals f.2)
    have e f : S.green (ComplexifiedQuotient.of _ f) = ComplexifiedQuotient.of _ (v f) := (green_of f).trans (cl_eq _)
    refine ⟨fun χ => θ * v (χ * a) - ξ * v (χ * b), fun χ => θ * v (χ * b) + ξ * v (χ * a), fun χ => ?_, fun _ _ i e => by simp [v, var, e]⟩
    simp only [GreenClassMap.eval, greens, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.liftBaseChange_tmul, one_mul, smul_eq_mul, mul_add (ComplexifiedQuotient.of _ χ), mul_smul_comm, map_add, map_smul, mul_parts,
      map_sub, map_mul, ← e]

theorem null_of_cuts {d} (real : d ∈ S.reals) (high : ∀ K : ℕ, ω ∈ S.within {x | 0 < d x.1 x.2 + K * Real.log (S.l x.1 + 2)})
    (low : ∀ K : ℕ → ℕ, Tendsto K atTop atTop → ω ∈ S.within {x | d x.1 x.2 + K (S.l x.1) * Real.log (S.l x.1 + 2) < 1}) : ω ∈ S.greens.null := fun k => by
  let χ (c) (s : Slow S.l c) : S.reals := ⟨_, reals_comp (add_mem real (reals_slow (s.mul (c := fun i => Real.log (S.l i + 2)) ⟨1, fun i => by
    simpa [abs_of_nonneg (Real.log_nonneg (one_le_size _))] using Real.log_le_self (by positivity)⟩))) temperate_step⟩
  obtain ⟨A, B, e, same⟩ := exists_local (k * ω)
  have zero {χ} (h : 1 ⊗ₜ ComplexifiedQuotient.of _ χ * ω ∈ S.greens.null) : S.greens.eval (1 ⊗ₜ ComplexifiedQuotient.of _ χ * (k * ω)) = 0 := by rw [mul_left_comm]; exact h k
  have fixed (K : ℕ) := ComplexifiedQuotient.eq_zero_iff.1 ((e _).symm.trans (zero (high K (χ _ (.const K)) fun _ out => Real.smoothTransition.zero_of_nonpos (not_lt.1 out))))
  have slow {K : ℕ → ℕ} (le : K ≤ id) : Slow S.l fun i => K (S.l i) := Slow.size.of_le fun _ => by simpa using le _
  have moving {K} (le : K ≤ id) (lim : Tendsto K atTop atTop) : A 1 - A (χ _ (slow le)) ∈ S.null ∧ B 1 - B (χ _ (slow le)) ∈ S.null := ComplexifiedQuotient.eq_zero_iff.1 <| by
    have := zero (low K lim (1 - χ _ (slow le)) fun _ out => sub_eq_zero.2 (Real.smoothTransition.one_of_one_le (not_lt.1 out)).symm)
    simp only [map_sub, tmul_sub, sub_mul, e] at this ⊢; linear_combination (norm := module) this
  have main {A : S.reals → S.normed} (same : ∀ χ χ' i, χ.1 i = χ'.1 i → (A χ).1 i = (A χ').1 i) (fixed : ∀ K : ℕ, A (χ _ (.const K)) ∈ S.null)
      (moving : ∀ {K} (le : K ≤ id), Tendsto K atTop atTop → A 1 - A (χ _ (slow le)) ∈ S.null) : A 1 ∈ S.null := fun Δ g pos le => by
    obtain ⟨K, lim, nil⟩ := exists_diagonal (fixed · Δ g pos le)
    refine ((moving (K := K ⊓ id) inf_le_right (tendsto_inf_atTop _ lim tendsto_id) Δ g pos le).add (nil (K ⊓ id) inf_le_left)).congr fun i _ => congrArg _ ?_
    rw [Pi.add_apply, ← same (χ _ (slow (K := K ⊓ id) inf_le_right)) (χ _ (.const _)) i rfl, ← mul_add]; exact congrArg _ (sub_add_cancel ..).symm
  simpa [← Algebra.TensorProduct.one_def] using (e 1).trans (ComplexifiedQuotient.eq_zero_iff.2
    ⟨main (same · · · · |>.1) (fixed · |>.1) (moving · · |>.1), main (same · · · · |>.2) (fixed · |>.2) (moving · · |>.2)⟩)

variable (S) in
def HasLog (f : I → P → ℂ) : Prop := ∃ d ∈ S.reals, ∃ k : ℕ, ∀ j : ℕ, ∀ᶠ x in S.filter, 0 < S.z x.2 →
  ‖f x.1 x.2‖ ≤ (S.l x.1 + 2) ^ k * Real.exp (d x.1 x.2) + 1 / (S.l x.1 + 2) ^ j ∧ Real.exp (d x.1 x.2) ≤ (S.l x.1 + 2) ^ k * ‖f x.1 x.2‖ + 1 / (S.l x.1 + 2) ^ j

theorem isUnit_germ {f} (h : f ∈ S.coords) {k : ℕ} (big : ∀ᶠ x in S.filter ⊓ 𝓟 Ω, 0 < S.z x.2 → 1 ≤ (S.l x.1 + 2) ^ k * ‖f x.1 x.2‖) : ∃ g, S.germ Ω (S.co f * g - 1) = 0 := by
  obtain ⟨φ, t, inv⟩ := exists_inverse
  let c : S.reals := ⟨_, reals_slow ((Slow.const 2).mul ((Slow.power k).pow 2))⟩
  let r : S.reals := (⟨_, h.1⟩ ^ 2 + ⟨_, h.2⟩ ^ 2) * c
  refine ⟨star (S.co f) * ComplexifiedQuotient.of _ (c * ⟨_, reals_comp r.2 t⟩), ?_⟩
  rw [← mul_assoc, co_eq h, ComplexifiedQuotient.mul_star, ← map_mul, ← mul_assoc, ← map_one (ComplexifiedQuotient.of _), ← map_sub, germ_of]
  refine ComplexifiedQuotient.of_eq_zero.2 fun j => big.mono fun x big p => (abs_eq_zero.2 (sub_eq_zero.2 (inv (r.1 x.1 x.2) ?_))).trans_le (by positivity)
  have := one_le_pow₀ (big p) (n := 2)
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply] at this
  dsimp [r, c]; linarith

theorem decides {s : Set S.C} (fin : s.Finite) (h : ∀ x ∈ s, ∃ f ∈ S.coords, S.HasLog f ∧ S.co f = x) : S.greens.Decides s := fun ω all => by
  let Done (Ω) (f : S.C) := S.germ Ω f = 0 ∨ ∃ g, S.germ Ω (f * g - 1) = 0
  suffices ∀ Ω, (∀ Ω' ⊆ Ω, (∀ f ∈ s, Done Ω' f) → ω ∈ S.within Ω') → ω ∈ S.within Ω by
    simpa [← Algebra.TensorProduct.one_def] using this .univ (fun Ω _ done => all (S.stalk Ω) fun f m => (done f m).imp_right fun ⟨g, e⟩ =>
      .of_mul_eq_one (Ideal.Quotient.mk _ g) (Ideal.Quotient.eq.2 e)) 1 (by simp)
  clear all
  induction s, fin using Set.Finite.induction_on with
  | empty => exact fun Ω all => all Ω .rfl nofun
  | insert _ _ ih =>
    obtain ⟨⟨f, co, ⟨d, real, k, near⟩, rfl⟩, others⟩ := Set.forall_mem_insert.1 h
    intro Ω all χ off
    have step {E} (done : ∀ Ω ⊆ E, Done Ω (S.co f)) : 1 ⊗ₜ ComplexifiedQuotient.of _ χ * ω ∈ S.within E := fun ψ out => by
      simpa [← mul_assoc] using ih others (E ∩ Ω) (fun Ω' sub rest => all Ω' (sub.trans Set.inter_subset_right) (Set.forall_mem_insert.2 ⟨done _ (sub.trans Set.inter_subset_left), rest⟩))
        (ψ * χ) fun x m => mul_eq_zero.2 ((not_and_or.1 m).imp (out x) (off x))
    have exp (x : I × P) (K : ℕ) : Real.exp (d x.1 x.2 + K * Real.log (S.l x.1 + 2)) = Real.exp (d x.1 x.2) * (S.l x.1 + 2) ^ K := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]
    refine null_of_cuts real (fun K => step fun Ω sub => .inr (isUnit_germ co (k := K + 1 + k) (eventually_inf_principal.2 ((near (K + 1)).mono fun x near m p => ?_))))
      fun K lim => step fun Ω sub => .inl ?_
    · have := Real.one_le_exp (le_of_lt (sub m))
      grw [exp, (near p).2] at this
      refine le_trans (b := ((S.l x.1 + 2) ^ k * ‖f x.1 x.2‖ + 1 / (S.l x.1 + 2) ^ (K + 1)) * (S.l x.1 + 2) ^ K * (S.l x.1 + 2) - 1) ?_ (le_of_eq (by field_simp; ring))
      grw [← this]; linarith [(S.l x.1).cast_nonneg (α := ℝ)]
    simp only [co_eq co, map_add, map_smul, germ_of, ComplexifiedQuotient.eq_zero_iff]
    refine (parts_tiny co).2 (tiny_of_slow (((Slow.power k).mul (.const (Real.exp 1))).add (.const 1)) fun j => eventually_inf_principal.2 ?_)
    filter_upwards [near j, (lim.comp tendsto_l).eventually_ge_atTop j] with x near (le : j ≤ K _) m p
    have := Real.exp_le_exp.2 (le_of_lt (sub m))
    rw [exp, ← le_div_iff₀ (by positivity)] at this
    grw [(near p).1, this, ← pow_le_pow_right₀ (one_le_size _) le]; exact le_of_eq (by ring)

end Scope
end FormsAsCovers.Summit.Height
