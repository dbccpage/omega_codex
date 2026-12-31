import Gln.GaussianModel.Corollaries.FunctionalEquation.AnalyticContinuation
import Gln.GaussianModel.Foundations.Theta.Rational

noncomputable section

namespace ModelCorollaries.Statement.Equation

open Filter Topology Complex ComplexConjugate
open GaussianFoundations.Ideles (Place pnorm)
open AutomorphicGLn.Statement (ResidueFieldSize Forms RationalCuspForms IsImaginaryQuadratic powerSums size)
open AutomorphicGLn.Converse.Automorphy (recip eventually_codiscrete)

variable {E : Type} [Field E] [NumberField E] {α α' β : Place E → Multiset ℂ} {s : ℂ}

open Rat.HeightOneSpectrum in
theorem rational {Q : RationalCuspForms} (P : Q.RationalCuspFormHypotheses) (l : Multiset Q.Form) : ∃ N μ q ξ, IsCompleted N (fun p : Place ℚ => Q.params l (pnorm p)) μ q ξ := by
  have h := AutomorphicGLn.Converse.Automorphy.isStandard P l
  refine ⟨_, _, _, _, fun p => h.card_α _ (GaussianFoundations.Theta.pnorm_rat p ▸ (primesEquiv p).2), h.card_μ.trans (by simp), h.pos, fun s l => ?_, h.meromorphic, h.equation⟩
  have k := (primesEquiv (R := NumberField.RingOfIntegers ℚ)).hasProd_iff.2 (h.hasProd s l)
  simp only [Function.comp_def, ← GaussianFoundations.Theta.pnorm_rat] at k
  exact (mul_inv_cancel_left₀ (mt inv_eq_zero.2 (AutomorphicGLn.Converse.Automorphy.recip_ne_zero h.pos h.bound_μ (by linarith))) _).symm.trans (congrArg _ k.tprod_eq.symm)

def Completes (α : Place E → Multiset ℂ) : Prop := ∃ N β μ q ξ, (∀ᶠ v in cofinite, β v = α v) ∧ IsCompleted N β μ q ξ ∧
  ∀ s : ℂ, 2 < s.re → Multipliable fun v => factor v (β v) s

theorem Completes.congr (e : ∀ᶠ v in cofinite, α v = α' v) : Completes α → Completes α' :=
  fun ⟨_, _, _, _, _, k, c⟩ => ⟨_, _, _, _, _, EventuallyEq.trans k e, c⟩

theorem completes_zero : Completes fun _ : Place E => 0 :=
  ⟨0, 0, 0, 1, 1, by simp, ⟨by simp, by simp, one_pos, by simp [factor], fun s => .const 1 s, 1, .of_forall (by simp)⟩, by simp [factor]⟩

theorem factor_add (v : Place E) (a b s) : factor v (a + b) s = factor v a s * factor v b s := by simp only [factor, Multiset.map_add, Multiset.prod_add]

theorem Completes.add : Completes α → Completes α' → Completes fun v => α v + α' v := by
  rintro ⟨N, β, μ, q, ξ, e, c, m⟩ ⟨N', β', μ', q', ξ', e', c', m'⟩
  obtain ⟨ε, k⟩ := c.equation
  obtain ⟨ε', k'⟩ := c'.equation
  refine ⟨N + N', β + β', μ + μ', q * q', ξ * ξ', EventuallyEq.add e e', ⟨by simp [c.card_β, c'.card_β], by simp [c.card_μ, c'.card_μ, mul_add],
    mul_pos c.pos c'.pos, fun s l => ?_, c.meromorphic.mul c'.meromorphic, ε * ε', (k.fun_mul k').mono fun s e => e.trans (by simp only [Pi.mul_apply, map_mul]; ring)⟩,
    fun s l => ((m s l).mul (m' s l)).congr fun v => (factor_add ..).symm⟩
  simp only [Pi.mul_apply, Pi.add_apply, c.eq s l, c'.eq s l, factor_add, (m s l).tprod_mul (m' s l), Multiset.map_add, Multiset.prod_add, Nat.cast_mul,
    natCast_mul_natCast_cpow]
  ring

theorem Completes.twist (t : ℝ) : Completes α → Completes fun v => (α v).map (· * (pnorm v : ℂ) ^ (-(t * I))) := by
  rintro ⟨N, β, μ, q, ξ, e, c, m⟩
  obtain ⟨ε, k⟩ := c.equation
  have shift (v : Place E) s : factor v ((β v).map (· * (pnorm v : ℂ) ^ (-(t * I)))) s = factor v (β v) (s + t * I) := by
    simp only [factor, Multiset.map_map, Function.comp_def, neg_add_rev, cpow_add _ _ (pnorm_ne v), mul_assoc]
  have pos : (q : ℂ) ≠ 0 := mod_cast c.pos.ne'
  obtain ⟨a, ne, move⟩ : ∃ a ≠ 0, ∀ s : ℂ, (q : ℂ) ^ ((s + t * I) / 2) = a * q ^ (s / 2) :=
    ⟨q ^ (t * I / 2), by simp [c.pos.ne'], fun s => by rw [add_comm, add_div, cpow_add _ _ pos]⟩
  refine ⟨N, fun v => (β v).map (· * (pnorm v : ℂ) ^ (-(t * I))), μ.map (t * I + ·), q, fun s => a⁻¹ * ξ (s + t * I), e.mono fun v => congrArg _,
    ⟨by simp [c.card_β], by simp [c.card_μ], c.pos, fun s l => ?_,
      fun s => (MeromorphicAt.const _ s).mul (AutomorphicGLn.Converse.Automorphy.meromorphic_comp c.meromorphic (g := (· + t * I)) (by fun_prop) s),
      ε * conj a / a, eventually_codiscrete.2 fun s => ?_⟩, fun s l => by simpa only [shift] using m _ (by simpa)⟩
  · simp only [c.eq (s + t * I) (by simpa), shift, move, Multiset.map_map, Function.comp_def, add_assoc, mul_assoc, inv_mul_cancel_left₀ ne]
  filter_upwards [(AutomorphicGLn.Converse.Automorphy.tendsto_punctured (g := (· + t * I)) (by fun_prop) (add_left_injective _) s).eventually
    (eventually_codiscrete.1 k _)] with z e
  have : conj a ≠ 0 := by simpa
  rw [e, show 1 - conj (z + t * I) = 1 - conj z + t * I by simp; ring, map_mul, map_inv₀]
  field_simp

theorem hasProd_euler (b : ∀ v, ∀ z ∈ β v, ‖z‖ < (pnorm v : ℝ) ^ s.re) (h : Summable fun n => powerSums β n / ((n.2 : ℕ) * (size n : ℂ) ^ s)) :
    HasProd (fun v => factor v (β v) s) (AutomorphicGLn.Statement.euler (powerSums β) s) := by
  have one v : ∃ x, HasSum (fun j : ℕ+ => powerSums β (v, j) / ((j : ℕ) * (size (v, j) : ℂ) ^ s)) x ∧ factor v (β v) s = exp x := by
    replace b := b v
    simp only [powerSums]
    generalize β v = l at b
    induction l using Multiset.induction with
    | empty => exact ⟨0, by simp [factor]⟩
    | cons z l ih =>
      rw [Multiset.forall_mem_cons] at b
      obtain ⟨x, sum, e⟩ := ih b.2
      have k := (hasSum_pnat_iff (f := fun j : ℕ => (z * pnorm v ^ (-s)) ^ j / j) (a := -log (1 - z * pnorm v ^ (-s)))).2
        (by simpa using hasSum_taylorSeries_neg_log (norm_term b.1))
      refine ⟨_, (k.add sum).congr_fun fun j => ?_, ?_⟩
      · rw [show (size (v, j) : ℂ) ^ s = ((pnorm v : ℂ) ^ s) ^ (j : ℕ) by rw [size, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]; rfl,
          Multiset.map_cons, Multiset.sum_cons, cpow_neg]
        ring
      · rw [exp_add, ← e, exp_neg, exp_log (isUnit_one_sub_of_norm_lt_one (norm_term b.1)).ne_zero, factor, Multiset.map_cons, Multiset.prod_cons]; rfl
  choose x sum e using one
  exact (h.hasSum.prod_fiberwise sum).cexp.congr_fun e

variable {F : Forms E} (P : F.ImaginaryQuadraticCuspFormHypotheses)
include P

theorem exists_normalised (σ : F.Form) : ∃ (σ' : F.Form) (t : ℝ), F.IsNormalised σ' ∧ ∀ v, F.α σ' v = (F.α σ v).map (· * (pnorm v : ℂ) ^ (-(t * I))) := by
  obtain ⟨t, k⟩ : ∃ t : ℝ, ((F.arch σ).map Prod.snd).sum.im + F.rank σ * (2 * t) = 0 :=
    ⟨-((F.arch σ).map Prod.snd).sum.im / F.rank σ / 2, by have := P.rank_pos σ; field_simp; ring⟩
  obtain ⟨σ', -, e, arch⟩ := P.twist σ t
  exact ⟨σ', t, by simp [Forms.IsNormalised, arch, Multiset.sum_map_add, Complex.ext_iff, P.unitary, P.card_arch, k], e⟩

theorem quadratic [quadratic : IsImaginaryQuadratic E] {τ : F.Form} (one : ∀ᶠ v in cofinite, F.α τ v = {1}) (σ : F.Form) : Completes (F.α σ) := by
  obtain ⟨σ', t, m, a⟩ := exists_normalised P σ
  obtain ⟨τ', u, n, b⟩ := exists_normalised P τ
  obtain ⟨β, h⟩ := P.rankinSelberg σ' τ' m n
  obtain ⟨μ, q, ξ, c, card, -⟩ := h.equation
  have half (σ) : P.θ σ ≤ 1 / 2 := (P.θ_le σ).trans (sub_le_self _ (by positivity))
  have prod {s : ℂ} (l : 2 < s.re) := hasProd_euler (fun v z m => (h.bound v z m).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt (GaussianFoundations.Ideles.one_lt_pnorm' v) (by linarith [half σ', half τ']))) (h.summable s (by linarith))
  have : Completes β := ⟨_, β, μ, q, ξ, by simp, ⟨h.card, quadratic.degree ▸ card, c.pos, fun s l => (prod l).tprod_eq ▸ c.eq s l, c.meromorphic, c.symm⟩,
    fun s l => (prod l).multipliable⟩
  refine (this.twist (u - t)).congr (one.mono fun v e => ?_)
  have bar : conj ((pnorm v : ℂ) ^ (-(u * I))) = pnorm v ^ (u * I) := by
    rw [← inv_eq_conj (by simp [norm_cpow]), cpow_neg, inv_inv]
  have single l z : AutomorphicGLn.Statement.tensor l {z} = l.map (· * z) := by
    induction l using Multiset.induction with
    | empty => rfl
    | cons x l ih => simpa [AutomorphicGLn.Statement.tensor] using ih
  replace b : F.α τ' v = {(pnorm v : ℂ) ^ (-(u * I))} := by simp [b, e]
  rw [h.unramified v (mt (P.ramified τ' v).2 fun m => pnorm_ne v ((cpow_eq_zero_iff ..).1 (Multiset.mem_singleton.1 (b ▸ m)).symm).1), a, b]
  simp [single, bar, mul_assoc, ← cpow_add _ _ (pnorm_ne v), sub_mul]

end ModelCorollaries.Statement.Equation
