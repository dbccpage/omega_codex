import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseNiceness.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Complex
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.ConverseEulerProductBounds

theorem one_add_mul_pow_le_one_add_mul_pow_sub_one {K t : ℝ} (hK : 0 ≤ K) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∀ n : ℕ, (1 + K * t) ^ n ≤ 1 + t * ((1 + K) ^ n - 1)
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_mul_pow_le_one_add_mul_pow_sub_one hK t0 t1 n
    have A0 : 0 ≤ (1 + K) ^ n - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    rw [pow_succ, pow_succ]
    calc (1 + K * t) ^ n * (1 + K * t) ≤ (1 + t * ((1 + K) ^ n - 1)) * (1 + K * t) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ 1 + t * ((1 + K) ^ n * (1 + K) - 1) := by
          have : K * t * t * ((1 + K) ^ n - 1) ≤ K * t * ((1 + K) ^ n - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ A0
            exact mul_le_of_le_one_right (mul_nonneg hK t0) t1
          nlinarith [this]

theorem norm_inv_prod_one_sub_sub_one_le₂ {t r : ℝ} (hr : r < 1) (t0 : 0 ≤ t) (tr : t ≤ r) :
    ∀ α : Multiset ℂ, (∀ x ∈ α, ‖x‖ ≤ t) →
      ‖((α.map fun x => 1 - x).prod)⁻¹ - 1‖ ≤ (1 + (1 - r)⁻¹ * t) ^ α.card - 1 := by
  intro α
  induction α using Multiset.induction with
  | empty => simp
  | cons x α ih =>
    intro h
    have hx : ‖x‖ ≤ t := h x (Multiset.mem_cons_self _ _)
    have hih := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    set b := ((α.map fun x => 1 - x).prod)⁻¹
    set p := (1 + (1 - r)⁻¹ * t) ^ α.card
    have hd : 1 - r ≤ ‖1 - x‖ := by
      have := norm_sub_norm_le (1 : ℂ) x
      simp only [norm_one] at this
      linarith
    have r0 : 0 < 1 - r := by linarith
    have ne : (1 : ℂ) - x ≠ 0 := norm_pos_iff.1 (r0.trans_le hd)
    have ha : ‖(1 - x)⁻¹ - 1‖ ≤ (1 - r)⁻¹ * t := by
      have e : (1 - x)⁻¹ - 1 = (1 - x)⁻¹ * x := by field_simp; ring
      rw [e, norm_mul, norm_inv]
      exact mul_le_mul (inv_anti₀ r0 hd) hx (norm_nonneg _) (inv_nonneg.2 r0.le)
    have hb : ‖b‖ ≤ p := by
      have := norm_le_norm_sub_add b 1
      simp only [norm_one] at this
      linarith
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_inv, pow_succ]
    calc ‖(1 - x)⁻¹ * b - 1‖ = ‖((1 - x)⁻¹ - 1) * b + (b - 1)‖ := by ring_nf
      _ ≤ ‖((1 - x)⁻¹ - 1) * b‖ + ‖b - 1‖ := norm_add_le _ _
      _ ≤ (1 - r)⁻¹ * t * p + (p - 1) := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (inv_nonneg.2 r0.le) t0)) hih
      _ = _ := by ring

theorem ext_core {ι : Type} (q : ι → ℝ) (hq : ∀ u, 2 ≤ q u)
    (hs : ∀ σ : ℝ, 1 < σ → Summable fun u => q u ^ (-σ)) (L : ι → ℂ → ℂ) (d : ℕ) (c : ℝ) (hc : c < 2)
    (hL : ∀ u, ∃ α : Multiset ℂ, α.card ≤ d ∧ (∀ a ∈ α, ‖a‖ ≤ q u ^ c) ∧
      ∀ s, L u s = (α.map fun a => 1 - a * (q u : ℂ) ^ (-s)).prod)
    (E : ℂ → ℂ) (x₀ : ℝ) (hE : Differentiable ℂ E)
    (hP : ∀ s : ℂ, x₀ < s.re → HasProd (fun u => (L u s)⁻¹) (E s)) :
    (∀ s : ℂ, 3 ≤ s.re → HasProd (fun u => (L u s)⁻¹) (E s)) ∧ ∃ C : ℝ, ∀ s : ℂ, 3 ≤ s.re → ‖E s‖ ≤ C := by
  choose α hcard hnorm heq using hL
  set σ₀ : ℝ := (c + 4) / 2 with hσ
  set r : ℝ := (2 : ℝ) ^ (c - σ₀)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have r0 : 0 ≤ r := (Real.rpow_pos_of_pos two_pos _).le
  set K : ℝ := (1 - r)⁻¹
  have K0 : 0 ≤ K := inv_nonneg.2 (by linarith)
  set D : ℝ := (1 + K) ^ d - 1
  let b : ι → ℝ := fun u => D * q u ^ (-(σ₀ - c))
  have hb : Summable b := (hs _ (by linarith)).mul_left D
  let U : Set ℂ := {s | σ₀ < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have key : ∀ u, ∀ s ∈ U, (∀ a ∈ α u, 1 - a * (q u : ℂ) ^ (-s) ≠ 0) ∧ ‖(L u s)⁻¹ - 1‖ ≤ b u := by
    intro u s h
    have q0 : 0 < q u := by linarith [hq u]
    set t : ℝ := q u ^ (-(σ₀ - c))
    have t0 : 0 ≤ t := Real.rpow_nonneg q0.le _
    have tr : t ≤ r := by
      rw [show t = q u ^ (c - σ₀) from by simp only [t, neg_sub]]
      exact Real.rpow_le_rpow_of_nonpos two_pos (hq u) (by linarith)
    have hx : ∀ a ∈ α u, ‖a * (q u : ℂ) ^ (-s)‖ ≤ t := fun a ha => by
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos q0]
      refine (mul_le_mul_of_nonneg_right (hnorm u a ha) (Real.rpow_nonneg q0.le _)).trans ?_
      rw [← Real.rpow_add q0]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [hq u]) ?_
      simp only [neg_re]
      linarith [show σ₀ < s.re from h]
    refine ⟨fun a ha e => ?_, ?_⟩
    · have := hx a ha
      rw [← sub_eq_zero.1 e, norm_one] at this
      linarith
    · rw [heq]
      have h1 := norm_inv_prod_one_sub_sub_one_le₂ hr t0 tr ((α u).map fun a => a * (q u : ℂ) ^ (-s))
        (by simpa using hx)
      rw [Multiset.map_map, Multiset.card_map] at h1
      refine h1.trans ?_
      have h2 : (1 + K * t) ^ (α u).card ≤ (1 + K * t) ^ d :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg K0 t0)) (hcard u)
      have h3 := one_add_mul_pow_le_one_add_mul_pow_sub_one K0 t0 (by linarith) d
      show _ ≤ D * t
      change (1 + K * t) ^ (α u).card - 1 ≤ D * t
      rw [mul_comm D]
      simp only [D] at *
      linarith
  have hdf : ∀ u, DifferentiableOn ℂ (fun s => (L u s)⁻¹ - 1) U := by
    intro u s h
    have q0 : (q u : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [hq u])
    have hne : L u s ≠ 0 := by
      rw [heq]
      refine Multiset.prod_ne_zero ?_
      simp only [Multiset.mem_map]
      rintro ⟨a, ha, e⟩
      exact (key u s h).1 a ha e
    refine ((DifferentiableAt.inv ?_ hne).sub_const 1).differentiableWithinAt
    rw [show L u = fun s => ((α u).map fun a => 1 - a * (q u : ℂ) ^ (-s)).prod from funext (heq u)]
    induction α u using Multiset.induction with
    | empty => simp
    | cons x α ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
        (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl q0)))).mul ih
  let P : ℂ → ℂ := fun s => ∏' u, (1 + ((L u s)⁻¹ - 1))
  have hlu : HasProdLocallyUniformlyOn (fun u s => 1 + ((L u s)⁻¹ - 1)) P U :=
    hb.hasProdLocallyUniformlyOn_one_add hU (Eventually.of_forall fun u s h => (key u s h).2)
      fun u => (hdf u).continuousOn
  have hPd : DifferentiableOn ℂ P U := by
    refine (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 hlu).differentiableOn
      (Eventually.of_forall fun I => ?_) hU
    exact DifferentiableOn.fun_finsetProd fun u _ => (hdf u).const_add 1
  have hprod : ∀ s ∈ U, HasProd (fun u => (L u s)⁻¹) (P s) := fun s h => by
    simpa using hlu.hasProd h
  have eqU : Set.EqOn E P U := by
    set s₁ : ℂ := ((max x₀ σ₀ + 1 : ℝ) : ℂ)
    have h₁ : s₁ ∈ U := by
      show σ₀ < s₁.re
      simp only [s₁, ofReal_re]
      linarith [le_max_right x₀ σ₀]
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hE.differentiableOn.analyticOnNhd hU)
      (hPd.analyticOnNhd hU) (convex_halfSpace_re_gt σ₀).isPreconnected h₁ ?_
    have ho : IsOpen {s : ℂ | max x₀ σ₀ < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show max x₀ σ₀ < s₁.re by simp [s₁])] with s h
    exact (hP s ((le_max_left _ _).trans_lt h)).unique (hprod s ((le_max_right x₀ σ₀).trans_lt h))
  have h3 : ∀ s : ℂ, 3 ≤ s.re → s ∈ U := fun s h => show σ₀ < s.re by linarith
  refine ⟨fun s h => eqU (h3 s h) ▸ hprod s (h3 s h), Real.exp (∑' u, b u), fun s h => ?_⟩
  rw [eqU (h3 s h)]
  refine le_of_tendsto' ((hprod s (h3 s h)).norm) fun I => ?_
  have bn : ∀ u, 0 ≤ b u := fun u => (norm_nonneg _).trans (key u s (h3 s h)).2
  calc ∏ u ∈ I, ‖(L u s)⁻¹‖ ≤ ∏ u ∈ I, Real.exp (b u) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u _ => ?_
        refine le_trans ?_ (Real.add_one_le_exp _)
        have := norm_le_norm_sub_add (L u s)⁻¹ 1
        simp only [norm_one] at this
        linarith [(key u s (h3 s h)).2]
    _ = Real.exp (∑ u ∈ I, b u) := (Real.exp_sum I b).symm
    _ ≤ _ := Real.exp_le_exp.2 (hb.sum_le_tsum I fun u _ => bn u)

end ArtinGaloisProofs.ConverseEulerProductBounds

theorem ArtinGaloisProofs.ConverseTheoremNiceness.eulerProductExtension_holds : ArtinGaloisProofs.ConverseTheoremNiceness.EulerProductExtension := by
  unfold ArtinGaloisProofs.ConverseTheoremNiceness.EulerProductExtension ArtinGaloisProofs.ConverseTheoremNiceness.EulerFactorsBounded
  rintro k _ η₀ E x₀ ⟨d, c, hc, hL⟩ hE hP
  exact ArtinGaloisProofs.ConverseEulerProductBounds.ext_core (fun u : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv u : ℝ)) (fun u => SymplecticTransfer.two_le_residueCard₃ u)
    (fun σ hσ => SymplecticTransfer.summable_residueCard_rpow_neg₂ hσ) (fun u s => CompletedLFunctionTheory.LF η₀ u s) d c hc hL E x₀ hE hP
