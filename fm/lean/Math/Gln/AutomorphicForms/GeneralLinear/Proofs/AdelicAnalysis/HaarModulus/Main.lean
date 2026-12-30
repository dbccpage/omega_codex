import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.HaarModulus.UnitIdeles
import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicHaarModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem fin_supp (B : AdeleComponentProperties k) (a : (Ad k)ˣ) : {v : Pl k | LocalNormHom₂ v a ≠ 1}.Finite := by
  have h := (B.ae a.val).and (B.ae (a⁻¹).val)
  refine Set.Finite.subset h fun v hv hc => hv ?_
  obtain ⟨h1, h2⟩ := hc
  have h3 : LocalNormHom₂ v a * LocalNormHom₂ v a⁻¹ = 1 := by rw [← map_mul]; simp
  have h1' : LocalNormHom₂ v a ≤ 1 := h1
  have h2' : LocalNormHom₂ v a⁻¹ ≤ 1 := h2
  have p1 : 0 ≤ LocalNormHom₂ v a := norm_nonneg (pv v a.val)
  nlinarith

theorem decomp (hq : ∀ v : Pl k, 2 ≤ q v) (B : AdeleComponentProperties k) (a : (Ad k)ˣ) : ∃ (h : ℕ) (c : kˣ) (u : (Ad k)ˣ), 0 < h ∧ a ^ h = u * io c ∧
    ∀ v, LocalNormHom₂ v u = 1 := by
  obtain ⟨h, h0, H⟩ := gen_norm B
  choose π p1 p2 using H
  have hj : ∀ v : Pl k, ∃ j : ℤ, LocalNormHom₂ v a = q v ^ (-j) := fun v =>
    norm_pow B v _ ((a.isUnit.map (pv v)).ne_zero)
  choose j hj using hj
  set S := (fin_supp B a).toFinset with hS
  refine ⟨h, ∏ v ∈ S, π v ^ j v, a ^ h * (io (∏ v ∈ S, π v ^ j v))⁻¹, h0, by simp, fun w => ?_⟩
  have q0 : q w ≠ 0 := by have := hq w; positivity
  rw [map_mul, map_inv, map_pow, map_prod, map_prod]
  simp only [map_zpow]
  by_cases hw : w ∈ S
  · rw [Finset.prod_eq_single w]
    · have : LocalNormHom₂ w (io (π w)) = q w ^ (-(h : ℤ)) := p1 w
      rw [this, hj w, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm (-(h : ℤ)), neg_mul, mul_neg]
      exact mul_inv_cancel₀ (zpow_ne_zero _ q0)
    · intro v _ hv
      have : LocalNormHom₂ w (io (π v)) = 1 := p2 v w (Ne.symm hv)
      rw [this, _root_.one_zpow]
    · exact fun h' => absurd hw h'
  · have h1 : LocalNormHom₂ w a = 1 := by
      by_contra hc
      exact hw ((fin_supp B a).mem_toFinset.2 hc)
    rw [h1, one_pow, one_mul, inv_eq_one]
    refine Finset.prod_eq_one fun v hv => ?_
    have : LocalNormHom₂ w (io (π v)) = 1 := p2 v w (fun e => hw (e ▸ hv))
    rw [this, _root_.one_zpow]

theorem ideleLogNorm_pow₂ (L : IdeleLogNormProperties k) (a : (Ad k)ˣ) (h : ℕ) : ln (a ^ h) = h * ln a := by
  have l1 : ln (1 : (Ad k)ˣ) = 0 := by
    have := L.mul 1 1
    rw [one_mul] at this; linarith
  induction h with
  | zero => simp [l1]
  | succ n ih => rw [pow_succ, L.mul, ih]; push_cast; ring

theorem main : NumberFieldPlaces.St_q1 → St_bas → St_box → St_sa → St_mu → AllIdeleLogNormProperties → St_scal := by
  intro Q B _ S M L k _ _ _ a
  obtain ⟨hH, hD, c, c0, hμ⟩ := M k
  obtain ⟨s1, s2, -⟩ := S k
  refine red a ?_
  obtain ⟨h, ξ, u, h0, e, hu⟩ := decomp (Q k).1 (B k) a
  have d1 : (dc a) ^ h = dc u * dc (io ξ) := by
    unfold dc; rw [← map_pow, e, map_mul]
  rw [haarModulus_principalIdele hD s2 s1, mul_one] at d1
  have d2 : (dc a : ℝ) ^ h = Real.exp (ln u) := by
    rw [← NNReal.coe_pow, d1, dc_unit_idele (B k).cont.1 c c0 hμ u hu, exp_ln_eq_norm_pinf_of_Nw_eq_one u hu]
  have d3 : (h : ℝ) * ln a = ln u := by
    rw [← ideleLogNorm_pow₂ (L k), e, (L k).mul, (L k).rat, add_zero]
  rw [← d3, mul_comm, Real.exp_mul, Real.rpow_natCast] at d2
  exact (pow_left_inj₀ (NNReal.coe_nonneg _) (Real.exp_pos _).le h0.ne').1 d2

end GeneralLinearForms.Proofs₂.AdelicHaarModulus
