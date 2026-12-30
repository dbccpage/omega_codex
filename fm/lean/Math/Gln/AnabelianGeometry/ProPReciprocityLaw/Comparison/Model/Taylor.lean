import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Inverse
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Topology Model

variable {σ τ J : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

structure HasTaylor (f : (σ → ℂ) → ℂ) (P : MvPowerSeries σ ℂ) : Prop where
  analyticAt : AnalyticAt ℂ f 0
  tc_eq : MumfordTateTateForms.tc f = P

variable {f f' : (σ → ℂ) → ℂ} {P P' : MvPowerSeries σ ℂ}

theorem hasTaylor (h : AnalyticAt ℂ f 0) : HasTaylor f (MumfordTateTateForms.tc f) := ⟨h, rfl⟩

theorem Model.hasTaylor_of_partialDeriv (h : AnalyticAt ℂ f 0) (h0 : f 0 = constantCoeff P)
    (hd : ∀ k, MumfordTateTateForms.tc (MumfordTateTateForms.partialDerivAt k f) = pderiv k P) : HasTaylor f P :=
  ⟨h, pderiv.ext (fun k => by rw [← MumfordTateTateForms.taylorSeries_partialDeriv_eq_pderiv h, hd]) ((MumfordTateTateForms.taylorCoeff_zero₄ f).trans h0)⟩

theorem Model.fderiv_eq_sum_partialDeriv_mul (f : (σ → ℂ) → ℂ) (z v : σ → ℂ) :
    fderiv ℂ f z v = ∑ k, MumfordTateTateForms.partialDerivAt k f z * v k := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, smul_eq_mul, MumfordTateTateForms.partialDerivAt, mul_comm]

theorem hasTaylor_const (c : ℂ) : HasTaylor (fun _ : σ → ℂ => c) (C c) :=
  hasTaylor_of_partialDeriv analyticAt_const (by simp) fun k => ext fun d => by
    rw [show MumfordTateTateForms.partialDerivAt k (fun _ => c) = fun _ => 0 * c from funext fun z => by simp [MumfordTateTateForms.partialDerivAt],
      MumfordTateTateForms.coeff_taylorSeries_const_mul]
    simp

theorem hasTaylor_apply (i : σ) : HasTaylor (fun z : σ → ℂ => z i) (X i) :=
  hasTaylor_of_partialDeriv (analyticAt_pi_iff.1 analyticAt_id i) (by simp) fun k => by
    rw [show MumfordTateTateForms.partialDerivAt k (fun z => z i) = fun _ => if i = k then 1 else 0 from funext fun z => by
      simp [MumfordTateTateForms.partialDerivAt, (hasFDerivAt_apply i z).fderiv, Pi.single_apply], (hasTaylor_const _).tc_eq]
    simp [pderiv_X, Pi.single_apply]

namespace HasTaylor

theorem constantCoeff_eq (h : HasTaylor f P) : constantCoeff P = f 0 := h.tc_eq ▸ MumfordTateTateForms.taylorCoeff_zero₄ f

theorem congr (h : HasTaylor f P) (e : ∀ᶠ z in 𝓝 0, f z = f' z) : HasTaylor f' P :=
  ⟨h.analyticAt.congr e, (MumfordTateTateForms.taylorSeries_congr₂ e).symm.trans h.tc_eq⟩

theorem unique (h : HasTaylor f P) (h' : HasTaylor f' P') (e : ∀ᶠ z in 𝓝 0, f z = f' z) : P = P' :=
  (h.congr e).tc_eq.symm.trans h'.tc_eq

theorem hasTaylor_pderiv (h : HasTaylor f P) (k : σ) : HasTaylor (MumfordTateTateForms.partialDerivAt k f) (pderiv k P) :=
  ⟨MumfordTateTateForms.analyticAt_partialDeriv₂ h.1 k, by rw [MumfordTateTateForms.taylorSeries_partialDeriv_eq_pderiv h.1, h.2]⟩

theorem pd {g : ℕ} {f : (Fin g → ℂ) → ℂ} {P : MvPowerSeries (Fin g) ℂ} (h : HasTaylor f P)
    (k : Fin g) : HasTaylor (MumfordTateTateForms.pd k f) (pderiv k P) := h.hasTaylor_pderiv k

theorem add (h : HasTaylor f P) (h' : HasTaylor f' P') : HasTaylor (fun z => f z + f' z) (P + P') :=
  ⟨h.1.add h'.1, ext fun d => by rw [MumfordTateTateForms.coeff_taylorSeries_add h.1 h'.1, h.2, h'.2, map_add]⟩

theorem sub (h : HasTaylor f P) (h' : HasTaylor f' P') : HasTaylor (fun z => f z - f' z) (P - P') :=
  ⟨h.1.sub h'.1, by rw [MumfordTateTateForms.taylorSeries_sub h.1 h'.1, h.2, h'.2]⟩

theorem mul (h : HasTaylor f P) (h' : HasTaylor f' P') : HasTaylor (fun z => f z * f' z) (P * P') :=
  ⟨h.1.mul h'.1, by rw [MumfordTateTateForms.taylorSeries_mul₄ h.1 h'.1, h.2, h'.2]⟩

theorem neg (h : HasTaylor f P) : HasTaylor (fun z => -f z) (-P) := by
  simpa using (hasTaylor_const 0).sub h

theorem const_mul (h : HasTaylor f P) (c : ℂ) : HasTaylor (fun z => c * f z) (C c * P) :=
  (hasTaylor_const c).mul h

theorem inv (h : HasTaylor f P) (h0 : f 0 ≠ 0) : HasTaylor (fun z => (f z)⁻¹) P⁻¹ := by
  have a : AnalyticAt ℂ (fun z => (f z)⁻¹) 0 := h.1.inv h0
  refine ⟨a, (MvPowerSeries.eq_inv_iff_mul_eq_one (h.constantCoeff_eq ▸ h0)).2 ?_⟩
  exact ((hasTaylor a).mul h).unique (hasTaylor_const 1)
    ((h.1.continuousAt.eventually_ne h0).mono fun _ => inv_mul_cancel₀)

theorem div (h : HasTaylor f P) (h' : HasTaylor f' P') (h0 : f' 0 ≠ 0) :
    HasTaylor (fun z => f z / f' z) (P * P'⁻¹) := h.mul (h'.inv h0)

theorem sum (s : Finset J) {f : J → (σ → ℂ) → ℂ} {P : J → MvPowerSeries σ ℂ}
    (h : ∀ j, HasTaylor (f j) (P j)) : HasTaylor (fun z => ∑ j ∈ s, f j z) (∑ j ∈ s, P j) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasTaylor_const (σ := σ) 0
  | cons j s _ ih => simpa only [Finset.sum_cons] using (h j).add ih

theorem prod (s : Finset J) {f : J → (σ → ℂ) → ℂ} {P : J → MvPowerSeries σ ℂ}
    (h : ∀ j, HasTaylor (f j) (P j)) : HasTaylor (fun z => ∏ j ∈ s, f j z) (∏ j ∈ s, P j) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasTaylor_const (σ := σ) 1
  | cons j s _ ih => simpa only [Finset.prod_cons] using (h j).mul ih

theorem pow (h : HasTaylor f P) (n : ℕ) : HasTaylor (fun z => f z ^ n) (P ^ n) := by
  simpa using prod (Finset.range n) fun _ => h

theorem eval {f : J → (σ → ℂ) → ℂ} {P : J → MvPowerSeries σ ℂ} (h : ∀ j, HasTaylor (f j) (P j))
    (q : MvPolynomial J ℂ) :
    HasTaylor (fun z => MvPolynomial.eval (fun j => f j z) q) (MvPolynomial.aeval P q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa [c_eq_algebraMap] using hasTaylor_const (σ := σ) c
  | add _ _ a b => simpa using a.add b
  | mul_X _ j a => simpa using a.mul (h j)

theorem comp (h : HasTaylor f P) {φ : (τ → ℂ) → σ → ℂ} {Ψ : σ → MvPowerSeries τ ℂ}
    (hφ : ∀ i, HasTaylor (fun z => φ z i) (Ψ i)) (h0 : φ 0 = 0) :
    HasTaylor (fun z => f (φ z)) (subst Ψ P) := by
  have aφ : AnalyticAt ℂ φ 0 := .pi fun i => (hφ i).1
  have hΨ (i) : constantCoeff (Ψ i) = 0 := by simp [(hφ i).constantCoeff_eq, h0]
  have t {f P} (h : HasTaylor f P) := hasTaylor (f := fun z => f (φ z)) (h.1.comp_of_eq aφ h0)
  refine ⟨(t h).1, eq_of_sub_mem_vanishing fun n => ?_⟩
  induction n generalizing f P with
  | zero => exact mem_vanishing_zero
  | succ n ih =>
    refine mem_vanishing.2 fun d hd => ?_
    obtain rfl | hne := eq_or_ne d 0
    · simp [(t h).constantCoeff_eq, constantCoeff_subst_of_zero hΨ, h.constantCoeff_eq, h0]
    obtain ⟨e, k, rfl⟩ := exists_eq_add_single hne
    have chain := ((t h).hasTaylor_pderiv k).unique (sum .univ fun i => (t (h.hasTaylor_pderiv i)).mul ((hφ i).hasTaylor_pderiv k)) (by
      filter_upwards [aφ.eventually_analyticAt,
        aφ.continuousAt.eventually (h0.symm ▸ h.1.eventually_analyticAt)] with z a b
      rw [MumfordTateTateForms.partialDerivAt, fderiv_fun_comp z b.differentiableAt a.differentiableAt,
        ContinuousLinearMap.comp_apply, fderiv_eq_sum_partialDeriv_mul]
      simp [MumfordTateTateForms.partialDerivAt, fderiv_apply a.differentiableAt])
    have : pderiv k (MumfordTateTateForms.tc (fun z => f (φ z)) - subst Ψ P) ∈ vanishing τ ℂ n := by
      rw [map_sub, chain, pderiv_subst hΨ, ← Finset.sum_sub_distrib]
      exact sum_mem fun i _ => by rw [← sub_mul]; exact Ideal.mul_mem_right _ _ (ih (h.hasTaylor_pderiv i))
    have := mem_vanishing.1 this e (by simpa using hd)
    rw [coeff_pderiv] at this
    exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)

theorem iteratedFDeriv_eq_zero (h : HasTaylor f 0) (n : ℕ) (v : Fin n → σ → ℂ) :
    iteratedFDeriv ℂ n f 0 v = 0 := by
  induction n generalizing f with
  | zero => simp [← h.constantCoeff_eq]
  | succ n ih =>
    let L := ContinuousLinearMap.apply ℂ ℂ (v (Fin.last n))
    have : HasTaylor (L ∘ fderiv ℂ f) 0 := by
      simpa [L, Function.comp_def, fderiv_eq_sum_partialDeriv_mul] using
        sum .univ fun k => (h.hasTaylor_pderiv k).mul (hasTaylor_const (v (Fin.last n) k))
    rw [iteratedFDeriv_succ_apply_right, ← ih this (Fin.init v),
      L.iteratedFDeriv_comp_left (n := n) h.1.fderiv.contDiffAt le_rfl]
    rfl

theorem eventuallyEq (h : HasTaylor f P) (h' : HasTaylor f' P) : f =ᶠ[𝓝 0] f' := by
  have e := sub_self P ▸ h.sub h'
  obtain ⟨q, r, hr⟩ := e.1
  filter_upwards [Metric.eball_mem_nhds 0 hr.r_pos] with z hz
  have := hr.hasSum_iteratedFDeriv hz
  simp only [e.iteratedFDeriv_eq_zero, smul_zero, zero_add] at this
  exact sub_eq_zero.1 (this.unique hasSum_zero)

end HasTaylor

end MainClauses.AnabelianReciprocity.ProP.Comparison
