import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.PairGroupings.NormPowerHolomorphy
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.AdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.AdaptedModulusLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HeckeCharacter.PlaceExistence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FunctionalEquationLevel GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k]

theorem differentiable_prod_eval_cpow (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (P : Pl k → ℂ[X]) : Differentiable ℂ (pe S P) := by
  unfold pe
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    simp only [Finset.prod_insert hu]
    exact ((P u).differentiable.comp (NormPowerHolomorphy.differentiable_normPower_of_pos u (by linarith [hq u]))).mul ih

theorem injective_residueCard_cpow_neg_ofReal (hq : ∀ v : Pl k, 2 ≤ q v) (u : Pl k) : Function.Injective fun x : ℝ => qs u x := by
  intro x y h
  have hq0 : 0 < q u := by linarith [hq u]
  have h1 := congrArg norm h
  simp only [qs] at h1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.norm_cpow_eq_rpow_re_of_pos hq0] at h1
  have h2 := congrArg Real.log h1
  rw [Real.log_rpow hq0, Real.log_rpow hq0] at h2
  have hl : 0 < Real.log (q u) := Real.log_pos (by linarith [hq u])
  have := mul_right_cancel₀ hl.ne' h2
  simpa using this

theorem prod_eval_cpow_ne_zero (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (P : Pl k → ℂ[X]) (hP : ∀ u ∈ S, P u ≠ 0) : pe S P ≠ 0 := by
  have hfin : ∀ u ∈ S, {x : ℝ | (P u).eval (qs u x) = 0}.Finite := by
    intro u hu
    refine ((P u).roots.toFinset.finite_toSet.preimage ((injective_residueCard_cpow_neg_ofReal hq u).injOn)).subset fun x hx => ?_
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots (hP u hu)).2 hx
  obtain ⟨x, hx⟩ := (Set.Finite.biUnion S.finite_toSet hfin).infinite_compl.nonempty
  intro h
  have h1 := congrFun h (x : ℂ)
  simp only [pe, Pi.zero_apply, Finset.prod_eq_zero_iff] at h1
  obtain ⟨u, hu, h2⟩ := h1
  exact hx (Set.mem_biUnion (Finset.mem_coe.2 hu) h2)

theorem chrD (B : AdeleComponentProperties k) (hpsi : ∀ x y : Ad k, psi (x + y) = psi x * psi y) (D : (Ad k)ˣ) (hDD : IsDif D) (v : Pl k) :
    Chr (fun x : v.adicCompletion k => psi (ev v x)) ‖pv v D.val‖ ∧ 1 ≤ ‖pv v D.val‖ := by
  obtain ⟨-, hI, hD⟩ := hDD
  have hm : pv v D.val * pv v D⁻¹.val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have hD0 : pv v D.val ≠ 0 := fun h => by
    rw [h, zero_mul] at hm; exact zero_ne_one hm
  have hn : 0 < ‖pv v D.val‖ := norm_pos_iff.2 hD0
  have key : ∀ y : v.adicCompletion k, (∀ x, ‖x‖ ≤ 1 → psi (ev v (pv v D.val * (y * x))) = 1) ↔ ‖y‖ ≤ 1 := fun y => by
    rw [← hD v y]; simp only [LocalAdditiveCharacter₃.mul_ev B]
  refine ⟨⟨hn, fun x y => by rw [LocalAdditiveCharacter₃.ev_add B]; exact hpsi _ _, fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have := (key (x / pv v D.val)).2 (by rw [norm_div]; exact (div_le_one hn).2 hx) 1 (by rw [norm_one])
    rwa [mul_one, mul_div_cancel₀ _ hD0] at this
  · have := (not_congr (key (x / pv v D.val))).2 (by rw [norm_div, not_le]; exact (one_lt_div hn).2 hx)
    push Not at this
    obtain ⟨y, hy, hne⟩ := this
    refine ⟨y, hy, ?_⟩
    rwa [← mul_assoc, mul_div_cancel₀ _ hD0] at hne
  · have h1 := congrArg norm hm
    rw [norm_mul, norm_one] at h1
    have := hI v
    nlinarith

end GeneralLinearForms.Proofs₂.FunctionalEquationGrowth
