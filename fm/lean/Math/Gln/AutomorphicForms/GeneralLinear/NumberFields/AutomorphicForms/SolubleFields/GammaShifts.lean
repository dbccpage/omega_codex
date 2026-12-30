import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InducedSystem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ExponentLists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.RealShiftUniqueness
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Shifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)

namespace Gamma
open GeneralLinearForms.ArchimedeanWhittaker (iL iR wt dd)
open GeneralLinearForms.Twisted (RealWeilGroup)

theorem shifts_cons (x : CharacterEntry) (Y) : shifts (x ::ₘ Y) = {x.2 + (x.1.natAbs : ℂ) / 2, x.2 + (x.1.natAbs : ℂ) / 2 + 1} + shifts Y := Multiset.cons_bind _ _ _

theorem conj_Gammaℂ (s : ℂ) : conj (Gammaℂ s) = Gammaℂ (conj s) := by
  have c2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have a : arg (2 * Real.pi : ℂ) ≠ Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  rw [Gammaℂ_def, Gammaℂ_def, map_mul, map_mul, Gamma_conj, c2, ← map_neg, cpow_conj _ _ a]
  simp [c2]

theorem invGamma_shifts_cons (x : CharacterEntry) (Y) (s : ℂ) : ig (shifts (x ::ₘ Y)) s = (Gammaℂ (s + x.2 + (x.1.natAbs : ℂ) / 2))⁻¹ * ig (shifts Y) s := by
  simp only [shifts_cons, ig, Multiset.map_add, Multiset.prod_add, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, ← Gammaℝ_mul_Gammaℝ_add_one, mul_inv, add_assoc]

theorem iL_eq_inv_gammaComplex (x : CharacterEntry) : iL ℂ x = (Gammaℂ (x.2 + (x.1.natAbs : ℂ) / 2))⁻¹ := by simp [iL, wt, dd]

theorem fac (Y : Multiset CharacterEntry) (s : ℂ) (h : ∀ x ∈ Y, x.2.re = 0) :
    GaussianGammaProductLeft ℂ Y s = exp (Y.map fun x => (s + x.2) ^ 2).sum * ig (shifts Y) s ∧
      I ^ (Y.map (·.1.natAbs)).sum * GaussianGammaProductRight ℂ Y s = exp (Y.map fun x => (s + x.2) ^ 2).sum * conj (ig (shifts Y) (1 - conj s)) := by
  induction Y using Multiset.induction_on with
  | empty => simp [GaussianGammaProductLeft, GaussianGammaProductRight, ig, shifts]
  | cons x Y ih =>
    obtain ⟨a, b⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have c : conj x.2 = -x.2 := Complex.ext (by simp [h x (Multiset.mem_cons_self _ _)]) (by simp)
    have c2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    have w : wt ℂ x.1 = x.1.natAbs := by simp [wt, dd]
    have i : I ^ x.1.natAbs * I ^ (-(x.1.natAbs : ℤ)) = 1 := by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ I_ne_zero)]
    unfold GaussianGammaProductLeft GaussianGammaProductRight at *
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, invGamma_shifts_cons, exp_add, pow_add]
    refine ⟨by rw [a, iL_eq_inv_gammaComplex]; ring, ?_⟩
    have e : conj (1 - conj s + x.2 + (x.1.natAbs : ℂ) / 2) = 1 - (s + x.2) + ((-x.1).natAbs : ℂ) / 2 := by simp [c, c2]; ring
    rw [map_mul, map_inv₀, conj_Gammaℂ, e, iR, iL_eq_inv_gammaComplex]
    simp only [w]
    linear_combination (exp ((s + x.2) ^ 2) * (Gammaℂ (1 - (s + x.2) + ((-x.1).natAbs : ℂ) / 2))⁻¹) * (b + I ^ (Y.map (·.1.natAbs)).sum *
      (Y.map fun x => exp ((s + x.2) ^ 2) * iR ℂ (x.1, s + x.2)).prod * i)

theorem entry {z : ℂ} {m : ℤ} (h : 2 * z.re = m) : ∃ χ : RealWeilGroup → ℂ, FiniteCoverTheory.HasShifts χ {(en z).2 + ((en z).1.natAbs : ℂ) / 2, (en z).2 + ((en z).1.natAbs : ℂ) / 2 + 1} ∧
    (∀ w, Outer w → χ w = 0) ∧ ∀ ζ, χ (eW ζ) = ex z ζ + ex (-conj z) ζ := by
  have po (ζ : ℂ) : QuaternionForms.WeilReal.pos (eW ζ) = 2 * ζ.re := sh_pos ζ
  have ph (ζ : ℂ) : QuaternionForms.WeilReal.phase (eW ζ) = exp (ζ.im * I) := sh_phase ζ
  have r : (z.re : ℂ) = m / 2 := by rw [eq_div_iff two_ne_zero, mul_comm]; exact_mod_cast h
  have e (ζ : ℂ) : ex z ζ + ex (-conj z) ζ = exp ((-z.im : ℝ) * (2 * ζ.re : ℝ) * I) * (2 * cos (m.natAbs * ζ.im)) := by
    have : cos (m.natAbs * ζ.im) = cos (m * ζ.im) := by
      obtain e | e := m.natAbs_eq
      · rw [congrArg (Int.cast : ℤ → ℂ) e, Int.cast_natCast]
      · rw [congrArg (Int.cast : ℤ → ℂ) e, Int.cast_neg, Int.cast_natCast, neg_mul, cos_neg]
    rw [this, two_cos, mul_add, ← exp_add, ← exp_add, ex, ex]
    simp only [neg_re, neg_im, conj_re, conj_im, neg_neg, ofReal_neg, r]
    push_cast
    congr 2 <;> ring
  simp only [en, h, Int.floor_intCast, e]
  obtain n0 | n0 := m.natAbs.eq_zero_or_pos
  · refine ⟨_, by convert (FiniteCoverTheory.HasShifts.one (-z.im)).add (.sign (-z.im)) using 1; simp [n0, add_comm], fun w o => ?_, fun ζ => ?_⟩
    · simp [show QuaternionForms.WeilReal.phase w = 0 from o]
    · simp only [Pi.add_apply, po, ph, n0, exp_ne_zero]; simp; ring
  · refine ⟨_, by convert FiniteCoverTheory.HasShifts.induced (-z.im) n0 using 2 <;> [skip; congr 1] <;> push_cast <;> ring, fun w o => ?_, fun ζ => ?_⟩
    · simp [show QuaternionForms.WeilReal.phase w = 0 from o, n0.ne']
    · simp only [po, ph]
      rw [← Complex.exp_nat_mul, ← mul_assoc (m.natAbs : ℂ), ← ofReal_natCast, ← ofReal_mul m.natAbs, exp_ofReal_mul_I_re, ofReal_cos]

theorem list (L : Multiset ℂ) (h : ∀ z ∈ L, ∃ m : ℤ, 2 * z.re = m) : ∃ χ : RealWeilGroup → ℂ, FiniteCoverTheory.HasShifts χ (shifts (L.map en)) ∧
    (∀ w, Outer w → χ w = 0) ∧ ∀ ζ, χ (eW ζ) = tx L ζ + tx (L.map (-conj ·)) ζ := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, .zero, fun _ _ => rfl, fun _ => by simp [tx]⟩
  | cons z L ih =>
    obtain ⟨χ, a, b, c⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨m, hm⟩ := h z (Multiset.mem_cons_self _ _)
    obtain ⟨ψ, a', b', c'⟩ := entry hm
    refine ⟨ψ + χ, by rw [Multiset.map_cons, shifts_cons]; exact a'.add a, fun w o => by simp [b w o, b' w o], fun ζ => ?_⟩
    simp only [Pi.add_apply, c, c', tx, Multiset.map_cons, Multiset.sum_cons]
    ring

theorem pairs {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] (f : (k →+* ℂ) → ℂ) :
    ∑ σ, f σ = ∑ w : InfinitePlace k, (f w.embedding + f (ComplexEmbedding.conjugate w.embedding)) := by
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  have n : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := fun e =>
    InfinitePlace.isComplex_iff.1 (IsTotallyComplex.isComplex w) (ComplexEmbedding.isReal_iff.2 e.symm)
  rw [← Finset.sum_pair n]
  refine Finset.sum_congr (Finset.ext fun σ => ?_) fun _ _ => rfl
  conv_lhs => rw [← w.mk_embedding]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [eq_comm, InfinitePlace.mk_eq_iff]
  simp only [eq_comm]

theorem tx_finset_sum {ι : Type} (s : Finset ι) (l : ι → Multiset ℂ) (ζ : ℂ) : tx (∑ i ∈ s, l i) ζ = ∑ i ∈ s, tx (l i) ζ := by
  induction s using Finset.induction_on with
  | empty => simp [tx]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ← ih, tx, tx, tx, Multiset.map_add, Multiset.sum_add]

theorem exists_functionalEquation_rat [Footing] (Z : Scene) {ψ} {γ : Sys ℚ} (wa : IsWeaklyAutomorphic γ) (t : Z.M.Tr ψ γ) {ν} (h : FiniteCoverTheory.HasShifts (fun w => Automorphic.ind ψ (Z.P.ι w)) ν) : ∃ N ε, EpsilonFactors₂.HasFunctionalEquation q (lr γ) ν N ε := by
  obtain ⟨μ, hμ, cμ⟩ := Z.P.gamma ℚ ψ γ t
  obtain rfl := unique hμ h
  obtain ⟨-, A, -, -, a⟩ := GoodFieldModel.s_arch Z.M Z.P Z.liftingCondition
  obtain ⟨ν, -, s⟩ := (a ℚ GoodFieldModel.goodField_rat wholeQ).gamma γ wa
  obtain rfl := (Twisted.s_shifts ℚ _ _).1 _ cμ ((Twisted.s_shifts ℚ γ ν).2 (api ℚ) wa s)
  obtain ⟨_, _, _, E⟩ := epsilonFactors_base_rat.2.2 γ wa
  obtain ⟨s0, T, N, ε, Λ, n0, e1, d, fe, -, eu⟩ := s
  exact ⟨N, ε, E.roots, s0, n0, e1, T, Λ, d, fe, fun s hs => eu s (one_lt_two.trans hs)⟩
end Gamma

theorem s_gamma [Footing] (Z : Scene) (k : Type) [Field k] [NumberField k] : St_gamma Z k := by
  refine ⟨fun tc φ γ l t hl => ?_, Gamma.fac⟩
  obtain ⟨d, hd⟩ := t.1
  obtain ⟨wa, -, -, ψ, tψ, -, e⟩ := s_over Z k φ γ d t hd
  obtain ⟨o, l', u, s, c⟩ := s_lists Z k tc φ γ t
  obtain rfl := (u l).1 hl
  obtain ⟨χ, a, b, g⟩ := Gamma.list (∑ w : InfinitePlace k, l w.embedding) fun z hz => by
    obtain ⟨w, -, hz⟩ := Multiset.mem_sum.1 hz
    exact (c _).2 z hz
  have ms {β : Type} (f : ℂ → β) : (∑ w : InfinitePlace k, l w.embedding).map f = ∑ w : InfinitePlace k, (l w.embedding).map f := map_sum (Multiset.mapAddMonoidHom f) _ _
  refine Gamma.exists_functionalEquation_rat Z wa tψ ?_
  rw [e, ← ms]
  convert a using 2 with w
  by_cases h : Outer w
  · rw [o w h, b w h]
  · obtain ⟨ζ, rfl⟩ := (Twisted.s_weil.1 w).1 h
    rw [s, g, ms, Gamma.pairs, Gamma.tx_finset_sum, Gamma.tx_finset_sum, ← Finset.sum_add_distrib]
    simp only [fun σ => (c σ).1]

end GeneralLinearForms.OneLevel
