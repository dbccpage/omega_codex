import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)

namespace SeriesExpansions
open GeneralLinearForms.Pairs.Equation (residueCardCpow_ne)
variable {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {P Q : ℂ → ℂ}

theorem unique {c c' : ℤ → ℂ} (σ : ℝ) (h : ∀ s : ℂ, s.re = σ → ∃ z, HasSum (fun k => c k * qs v s ^ k) z ∧ HasSum (fun k => c' k * qs v s ^ k) z) : c = c' := by
  have l : (Real.log (q v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos Pairs.one_lt_q).ne'
  have w (t : ℝ) (k : ℤ) : qs v (σ - (t / Real.log (q v) : ℝ) * I) ^ k = qs v σ ^ k * exp (k * t * I) := by
    rw [EpsilonFactors₂.Loc.residueCpow_eq_exp, EpsilonFactors₂.Loc.residueCpow_eq_exp, ← exp_int_mul, ← exp_int_mul, ← exp_add, ofReal_div]
    congr 1; field_simp; ring
  funext j
  refine sub_eq_zero.1 ((mul_eq_zero.1 (Pairs.FactorsLeaf.fourier (c := fun k => (c k - c' k) * qs v σ ^ k) (fun t => ?_) j)).resolve_right (zpow_ne_zero _ (residueCardCpow_ne _)))
  obtain ⟨z, a, b⟩ := h (σ - (t / Real.log (q v) : ℝ) * I) (by simp [-ofReal_div])
  simpa only [w, sub_self, sub_mul, mul_assoc] using a.sub b

theorem hasSum {c} (h : Expands v P c) (s : ℂ) : HasSum (fun k => c k * qs v s ^ k) (P s) :=
  h s ▸ hasSum_sum_of_ne_finset_zero fun k hk => by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]

theorem expands (h : P ∈ laurent v) : Expands v P (coeff v P) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  exact Classical.epsilon_spec (p := Expands v _) ⟨c, fun s => by simp [Finsupp.sum]⟩

theorem times_eq (hP : P ∈ laurent v) (hQ : Q ∈ laurent v) (a : ℤ → ℂ) (σ : ℝ) (h : ∀ s : ℂ, s.re = σ → ∃ z, HasSum (fun k => a k * qs v s ^ k) z ∧ P s * z = Q s) :
    times v P a = coeff v Q := unique (v := v) σ fun s hs => by
  obtain ⟨z, hz, e⟩ := h s hs
  refine ⟨_, ?_, hasSum (expands hQ) s⟩
  rw [← e, expands hP s]
  simp only [times, Finsupp.sum, Finset.sum_mul]
  refine hasSum_sum fun i _ => ?_
  rw [← (Equiv.addRight i).hasSum_iff]
  convert hz.mul_left (coeff v P i * qs v s ^ i) using 2 with k
  simp [zpow_add₀ (residueCardCpow_ne (v := v) s)]; ring
end SeriesExpansions
open SeriesExpansions

theorem s_series {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (v : Pl K) : St_series v := fun P hP => by
  have u {P c} (hP : P ∈ laurent v) (h : Expands v P c) : c = coeff v P := DFunLike.coe_injective (unique (v := v) 0 fun s _ => ⟨_, hasSum h s, hasSum (expands hP) s⟩)
  refine ⟨fun c => ⟨u hP, fun e => e ▸ expands hP⟩, fun Q hQ => ⟨fun V _ _ a => funext fun k => ?_, times_eq hP hQ⟩⟩
  have e {V : Type} [AddCommGroup V] [Module ℂ V] (f : ℤ → V) : (((coeff v P).sum fun i z => (coeff v Q).sum fun j w => Finsupp.single (i + j) (z * w)).sum fun i z => z • f i) =
      (coeff v P).sum fun i z => z • (coeff v Q).sum fun j w => w • f (i + j) := by
    rw [Finsupp.sum_sum_index (by simp) (by simp [add_smul])]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.sum_sum_index (by simp) (by simp [add_smul]), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun j _ => by rw [Finsupp.sum_single_index (by simp), mul_smul]
  rw [times, ← u ((s_laurent K v).mul _ hP _ hQ) fun s => Eq.trans ?_ (e fun k => qs v s ^ k).symm, e fun i => a (k - i)]
  · simp only [times, sub_sub]
  · rw [Pi.mul_apply, expands hP s, expands hQ s, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [mul_assoc, Finsupp.mul_sum, smul_eq_mul]
    simp only [smul_eq_mul, zpow_add₀ (Pairs.Equation.residueCardCpow_ne (v := v) s), mul_left_comm]

end GeneralLinearForms.Deligne
