import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.LocalIdentification
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalZetaOperator.Level
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.DoubleCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan
import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelTopDegree
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalGaussSumMatrix GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def BoxCharacter₂ (χ : v.adicCompletion k → ℂ) (r : Fin n → ℝ) (s : v.adicCompletion k) (l : Fin n) (x : Mx n (v.adicCompletion k)) : ℂ :=
  if ∀ a b, ‖x a b‖ ≤ r b then χ (s * x l l) else 0

theorem Bx_mem_TsF (Bs : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (hχ : Chr χ ρ) (r : Fin n → ℝ) (hr : ∀ b, 0 < r b)
    (s : v.adicCompletion k) (l : Fin n) : BoxCharacter₂ χ r s l ∈ TsF (v.adicCompletion k) n := by
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have nadd : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((Bs.nrm v x).2.2 y).2
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ?_, ?_⟩
  · refine ⟨{y | ∀ a b, ‖y a b - x a b‖ < min (r b) (ρ / (‖s‖ + 1))}, ?_, ?_, ?_⟩
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_lt (by fun_prop) continuous_const
    · intro a b
      have : 0 < ρ / (‖s‖ + 1) := div_pos hχ.pos (by positivity)
      simp [hr b, this]
    · intro y hy
      have h1 : (∀ a b, ‖y a b‖ ≤ r b) ↔ ∀ a b, ‖x a b‖ ≤ r b := by
        constructor
        · intro h a b
          have := nadd (y a b) (-(y a b - x a b))
          rw [norm_neg] at this
          have e : y a b + -(y a b - x a b) = x a b := by ring
          rw [e] at this
          exact this.trans (max_le (h a b) ((hy a b).le.trans (min_le_left _ _)))
        · intro h a b
          have := nadd (x a b) (y a b - x a b)
          have e : x a b + (y a b - x a b) = y a b := by ring
          rw [e] at this
          exact this.trans (max_le (h a b) ((hy a b).le.trans (min_le_left _ _)))
      have h2 : χ (s * y l l) = χ (s * x l l) := by
        have e : s * y l l = s * x l l + s * (y l l - x l l) := by ring
        rw [e, hχ.add, hχ.one (s * (y l l - x l l)), mul_one]
        rw [norm_mul]
        have h3 := (hy l l).le.trans (min_le_right _ _)
        calc ‖s‖ * ‖y l l - x l l‖ ≤ (‖s‖ + 1) * (ρ / (‖s‖ + 1)) := by
              apply mul_le_mul (by linarith) h3 (norm_nonneg _) (by positivity)
          _ = ρ := by field_simp
      unfold BoxCharacter₂
      simp only [h1, h2]
  · refine HasCompactSupport.intro (K := Set.pi Set.univ fun _ => Set.pi Set.univ fun b => Metric.closedBall 0 (r b))
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun b => isCompact_closedBall _ _) fun x hx => ?_
    unfold BoxCharacter₂
    rw [if_neg]
    intro h
    exact hx fun a _ b _ => by simpa using h a b

theorem conj_mem_testFunctions {Ψ : Mx n (v.adicCompletion k) → ℂ} (h : Ψ ∈ TsF (v.adicCompletion k) n) : (fun x => conj (Ψ x)) ∈ TsF (v.adicCompletion k) n := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · exact IsLocallyConstant.comp h1 (starRingEnd ℂ)
  · exact HasCompactSupport.comp_left (g := starRingEnd ℂ) h2 (map_zero _)

theorem transposeInverse_val₃ {R : Type} [CommRing R] (g : GL (Fin n) R) : (transposeInverse₃ g).val = (g⁻¹).valᵀ := rfl

theorem transposeInverse_mem_congruenceSubgroup (hb : St_bas) (hc : St_cmp) {t : v.adicCompletion k} {κ : GL (Fin n) (v.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ v n t) : transposeInverse₃ κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have h' := Kl_inv hb hc v h
  refine ⟨(mem_maximalCompact_iff_isIntegralUnimodular (hb k) (hc k n) v _).2 ?_, fun a b => ?_⟩
  · rw [transposeInverse_val₃]; exact inM_transpose ((mem_maximalCompact_iff_isIntegralUnimodular (hb k) (hc k n) v _).1 h'.1)
  · have := h'.2 b a
    rw [transposeInverse_val₃]
    rw [Matrix.sub_apply, Matrix.one_apply] at this ⊢
    rw [Matrix.transpose_apply]
    simpa [eq_comm] using this

theorem mem_integralGL_iff_det_and_norm_le (hb : St_bas) (hc : St_cmp) (y : GL (Fin n) (v.adicCompletion k)) :
    y ∈ KO v n ↔ (Valued.v y.val.det = WithZero.exp (-(0 : ℤ)) ∧ ∀ a b, ‖y.val a b‖ ≤ 1) := by
  rw [mem_maximalCompact_iff_isIntegralUnimodular (hb k) (hc k n) v, IsIntegralUnimodular, (((hb k).nrm v y.val.det).2.1 0)]
  simp [and_comm]

end GeneralLinearForms.Proofs₂.LocalLevelTopDegree
