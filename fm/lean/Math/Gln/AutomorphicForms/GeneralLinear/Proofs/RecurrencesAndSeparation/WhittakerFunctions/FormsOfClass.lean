import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.Rationality
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.HeckeRecurrence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.ClassAdmissibilityAction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem act_finset_sum_left {H ι : Type} [Group H] (s : Finset ι) (μ : ι → H →₀ ℂ) (F : H → ℂ) : act (∑ i ∈ s, μ i) F = ∑ i ∈ s, act (μ i) F := by
  induction s using Finset.induction_on with
  | empty => funext g; simp [act]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, act_add_left₂, ih]

theorem co_act [AdeleTopologyProperties k] {c : k} (A : CoefficientOperatorProperties k n c) (p : ℕ) (μ : G k n →₀ ℂ) (φ : AdelicBoundedContinuous k n) : co c p (act μ ⇑φ) = act μ (co c p ⇑φ) := by
  obtain ⟨L, -, hL⟩ := A.clm p
  have e : act μ ⇑φ = ⇑(∑ y ∈ μ.support, μ y • RightTranslationOperator₂ y φ) := by
    funext g
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    rfl
  rw [e, ← hL, map_sum]
  funext g
  rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul]
  show μ y * (L (RightTranslationOperator₂ y φ)) g = μ y * co c p ⇑φ (g * y)
  rw [hL, ← A.rt]
  rfl

theorem blockScalar_mul {R : Type} [CommRing R] (a b : Rˣ) : (blockScalarDiagonal 1 (a * b) : GL (Fin n) R) = blockScalarDiagonal 1 a * blockScalarDiagonal 1 b := by
  refine Units.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem on_jFin (C : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v x : G k n) :=
  ⟨(C.jF v x).1, fun w hw => (C.jF v x).2.2 w (by simpa using hw)⟩

theorem exists_boundedContinuous_of_class {f : Form k} {φ : G k f.n → ℂ} (h : InCuspidalClass f φ) : ∃ φb : AdelicBoundedContinuous k f.n, ⇑φb = φ := by
  obtain ⟨hc, -⟩ := h
  obtain ⟨C, hC⟩ := hc.bdd
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup φ hc.cont C hC, rfl⟩

theorem cl_inv {f : Form k} {φ : G k f.n → ℂ} (h : InCuspidalClass f φ) : IsInvariantRationalUnipotentFromRow f.n φ := fun γ g _ => h.1.inv γ g

end GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co
