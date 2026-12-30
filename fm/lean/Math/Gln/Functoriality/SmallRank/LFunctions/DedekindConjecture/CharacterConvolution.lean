import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
open MeasureTheory Filter Topology
open scoped ComplexConjugate NNReal
open SimpleTraceFormula (cv adj)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.convolutionStatement_holds
structure Ac {H : Type} [Group H] (U : Subgroup H) (B A : H → ℂ) : Prop where
  h0 : ∀ x ∉ U, B x = 0
  h1 : ∀ u ∈ U, B u * B u⁻¹ = 1
  hl : ∀ u ∈ U, ∀ g, A (u * g) = B u * A g
  hr : ∀ u ∈ U, ∀ g, A (g * u) = B u * A g
section one
variable {H : Type} [Group H] [MeasurableSpace H] (μ : Measure H) {A B : H → ℂ} {U : Subgroup H}
theorem conv_left_of_isBiEquivariant (hm : MeasurableSet (U : Set H)) (h : Ac U B A) (g : H) : cv μ B A g = μ.real U * A g := by
  have e : (fun y => B y * A (y⁻¹ * g)) = (U : Set H).indicator fun _ => A g := by
    funext y
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem (by exact hy), h.hl _ (inv_mem hy), ← mul_assoc, h.h1 _ hy, one_mul]
    · rw [Set.indicator_of_notMem (by exact hy), h.h0 _ hy, zero_mul]
  show ∫ y, B y * A (y⁻¹ * g) ∂μ = _
  rw [e, integral_indicator_const _ hm, Complex.real_smul]
theorem conv_right_of_isBiEquivariant [MeasurableMul H] [μ.IsMulLeftInvariant] (hm : MeasurableSet (U : Set H)) (h : Ac U B A) (g : H) :
    cv μ A B g = μ.real U * A g := by
  have e : (fun y => A (g * y) * B ((g * y)⁻¹ * g)) = (U : Set H).indicator fun _ => A g := by
    funext y
    have e' : (g * y)⁻¹ * g = y⁻¹ := by group
    rw [e']
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem (by exact hy), h.hr _ hy, mul_right_comm, h.h1 _ hy, one_mul]
    · rw [Set.indicator_of_notMem (by exact hy), h.h0 _ (fun c => hy (by simpa using inv_mem c)), mul_zero]
  show ∫ y, A y * B (y⁻¹ * g) ∂μ = _
  rw [← integral_mul_left_eq_self (fun y => A y * B (y⁻¹ * g)) g, e, integral_indicator_const _ hm, Complex.real_smul]
end one
section two
variable {H₁ H₂ : Type} [Group H₁] [Group H₂]
def pureTensor₂ (a : H₁ → ℂ) (P : H₂ → ℂ) (x : H₁ × H₂) : ℂ := a x.1 * P x.2
theorem adj_ten_eq_ten_adj (a : H₁ → ℂ) (P : H₂ → ℂ) : adj (pureTensor₂ a P) = pureTensor₂ (adj a) (adj P) := by
  funext x; simp [adj, pureTensor₂]
variable [TopologicalSpace H₁] [IsTopologicalGroup H₁] [LocallyCompactSpace H₁] [SecondCountableTopology H₁]
  [MeasurableSpace H₁] [BorelSpace H₁]
  [TopologicalSpace H₂] [IsTopologicalGroup H₂] [LocallyCompactSpace H₂] [SecondCountableTopology H₂]
  [MeasurableSpace H₂] [BorelSpace H₂]
theorem haar_prod [m : MeasurableSpace (H₁ × H₂)] [hb : BorelSpace (H₁ × H₂)] (μ : Measure (H₁ × H₂)) [μ.IsHaarMeasure]
    (ν : Measure H₁) [ν.IsHaarMeasure] (ρ : Measure H₂) [ρ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : H₁ → ℂ) (P : H₂ → ℂ), ∫ x, a x.1 * P x.2 ∂μ = c * ((∫ x, a x ∂ν) * ∫ x, P x ∂ρ) := by
  have e : m = Prod.instMeasurableSpace := by
    rw [hb.measurable_eq]; exact (Prod.borelSpace (α := H₁) (β := H₂)).measurable_eq.symm
  subst e
  have hp : 0 < Measure.haarScalarFactor μ (ν.prod ρ) := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨(Measure.haarScalarFactor μ (ν.prod ρ) : ℝ≥0), by exact_mod_cast hp, fun a P => ?_⟩
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ (ν.prod ρ)]
  rw [integral_smul_nnreal_measure, integral_prod_mul, NNReal.smul_def, Complex.real_smul]
variable [m : MeasurableSpace (H₁ × H₂)] {μ : Measure (H₁ × H₂)} {ν : Measure H₁} {ρ : Measure H₂} {c : ℝ}
theorem conv_pureTensor (hc : ∀ (a : H₁ → ℂ) (P : H₂ → ℂ), ∫ x, a x.1 * P x.2 ∂μ = c * ((∫ x, a x ∂ν) * ∫ x, P x ∂ρ))
    (a b : H₁ → ℂ) (P Q : H₂ → ℂ) (g : H₁ × H₂) :
    cv μ (pureTensor₂ a P) (pureTensor₂ b Q) g = c * (cv ν a b g.1 * cv ρ P Q g.2) := by
  have e : (fun y : H₁ × H₂ => pureTensor₂ a P y * pureTensor₂ b Q (y⁻¹ * g)) =
      fun y => (fun y₁ => a y₁ * b (y₁⁻¹ * g.1)) y.1 * (fun y₂ => P y₂ * Q (y₂⁻¹ * g.2)) y.2 := by
    funext y; simp only [pureTensor₂, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]; ring
  show ∫ y, pureTensor₂ a P y * pureTensor₂ b Q (y⁻¹ * g) ∂μ = _
  rw [e]; exact hc (fun y₁ => a y₁ * b (y₁⁻¹ * g.1)) (fun y₂ => P y₂ * Q (y₂⁻¹ * g.2))
theorem conv_const_mul_const_mul (s : ℂ) (f h : H₁ × H₂ → ℂ) (g : H₁ × H₂) :
    cv μ (fun x => s * f x) (fun x => s * h x) g = s * s * cv μ f h g := by
  show ∫ y, s * f y * (s * h (y⁻¹ * g)) ∂μ = s * s * ∫ y, f y * h (y⁻¹ * g) ∂μ
  rw [← integral_const_mul]; congr 1; funext y; ring
theorem cv4 [MeasurableMul H₂] [ρ.IsMulLeftInvariant]
    (hc : ∀ (a : H₁ → ℂ) (P : H₂ → ℂ), ∫ x, a x.1 * P x.2 ∂μ = c * ((∫ x, a x ∂ν) * ∫ x, P x ∂ρ))
    {U : Subgroup H₂} {A B : H₂ → ℂ} (hm : MeasurableSet (U : Set H₂)) (hA : Ac U B A) (hB : Ac U B B)
    (ha : adj B = B) (α β υ : H₁ → ℂ) :
    cv μ (cv μ (pureTensor₂ υ B) (pureTensor₂ α A)) (adj (cv μ (pureTensor₂ υ B) (pureTensor₂ β B))) =
      fun x => ((c * ρ.real U) ^ 3 : ℝ) * pureTensor₂ (cv ν (cv ν υ α) (adj (cv ν υ β))) A x := by
  have I1 : cv μ (pureTensor₂ υ B) (pureTensor₂ α A) = fun x => ((c * ρ.real U : ℝ) : ℂ) * pureTensor₂ (cv ν υ α) A x := by
    funext x; rw [conv_pureTensor hc, conv_left_of_isBiEquivariant ρ hm hA]; simp only [pureTensor₂]; push_cast; ring
  have I2 : adj (cv μ (pureTensor₂ υ B) (pureTensor₂ β B)) = fun x => ((c * ρ.real U : ℝ) : ℂ) * pureTensor₂ (adj (cv ν υ β)) B x := by
    have : cv μ (pureTensor₂ υ B) (pureTensor₂ β B) = fun x => ((c * ρ.real U : ℝ) : ℂ) * pureTensor₂ (cv ν υ β) B x := by
      funext x; rw [conv_pureTensor hc, conv_left_of_isBiEquivariant ρ hm hB]; simp only [pureTensor₂]; push_cast; ring
    rw [this]; funext x
    have := congrFun (adj_ten_eq_ten_adj (cv ν υ β) B) x
    rw [ha] at this
    rw [← this]; simp [adj]
  funext x
  rw [I1, I2, conv_const_mul_const_mul, conv_pureTensor hc, conv_right_of_isBiEquivariant ρ hm hA]
  simp only [pureTensor₂]; push_cast; ring
end two
end DedekindConjecture.convolutionStatement_holds
