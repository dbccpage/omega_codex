import Gln.ForMathlib.NumberField.House.Bounds
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.ConditionalProjection
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.Reduction
import Gln.GaussianModel.AbcAndZeta.Lift.Adelic.ReductionModuloPrime
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone RealFiltration Finset DigitHeight
  ParabolicBundle
open scoped OnePoint

noncomputable section

open MetricLattice IsSortingLattice RealInnerProductSpace in
theorem RealFiltration.IsBounded.dist_sq_le_mul_relVal_of_mean_eq {L : Type*}
    [CompleteMetricLattice L] {x y : RealFiltration L} {R : ℝ} (hx : x.IsBounded R)
    (hy : y.IsBounded R) (mean_eq : x.mean = y.mean) : dist x y ^ 2 ≤ 4 * R * relVal x y := by
  let gain (z : RealFiltration L) := ⟪z, x ⊔ y⟫ - ⟪z, x ⊓ y⟫
  have mono : Monotone gain := monotone_inner_sub inf_le_sup
  have means : (x ⊔ y).mean - (x ⊓ y).mean = 2 * relVal x y := by
    simp only [relVal, val_eq_mean]
    linarith [mean_sup_add_mean_inf x y]
  calc dist x y ^ 2 = gain (x ⊔ y) - gain (x ⊓ y) := by
        simp only [← dist_inf_sup x y, dist_sq_eq, gain, inner_self, inner_comm (x ⊔ y)]
        ring
    _ ≤ gain (const R) - gain (const (-R)) :=
        sub_le_sub (mono (sup_le hx.2 hy.2)) (mono (le_inf hx.1 hy.1))
    _ = 4 * R * relVal x y := by
        simp only [gain, inner_comm (const _), inner_const_right]
        linear_combination 2 * R * means

namespace AdelicModel

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {A : AdelicModel F}
  {D : ParabolicStructure A.M ι} {a : ι → OnePoint (𝓞 F)}

theorem exists_forall_dist_harderNarasimhanAt_le {s : 𝓞 F}
    (stepsIn : ∀ i, (D.weightedFlag i).StepsIn (A.definableSubspaces Unit))
    (nodes : ∀ i, D.markedPoint i = (a i).map (algebraMap (𝓞 F) F))
    (off : ((s : F) : OnePoint F) ∉ Set.range D.markedPoint) :
    ∃ C, ∀ v : ResiduePoint (𝓞 F), C ≤ v.ideal.normalizedLogNorm → ∀ {ν : ι ↪ _},
      (∀ i, ν i = (a i).map v.toResidue) →
        letI r := A.reductionAt v
        dist (r.mapFiltration (D.harderNarasimhanAt (s : F)))
          (harderNarasimhanFibre ν (r.mapFiltration <| D.weightedFlag ·) (v.toResidue s)) ≤ 1 := by
  let ev (j) := evalMatrix (s : OnePoint (𝓞 F)) (j + 1)
  have bounded (j) : ∃ B, ∀ T n, A.lattices.index T n (ev j) (D.sections (j + 1)) ≤ B :=
    have mem := D.sections_mem A.degree.isClosedUnderMatrices A.degree.top_mem stepsIn (j + 1)
    ⟨_, fun T n => le_sub_iff_add_le'.2 (A.degree.infKer_add_le _ mem _ T n)⟩
  choose B bound using bounded
  have ev_map {k} [CommRing k] (f : 𝓞 F →+* k) (j) :
      (ev j).map f = evalMatrix (f s : OnePoint k) (j + 1) := jetRow_map ..
  refine ⟨4 * D.totalJumpBound * ∑ j ∈ range (2 * D.totalJumpBound), B j, fun v large ν hν => ?_⟩
  let r := A.reductionAt v
  set y := r.mapFiltration (D.harderNarasimhanAt (s : F))
  set x := harderNarasimhanFibre ν (r.mapFiltration <| D.weightedFlag ·) (v.toResidue s)
  set ρ := D.totalJumpBound
  have hy : y.HasIntegerJumps ρ := (D.hasIntegerJumps_harderNarasimhanAt _).map _
  have hx : x.HasIntegerJumps ρ :=
    hasIntegerJumps_harderNarasimhanFibre _ _ fun i => (D.hasIntegerJumps i).map _
  have mean_eq : y.mean = x.mean := by
    simp [x, y, r.mean_mapFiltration, D.mean_harderNarasimhanAt, mean_harderNarasimhanFibre]
  let i (j) := (A.lattices v.ideal).truncatedIndex (ev j) (D.sections (j + 1)) 1
  have steps (j : ℕ) : MetricLattice.relVal (y.step (ρ - j)) (x.step (ρ - j)) ≤ i j := by
    have values : y.step (ρ - j) = r.app ((D.sections (j + 1)).map ((ev j).mapAlgebraMap F)) := by
      rw [Matrix.mapAlgebraMap, ev_map]
      exact congrArg r.app (D.step_harderNarasimhanAt_of_notMem off j)
    let V := (r.app (D.sections (j + 1))).map ((ev j).map v.toResidue)
    have values_le : V ≤ x.step (ρ - j) := by
      unfold V
      grw [ParabolicStructure.red_sections_le r nodes hν, ev_map]
      simpa [ρ, ParabolicStructure.totalJumpBound] using!
        map_parabolicSections_le_step_harderNarasimhanFibre ν _ (v.toResidue s) (D.jumpBound ·) j
    calc _ ≤ MetricLattice.relVal (y.step (ρ - j)) V := MetricLattice.relVal_mono le_rfl values_le
      _ ≤ dist (y.step (ρ - j)) V := by
          simp [MetricLattice.dist_eq_relVal_add_relVal, MetricLattice.relVal_nonneg]
      _ = i j := values ▸ A.dist_reductionAt_map ..
  have drop (j) : v.ideal.normalizedLogNorm * i j ≤ B j := by
    simpa [GlobalLattices.index] using bound j {v.ideal} 1
  have pos := v.ideal.normalizedLogNorm_pos
  refine (sq_le_one_iff₀ dist_nonneg).1 ((mul_le_iff_le_one_right pos).1 ?_)
  calc v.ideal.normalizedLogNorm * dist y x ^ 2
    _ ≤ 4 * ρ * ∑ j ∈ range (2 * ρ), v.ideal.normalizedLogNorm * i j := by
        grw [hy.isBounded.dist_sq_le_mul_relVal_of_mean_eq hx.isBounded mean_eq,
          hy.relVal_eq_sum hx, steps, mul_left_comm, mul_sum]
    _ ≤ 4 * ρ * ∑ j ∈ range (2 * ρ), B j := by grw [drop]
    _ ≤ v.ideal.normalizedLogNorm := large

end AdelicModel
