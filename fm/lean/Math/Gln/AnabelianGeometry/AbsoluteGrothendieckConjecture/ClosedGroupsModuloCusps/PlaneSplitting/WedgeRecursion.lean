import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.WedgeEigenvectors

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {R : ℕ}

theorem wedge_sequence_recursion (T : Matrix (Fin R) (Fin R) (PS 1 CC)) (la : PS 1 CC) (d ρ : Fin R → PS 1 CC)
    (zz : ℕ → Fin R → LeafSeriesFractionField 1 CC) (ε : ℕ → Fin R → Fin R → PS 1 CC)
    (hρ : ∀ i, WeightedEulerOperator ![1, 0] (ρ i) + ∑ l, T i l * ρ l = ρ i) (hd : ∀ r, ∑ l, T l r * d l = WeightedEulerOperator ![1, 0] (d r))
    (hdρ : ∑ i, d i * ρ i = 0) (h0 : ∑ i, ik (d i) * zz 0 i = 0)
    (hz : ∀ j i, sK 1 CC * zz (j + 1) i = EulerDerivationFractionField ![1, 0] (zz j i) + ∑ l, ik (T i l) * zz j l + ik la * zz j i - zz j i)
    (hε : ∀ j i i', zz j i * ik (ρ i') - zz j i' * ik (ρ i) = ik (ε j i i')) :
    (∀ n i j, MvPowerSeries.X 0 * ε (n + 1) i j = WeightedEulerOperator ![1, 0] (ε n i j) + lgA T (la - 2) (ε n) i j) ∧
      ∀ n, lgK d ρ (ε n) := by
  have inj : Function.Injective (ik : PS 1 CC → LeafSeriesFractionField 1 CC) := IsFractionRing.injective _ _
  have hs : sK 1 CC ≠ 0 := sK_ne
  have hρ' : ∀ i, EulerDerivationFractionField ![1, 0] (ik (ρ i) : LeafSeriesFractionField 1 CC) = ik (ρ i) - ∑ l, ik (T i l) * ik (ρ l) := fun i => by
    rw [fractionEuler_toFraction, eq_sub_iff_add_eq]
    conv_rhs => rw [← hρ i]
    simp only [map_add, map_sum, map_mul]
  have hdρ' : ∑ i, (ik (d i) : LeafSeriesFractionField 1 CC) * ik (ρ i) = 0 := by
    simpa only [map_sum, map_mul, map_zero] using congrArg (ik : PS 1 CC → LeafSeriesFractionField 1 CC) hdρ
  have hc : ∀ n, ∑ i, ik (d i) * zz n i = 0 := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih =>
      refine mul_left_cancel₀ hs ?_
      have e1 := congrArg (EulerDerivationFractionField ![1, 0]) ih
      rw [fractionEuler_sum, fractionEuler_zero] at e1
      simp only [fractionEuler_mul, fractionEuler_toFraction, ← hd, map_sum, map_mul, Finset.sum_add_distrib, Finset.sum_mul] at e1
      rw [Finset.sum_comm] at e1
      have e2 : ∀ i, sK 1 CC * (ik (d i) * zz (n + 1) i) = (∑ l, ik (T i l) * ik (d i) * zz n l +
          ik (d i) * EulerDerivationFractionField ![1, 0] (zz n i)) + (ik la - 1) * (ik (d i) * zz n i) := fun i => by
        rw [mul_left_comm, hz]
        have : ∑ l, ik (T i l) * ik (d i) * zz n l = ik (d i) * ∑ l, ik (T i l) * zz n l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [this]; ring
      rw [Finset.mul_sum, mul_zero]
      simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [e1, ih]; simp
  refine ⟨fun n i j => inj ?_, fun n => ⟨fun i j => inj ?_, fun i j k => inj ?_, fun j => inj ?_⟩⟩
  · simp only [lgA, map_add, map_sum, map_mul, map_sub, map_ofNat, ← fractionEuler_toFraction, ← hε, fractionEuler_sub, fractionEuler_mul, hρ',
      mul_sub, Finset.sum_sub_distrib]
    have e1 := hz n i
    have e2 := hz n j
    have s1 : ∀ (a : Fin R) (c : LeafSeriesFractionField 1 CC), ∑ l, ik (T a l) * (zz n l * c) = (∑ l, ik (T a l) * zz n l) * c :=
      fun a c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    have s2 : ∀ (a : Fin R) (c : LeafSeriesFractionField 1 CC), ∑ l, ik (T a l) * (c * ik (ρ l)) = c * ∑ l, ik (T a l) * ik (ρ l) :=
      fun a c => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [s1, s1, s2, s2]
    change sK 1 CC * _ - sK 1 CC * _ = _
    linear_combination ik (ρ j) * e1 - ik (ρ i) * e2
  · rw [map_add, ← hε, ← hε, map_zero]; ring
  · simp only [map_add, map_mul, ← hε, map_zero]; ring
  · simp only [map_sum, map_mul, ← hε, map_zero, mul_sub, Finset.sum_sub_distrib]
    have s1 : ∑ l, ik (d l) * (zz n l * ik (ρ j)) = (∑ l, ik (d l) * zz n l) * ik (ρ j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    have s2 : ∑ l, ik (d l) * (zz n j * ik (ρ l)) = zz n j * ∑ l, ik (d l) * ik (ρ l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [s1, s2, hc, hdρ']; simp

theorem wedge_eigenvalue_equation (T : Matrix (Fin R) (Fin R) (PS 1 CC)) (la y : PS 1 CC) (ρ w : Fin R → PS 1 CC)
    (ε : Fin R → Fin R → PS 1 CC) (hρ : ∀ i, WeightedEulerOperator ![1, 0] (ρ i) + ∑ l, T i l * ρ l = ρ i)
    (hε : ∀ i j, ε i j = w i * ρ j - w j * ρ i)
    (he : ∀ i j, WeightedEulerOperator ![1, 0] (ε i j) + lgA T (la - 2) ε i j = y * ε i j) :
    wg ρ (fun i => WeightedEulerOperator ![1, 0] (w i) + ((T + Matrix.diagonal fun _ => la) *ᵥ w) i - (1 + y) * w i) = 0 := by
  funext q
  have e := he q.divNat q.modNat
  have e1 := hρ q.divNat
  have e2 := hρ q.modNat
  have s1 : ∀ (a : Fin R) (c : PS 1 CC), ∑ l, T a l * (w l * c) = (∑ l, T a l * w l) * c :=
    fun a c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
  have s2 : ∀ (a : Fin R) (c : PS 1 CC), ∑ l, T a l * (c * ρ l) = c * ∑ l, T a l * ρ l :=
    fun a c => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  simp only [lgA, hε, seriesEuler_sub, seriesEuler_mul, mul_sub, Finset.sum_sub_distrib, s1, s2] at e
  simp only [wg, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.zero_apply]
  simp only [mulVec, dotProduct]
  linear_combination e - w q.divNat * e2 + w q.modNat * e1

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
