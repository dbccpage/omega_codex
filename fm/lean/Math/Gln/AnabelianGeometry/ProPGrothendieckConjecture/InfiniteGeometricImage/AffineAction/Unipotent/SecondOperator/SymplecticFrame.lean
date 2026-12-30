import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.VectorDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LayerMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.GenericPointData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LimitsOfSolutions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.ContinuousAutomorphismTrace

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem fs_fr : ForallInfiniteMultiplierWeights fun p _ Y G s U _ e κ => ∀ t x a, Tq G s U t κ (2 * κ) x a → ∃ (G' : Subgroup (MulAut Y.Q)) (h : ℕ) (z : Fin h ⊕ Fin h → U) (χ : U →* IR.SurfacePowerSeriesRing p h) (Φ : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]) (T : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]),
    IR.IsUniversalSurfaceCharacter z χ ∧ cocyclePointHypotheses p G' z ∧ t4P U x a ∧ s ∈ G' ∧ t ∈ G' ∧ lg s x = κ • x ∧ lg t x = 0 ∧ (∀ n, lg s (fun y => (a y).coeff n) = fun y => ((2 * κ) • a y + (a y).derivative).coeff n) ∧ (∀ n, lg t (fun y => (a y).coeff n) = fun y => (Polynomial.C (x y)).coeff n) ∧
      (∀ c ∈ PlaneCocycles (PlaneCharacter x a (1 : U →* ℂ_[p])), c ∘ z = 0 → c = 0) ∧ (∀ v, IsZeroExtendedHom U (Φ v) ∧ ∀ i, Φ v (z i) = v i) ∧ (∀ v, lg s (Φ v) = Φ (T *ᵥ v)) ∧ (∀ u v, SurfaceGroupOuterActions.mu (T *ᵥ u) v + SurfaceGroupOuterActions.mu u (T *ᵥ v) = e * SurfaceGroupOuterActions.mu u v) ∧ (∃ i, x (z i) ≠ 0) ∧ ∃ i, (a (z i)).coeff 0 ≠ 0 := by
  rintro p _ Y G s q U - - sm ss hq - - cr - κ - - - - _ x a ⟨⟨hx, x0, sx, tx, ⟨N, hN⟩, ha⟩, -, -, τ, -, -, -, -, -, -, rfl, -⟩
  obtain ⟨h, z, χ, u⟩ := PowerSeriesLayers.CharacteristicOpenLayers.layer_property_of_as universalStatement_holds _ le_rfl PowerSeriesLayers.CharacteristicOpenLayers.inner_le_homologyTrivialAutomorphisms_top U cr.1
  obtain ⟨G', g1, g2, ag⟩ := exists_subgroup_of_small_automorphisms Y
  obtain ⟨φ, _, A, f1, f2, -, -, f3⟩ := exists_layer_matrices_muBilinForm_skew cr u.2.1
  obtain ⟨-, -, f3, f4⟩ := f3 s ss
  obtain ⟨e, e1, e2⟩ := f4 q hq
  replace ha := fun n => ha n _ rfl
  simp only [fs_l1] at sx tx ha
  have nz : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ≠ 0 → ∃ i, l (z i) ≠ 0 := fun l m o => not_forall.1 fun w => o ((f2 l m).symm.trans ((congrArg _ (funext w)).trans (map_zero _)))
  exact ⟨G', h, z, χ, lgF φ, SurfaceGroupOuterActions.bc (A s), u, ag _ t4_k U (fun k o => cr.2 k (g2 k o).1) h z χ u, ⟨hx, ⟨N, hN⟩, fun n => (ha n).1⟩, g1 s ss, g1 _ (sm _ (τ _).2).1, sx, tx, fun n => (ha n).2.2.trans (funext fun y => by simp),
    fun n => (ha n).2.1.trans (funext fun y => by rw [Polynomial.coeff_C]; split_ifs <;> rfl), fun c m => ((ag _ (ev_main nodalCurveReduction_holds₇) U x a N hx (fun n => (ha n).1) hN h z χ u 1 (IsLocallyConstant.const 1) _ rfl).2.2.1 c m).1, f1, fun v => (f3 v).symm,
    e1 ▸ e2, nz x hx x0, nz _ (ha 0).1 fun o => x0 ((ha 0).2.1.symm.trans (by rw [o]; exact funext fun y => by simp [lg, tendsto_const_nhds.limUnder_eq]))⟩
end ProPGrothendieck.SO.A.U
