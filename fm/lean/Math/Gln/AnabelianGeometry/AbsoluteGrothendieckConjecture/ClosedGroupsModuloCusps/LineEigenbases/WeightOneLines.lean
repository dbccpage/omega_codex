import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.LocalEigenbasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.CyclePolynomialOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.TorsionTranslation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
  AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 AbsoluteGrothendieck.T0 MvPowerSeries
open AbsoluteGrothendieck.L0 (shift)
noncomputable section

theorem weight_one_line_eigenbasis_holds (p : ℕ) [Fact p.Prime] : L1_Cut p := by
  intro h R f n act N U T δ ρ lam H CC _ io β w hT ζ hζ
  revert β ζ
  change ∀ β : Fin 1 → (Fin h → ℤ_[p]) → CC, H.dat.Tan io β w → ∀ ζ : Fin h → ℂ_[p], AbsoluteGrothendieck.TransportRankOne.IsPrimePowerTorsionPoint p ζ →
    ∃ wt : Fin n → ℤ, LeafModule₂.Loc (h := h) (R := R) (f := f) (H.dat.lfF (shift p ζ) io β w) wt
  intro β hT ζ hζ
  have := charZero_leafField io
  have hO : leafCompatibility (h := h) (R := R) (f := f) (H.dat.lfF (shift p ζ) io β w) := leafCompatibility_lfF_shift H.dat hT hζ
  obtain ⟨y, hy⟩ := H.jd ζ hζ
  simp only [JZ_range_iff_mem, theta_add_smul_sub_eq_correctedConnection] at hy
  let π : padicComplexPowerSeries p h →+* PS 0 CC := leafRestrictionRingHom io β
  have hπ : ∀ g, π g = onL io β g := leafRestrictionRingHom_apply io β
  have hla : π (OpenSubgroupModule.lg p lam) = 0 := by
    rw [hπ, OpenSubgroupModule.lg, leafRestriction_sum_log]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact mul_eq_zero_of_left ((congrArg C (sum_mul_eq_zero_of_vecMul_eq_zero_of_fixed (N := N) (fun l => ((hT.2.2 0).2.2 l).trans
      (by rw [hT.2.1, Int.cast_one, one_mul])) H.lam_N)).trans (map_zero _)) _
  have hE : ∀ g, π (LogarithmicVectorField p N g) = WeightedEulerOperator w (π g) := fun g => by rw [hπ, hπ]; exact leafRestriction_discEuler_of_tangent H.dat hT g
  obtain ⟨L, hL, e1, e2, e3, e4⟩ : ∃ L : LeafModule₂ p CC 0 h R f, L = H.dat.lfF (shift p ζ) io β w ∧ L.w = w ∧
      L.T = (T.map (shift p ζ)).map π ∧ (L.d = fun r => π (boundaryAtTorsionPoint ζ δ r)) ∧ L.ρ = fun k r => π (vectorAtPoint p ζ (ρ k) r) :=
    ⟨_, rfl, rfl, by ext1 i j; exact (hπ _).symm, funext fun r => by rw [hπ, boundaryAtTorsionPoint_eq_shift hζ]; rfl,
      funext fun k => funext fun r => by rw [hπ, jz_eq_shift_zA]; rfl⟩
  rw [← hL] at hO ⊢
  have hD : ∀ v, (fun r => π (correctedConnection (LogarithmicVectorField p N) (T.map (shift p ζ)) (OpenSubgroupModule.lg p lam) (boundaryAtTorsionPoint ζ δ) y v r)) =
      k1_A (rankOneCorrectedLeaf L fun r => π (y r)) fun r => π (v r) := fun v => by
    rw [map_correctedConnection π hE, hla, L_A, ← e2, ← e3]
    funext r
    simp only [correctedConnection, zero_mul, add_zero, Pi.sub_apply, k2_Th_apply, integralRowFunctional_apply, e1, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
  have hρ : k1_St (rankOneCorrectedLeaf L fun r => π (y r)) := fun k => by
    obtain ⟨μ, hμ⟩ := exists_correctedConnection_cusp_eq_smul H hζ (OpenSubgroupModule.lg p lam) y k
    refine ⟨π μ, ?_⟩
    show k1_A _ (L.ρ k) = π μ • L.ρ k
    rw [e4, ← hD, hμ]
    funext r
    simp
  have hS : ∀ k, ∀ x ∈ spanSupIdealColumns (fun l => vectorAtPoint p ζ (ρ l)) (seriesOrderGeIdeal₂ p h (k + 1)),
      (fun r => π (x r)) ∈ k1_S (rankOneCorrectedLeaf L fun r => π (y r)) k := fun k x hx => by
    have := map_mem_spanSupIdealColumns π (J' := k1_J 0 CC k) (fun g hg => by
      rw [hπ]
      exact leafRestriction_mem_vanishingIdeal io β fun I hI => hg I (Nat.lt_succ_of_lt hI)) hx
    rw [← e4] at this
    exact mem_spanSupIdealColumns_iff.mp this
  refine exists_localEigenbasis_weights hO H.rk (fun r => π (y r)) hρ fun j r => ?_
  obtain ⟨q, v, wt, -, hg, he⟩ := hy j
  obtain ⟨b, hb⟩ := hg (Pi.single r 1)
  refine mem_of_sub_sum_eigenvectors_mem _ _ _ (fun l i => π (v l i)) (fun l => (wt l : ℤ)) (fun l => ?_) (fun l => io (b l)) _ ?_
  · convert hS j _ (he l) using 1
    funext i
    simp [← hD, smul_eq_C_mul]
  · convert hS j _ hb using 1
    funext i
    have hC : ∀ c, π (C c) = C (io c) := fun c => by rw [hπ, onL_C]
    simp [Finset.sum_apply, Pi.single_apply, apply_ite π, smul_eq_C_mul, hC]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
