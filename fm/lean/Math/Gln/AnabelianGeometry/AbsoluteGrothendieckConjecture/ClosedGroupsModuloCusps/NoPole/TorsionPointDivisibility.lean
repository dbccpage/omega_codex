import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.NoPole.WeightFiltration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.TorsionTranslation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.NoPoleWeightFiltration
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
  AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases MvPowerSeries
open AbsoluteGrothendieck.L0 (shift)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA PS WeightedEulerOperator onL)
open AbsoluteGrothendieck.TransportRankOne (IsPrimePowerTorsionPoint)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R n : ℕ} {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
  {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin 1 → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]} {ζ : Fin h → ℂ_[p]}

theorem exists_Eu_eq_X_zero_mul (b : PS 1 CC) : ∃ b', WeightedEulerOperator ![1, 0] b = X 0 * b' := by
  have : (X 0 : PS 1 CC) ^ 1 ∣ WeightedEulerOperator ![1, 0] b := X_pow_dvd_iff.mpr fun I hI => by
    rw [coeff_seriesEuler]
    simp [Nat.lt_one_iff.mp hI]
  rwa [pow_one] at this

theorem boundaryAtTorsionPoint_dotProduct_koszul (hζ : IsPrimePowerTorsionPoint p ζ) (r0 l0 : Fin R) : boundaryAtTorsionPoint ζ δ ⬝ᵥ vectorAtPoint p ζ (kos p δ r0 l0) = 0 := by
  have h0 : ∑ r, (th p (δ r) - 1) * kos p δ r0 l0 r = 0 := by
    simp only [kos, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub (th p _ - 1), Finset.sum_sub_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have h1 := congrArg (iwasawaShiftRingHom hζ) h0
  simp only [map_sum, map_mul, map_zero] at h1
  simp only [dotProduct, boundaryAtTorsionPoint_eq_shift hζ, jz_eq_shift_zA]
  exact h1

theorem X_pow_dvd_wedge_cusp_at_torsion_point (hG : Gen_Cut p) (H : IsCuspSplittingData p n act N U T δ ρ lam) (hζ : IsPrimePowerTorsionPoint p ζ) {io : ℂ_[p] →+* CC}
    {β : Fin 2 → (Fin h → ℤ_[p]) → CC}
    (hN : ∀ i l, ∑ j, io (N l j) * β i (Pi.single j 1) = (((![1, 0] : Fin 2 → ℤ) i : ℤ) : CC) * β i (Pi.single l 1))
    (r0 l0 : Fin R) (V : ℕ → Fin R → PS 1 CC)
    (h0 : ∀ i, V 0 i = X 0 * onL io β (shift p ζ (zA p (kos p δ r0 l0 i))))
    (hV : ∀ j i, V (j + 1) i = WeightedEulerOperator ![1, 0] (V j i) + ∑ l, onL io β (shift p ζ (T i l)) * V j l +
      onL io β (OpenSubgroupModule.lg p lam) * V j i - ((j : PS 1 CC) + 1) * V j i) (j : ℕ) (i i' : Fin R) :
    X 0 ^ j ∣ V j i * onL io β (shift p ζ (zA p (ρ 0 i'))) - V j i' * onL io β (shift p ζ (zA p (ρ 0 i))) := by
  obtain ⟨y, hy⟩ := hG h R 1 n act N U T δ ρ lam H ζ hζ
  simp only [JZ_range_iff_mem, theta_add_smul_sub_eq_correctedConnection] at hy
  let π := leafRestrictionRingHom io β
  have hE : ∀ g, π (LogarithmicVectorField p N g) = WeightedEulerOperator ![1, 0] (π g) := fun g => by
    rw [leafRestrictionRingHom_apply, leafRestrictionRingHom_apply, leafRestriction_discEuler io β N _ hN]
  have hD := fun v => map_correctedConnection (T := T.map (shift p ζ)) (la := OpenSubgroupModule.lg p lam) (d := boundaryAtTorsionPoint ζ δ) (y := y) π hE v
  refine X_pow_dvd_iff.mpr fun I hI => ?_
  obtain ⟨q, v, w, hw, hg, he⟩ := hy I.degree
  have hπ := fun x => map_mem_spanSupIdealColumns π (ρ := fun l => vectorAtPoint p ζ (ρ l)) (J := seriesOrderGeIdeal₂ p h (I.degree + 1))
    (J' := k1_J 1 CC (I.degree + 1)) (fun g hg => by
      rw [leafRestrictionRingHom_apply]
      exact leafRestriction_mem_vanishingIdeal io β fun I' hI' => hg I' (by rwa [multiIndexTotalDegree_eq_degree₅])) (v := x)
  obtain ⟨g, hg⟩ := exists_wedge_sub_pow_mul_mem (E := WeightedEulerOperator ![1, 0]) (T := (T.map (shift p ζ)).map π) (la := π (OpenSubgroupModule.lg p lam))
    (d := fun r => π (boundaryAtTorsionPoint ζ δ r)) (y := fun r => π (y r)) (seriesEuler_add _) (seriesEuler_mul _) (s := X 0)
    (by simp [seriesEuler_X]) exists_Eu_eq_X_zero_mul
    (fun r => by
      have := congrArg π (sum_mul_boundaryAtTorsionPoint_eq_euler H hζ r)
      rw [hE, map_sum] at this
      rw [← this]
      simp only [map_mul, map_apply])
    (ρ := fun k r => π (vectorAtPoint p ζ (ρ k) r))
    (fun l => by
      obtain ⟨μ, hμ⟩ := exists_correctedConnection_cusp_eq_smul H hζ (OpenSubgroupModule.lg p lam) y l
      refine ⟨π μ, ?_⟩
      rw [← hD, hμ]
      funext r
      simp)
    (J := k1_J 1 CC (I.degree + 1)) (fun g hg => seriesEuler_mem_jetIdeal _ hg) (fun l r => π (v l r)) w hw
    (fun r => by
      obtain ⟨b, hb⟩ := hg (Pi.single r 1)
      refine ⟨fun l => π (b l), ?_⟩
      convert hπ _ hb using 1
      funext i
      simp [Finset.sum_apply, Pi.single_apply, apply_ite π])
    (fun l => by
      convert hπ _ (he l) using 1
      rw [← hD]
      funext i
      simp)
    V (fun r => π (vectorAtPoint p ζ (kos p δ r0 l0) r))
    (by simpa only [dotProduct, map_sum, map_mul, map_zero] using congrArg π (boundaryAtTorsionPoint_dotProduct_koszul hζ r0 l0))
    (fun i => by rw [h0, jz_eq_shift_zA, leafRestrictionRingHom_apply])
    (fun j i => by simp only [hV, map_apply, π, leafRestrictionRingHom_apply]) j i i'
  have h1 := hg I (Nat.lt_succ_self _)
  rw [map_sub, X_pow_dvd_iff.mp (Dvd.intro g rfl) I hI, sub_zero] at h1
  simpa only [jz_eq_shift_zA, π, leafRestrictionRingHom_apply] using h1

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.NoPoleWeightFiltration
