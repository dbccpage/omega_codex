import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.SenOperatorInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.EigensectionCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Ex PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem equivariant_map_commutes_Th {CC : Type} [NontriviallyNormedField CC] {R r : ℕ} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {T' : Matrix (Fin r) (Fin r) (PowerSeries CC)} {Φ : Matrix (Fin r) (Fin R) (PowerSeries CC)}
    (hT : Φ.map (fun f => X * derivative (R := CC) f) + T' * Φ = Φ * T) (v : Fin R → PowerSeries CC) :
    Φ *ᵥ ThetaConnection T v = ThetaConnection T' (Φ *ᵥ v) := by
  funext i
  have h2 : ThetaConnection T v = (fun r => X * derivative (R := CC) (v r)) + T *ᵥ v := rfl
  rw [h2, mulVec_add, mulVec_mulVec, ← hT, add_mulVec]
  simp only [ThetaConnection, mulVec_mulVec, Pi.add_apply]
  rw [← add_assoc]
  congr 1
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    Matrix.map_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem equivariant_map_horizontal (hO : RestrictionToSigmaRingHom p) (hp : 3 ≤ p) {d e R r : ℕ} {act act' : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    (hHT : openActionHodgeTateData p d e act' c up) (ha : ∀ τ ∈ act'.G, τ ∈ act.G ∧ act' τ = act τ)
    {U' : padicInertiaSubgroup p → Matrix (Fin r) (Fin r) (padicIntMvPowerSeries p (d + 1 + e))} (hU : IsContinuousMatrixCocycle p act' U')
    (Φ : Matrix (Fin r) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (hΦ : ∀ σ ∈ act'.G, Φ * U σ = U' σ * Φ.map (openActionSubst p act' σ))
    (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) :
    ∃ T' : Matrix (Fin r) (Fin r) (PowerSeries CC), ∀ w,
      Φ.map (onZ io (beta p io t c)) *ᵥ ThetaConnection (T.map (onS io (beta p io t c))) w =
        ThetaConnection T' (Φ.map (onZ io (beta p io t c)) *ᵥ w) := by
  obtain ⟨⟨j, hj, -⟩, -, -, hE0⟩ := hO d e c up CC io t
  obtain ⟨T', -, -, H1', n1', c1', hS'⟩ := CurveHodgeTateWeights.senMatrixExists_holds₂ p hp d e r act' c up U' hHT hU
  obtain ⟨H0, H1, n1, c1, -, hS⟩ := hB.2
  obtain ⟨th', u', hL⟩ := hS'.2.2.2.2.1
  have hta : ∀ (f : padicIntMvPowerSeries p (d + 1 + e)), ∀ r ∈ admissibleNormRadii ℂ_[p] p,
      MvPowerSeries.map (GaussFieldAbelConverse.zc p) f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun f r hr => by
    rw [← rankOneBaseCp_iota_eq_zc]
    exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 hr.2.1 _
  have hCj : IsConjugationBy p 1 (MulEquiv.refl (padicInertiaSubgroup p)) := fun τ => by simp
  have hItw : IntertwinesAlong₂ p act act' (MulEquiv.refl (padicInertiaSubgroup p)) (identityLatticeMap p (d + 1 + e)) act'.G :=
    ⟨act'.G_open, fun τ hτ => ⟨(ha τ hτ).1, hτ, fun a => by
      simp only [MulEquiv.refl_apply, vM_identityLatticeMap, (ha τ hτ).2]⟩⟩
  have hT := senCommutesTwistedEquivariantMap_holds p hp d e d e act act' c up c up hB.1 hHT 1 (MulEquiv.refl _) (identityLatticeMap p (d + 1 + e))
    act'.G hCj hItw R r H0 H1 act'.G H1' U U' T T' n1 n1' c1 c1' hS hS' 0
    (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) (fun i k => hta _ _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ 0)) (fun σ hσ => by
      have h3 := congrArg (fun A => A.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) (hΦ σ hσ)
      simp only [Matrix.map_mul] at h3
      rw [show (U σ).map (psh p (identityLatticeMap p (d + 1 + e))) = U σ from Matrix.ext fun _ _ => psh_identityLatticeMap _,
        MulEquiv.refl_apply, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, h3]
      congr 1
      exact Matrix.ext fun i k => map_substAction_eq_inertiaAction_map act' σ _) th' u' hL
  rw [show T.map (twistedSubstitutionCp p 1 (identityLatticeMap p (d + 1 + e))) = T from Matrix.ext fun _ _ => pshC_one_identityLatticeMap _] at hT
  refine ⟨T'.map j, equivariant_map_commutes_Th ?_⟩
  have h1 := congrArg (fun A => A.map j) hT
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add j)] at h1
  rw [show T.map (onS io (beta p io t c)) = T.map j from Matrix.ext fun _ _ => (hj _).symm,
    show Φ.map (onZ io (beta p io t c)) = (Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))).map j from
      Matrix.ext fun _ _ => (hj _).symm]
  refine Eq.trans ?_ h1
  congr 1
  exact Matrix.ext fun i k => ((hj _).trans (((hE0 act th' u' hB.1 hL).2.2 _).trans (by rw [← hj]; rfl))).symm

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
