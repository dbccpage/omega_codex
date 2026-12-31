import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.EquivariantMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.TrivialModule

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pushforward_eq_pshC {h h' : ℕ} (σ : padicAbsGaloisGroup p) (π : Fin h → Fin h' → ℤ_[p]) : AbsoluteGrothendieck.OpenSubgroupModule.psh p σ π = twistedSubstitutionCp p σ π := rfl

theorem vM_equivariant {h h' : ℕ} {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'} {π : Fin h → Fin h' → ℤ_[p]}
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hint' : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h'), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act' σ a i‖ ≤ 1) {τ τ' : padicInertiaSubgroup p}
    (hI : ∀ i, ∑ j, openActionMatrixEntry p act τ i j • π j = acZ p act' τ' (π i)) (a : padicRationalSpace p h) :
    act' τ' (vM p π a) = vM p π (act τ a) := by
  funext l
  have key : ∀ i, ∑ j, act τ (Pi.single i 1) j * ((π j l : ℤ_[p]) : ℚ_[p]) =
      ∑ k, ((π i k : ℤ_[p]) : ℚ_[p]) * act' τ' (Pi.single k 1) l := fun i => by
    have := congrArg (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (congrFun (hI i) l)
    simp only [acZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, coe_openActionMatrixEntry act hint,
      coe_openActionMatrixEntry act' hint'] at this
    exact this
  rw [OpenGroupFoxCalculus.linearEquiv_apply_eq_sum_single₃]
  simp only [vM]
  simp_rw [OpenGroupFoxCalculus.linearEquiv_apply_eq_sum_single₃ (act τ) a, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, key]

theorem fun_eq {h R h' R' : ℕ} {act' : OpenInertiaAction p h'} {A : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p h')} {s : padicAbsGaloisGroup p} {π : Fin h → Fin h' → ℤ_[p]}
    {J : Matrix (Fin R') (Fin R) (padicIntMvPowerSeries p h')} {τ : padicInertiaSubgroup p}
    (h1 : J.map (zA p) * (A.map (zA p)).map (twistedSubstitutionCp p s π) = (U' τ * J.map (openActionSubst p act' τ)).map (zA p)) :
    J.map (zA p) * (A.map (AbsoluteGrothendieck.SenSplittingMarkedGroup.psh p π)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
      cocycleOverPadicComplex p U' τ * (J.map (zA p)).map (semilinearSeriesAction₂ p act' τ) := by
  rw [Matrix.map_mul] at h1
  have e1 : (A.map (AbsoluteGrothendieck.SenSplittingMarkedGroup.psh p π)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
      (A.map (zA p)).map (twistedSubstitutionCp p s π) := Matrix.ext fun i j => (semilinear_pushforward_map_iota s π (A i j)).symm
  have e2 : (J.map (openActionSubst p act' τ)).map (zA p) = (J.map (zA p)).map (semilinearSeriesAction₂ p act' τ) :=
    Matrix.ext fun i j => AbsoluteGrothendieck.W71.Ch.map_substAction_eq_inertiaAction_map act' τ (J i j)
  rw [e2] at h1
  rw [e1, h1]
  rfl

variable (p) in
theorem sen_functoriality : Fun_Cut p := by
  intro h R h' R' act act' N N' U U' T T' hS hS' σ π J H hH hJ
  have hE := pshC_E N N' σ π (senMatrix_intertwine hS.1 hS'.1 hH fun τ hτ => (hJ τ hτ).1)
  rw [pushforward_eq_pshC] at hJ ⊢
  have hI : IntertwinesAlong₂ p act act' (MulAut.conj σ) π ((H ⊓ act.G) ⊓ act'.G.comap (MulAut.conj σ).toMonoidHom) :=
    ⟨(hH.inter act.G_open).inter (isOpen_comap_conj σ act'.G_open), fun τ hτ => ⟨hτ.1.2, hτ.2,
      vM_equivariant hS.1.2.1 hS'.1.2.1 (τ' := σ * τ * σ⁻¹) (hJ τ hτ.1.1).1⟩⟩
  exact ⟨hE, (equivariant_matrix_comm_sen hS hS' (isCj_mulAut_conj σ) hI hE 0 (J.map (zA p))
    (fun i j => AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator.map_mem_tateAlgebraEqualRadius p h' 0 (J i j)) fun τ hτ => fun_eq (τ := σ * τ * σ⁻¹) (hJ τ hτ.1.1).2).symm⟩

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sen
