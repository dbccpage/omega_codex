import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Functoriality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.EquivariantMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrix

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
theorem sen_functoriality : Fun_Cut_atEveryPrime p := by
  intro h R h' R' act act' N N' U U' T T' hS hS' σ π J H hH hJ
  have hE := pshC_E N N' σ π (senMatrix_intertwine hS.1 hS'.1 hH fun τ hτ => (hJ τ hτ).1)
  rw [pushforward_eq_pshC] at hJ ⊢
  have hI : IntertwinesAlong₂ p act act' (MulAut.conj σ) π ((H ⊓ act.G) ⊓ act'.G.comap (MulAut.conj σ).toMonoidHom) :=
    ⟨(hH.inter act.G_open).inter (isOpen_comap_conj σ act'.G_open), fun τ hτ => ⟨hτ.1.2, hτ.2,
      vM_equivariant hS.1.2.1 hS'.1.2.1 (τ' := σ * τ * σ⁻¹) (hJ τ hτ.1.1).1⟩⟩
  exact ⟨hE, (equivariant_matrix_comm_sen hS hS' (isCj_mulAut_conj σ) hI hE 0 (J.map (zA p))
    (fun i j => AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator.map_mem_tateAlgebraEqualRadius p h' 0 (J i j)) fun τ hτ => fun_eq (τ := σ * τ * σ⁻¹) (hJ τ hτ.1.1).2).symm⟩

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
