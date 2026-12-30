import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.GroupEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetLemma

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem exists_open_subgroup_congruenceLevel (hL : IsHodgeTateLatticeWithSenMatrixAtEveryPrime p act N) (n : ℕ) : ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ act.G ∧
    ∀ σ ∈ K, σ ∈ inertiaCongruenceLevelSet p act n := by
  obtain ⟨S, hS, hSo, h1⟩ := eventually_nhds_iff.1 (eventually_dvd_openActionMatrixEntry_sub_one act hL.2.1 (continuous_lattice_action hL) n)
  obtain ⟨H, hH, hle, hHS⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.exists_openSubgroup_inertia_subset p act.G_open (Subtype.val ⁻¹' S)
    (hSo.preimage continuous_subtype_val) h1
  refine ⟨H ⊓ AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroupAtEveryPrime p n, hH.inter (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n), inf_le_left.trans hle,
    fun σ hσ => ⟨hσ.2, fun i j => ?_⟩⟩
  have := hS σ (hHS ⟨σ, hle hσ.1⟩ hσ.1) i j
  rwa [Matrix.one_apply] at this
variable {m : ℕ} {z : Fin h → ℂ_[p]} (hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p m) (k : ℕ)

theorem jet_tor (hS : SenAtEveryPrime p act N U T) {n : ℕ} (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) :
    (∃ Th : (Fin R × multiIndexDegLe h k → ℂ_[p]) →ₗ[ℂ_[p]] Fin R × multiIndexDegLe h k → ℂ_[p],
      ∀ v, jetLinearMap R hzm k (senOperatorConvergent hS m v) = Th (jetLinearMap R hzm k v)) ∧
    ∀ (v : convergentVectors p h R (torsionPointRadius p m)) (w : ℤ) (K : Subgroup (padicInertiaSubgroup p)), IsOpen (K : Set (padicInertiaSubgroup p)) →
      (∀ σ ∈ K, jetCoeffsAt z k (semilinearVectorAction₂ p act U σ v) = chi p (σ : padicAbsGaloisGroup p) ^ w • jetCoeffsAt z k v.1) →
      jetCoeffsAt z k (SenOperatorOnVectors p N T v) = (w : ℂ_[p]) • jetCoeffsAt z k v.1 := by
  obtain ⟨K, hK, -, hlev⟩ := exists_open_subgroup_congruenceLevel hS.1 (n + 1)
  refine jet_gen hS m (jetLinearMap R hzm k) (jetL_bd hzm k) hK fun σ hσ v hv => ?_
  rw [jetL_act hzm k hz (hlev σ hσ), hv]
  have e : (fun j => σ • (0 : Fin R × multiIndexDegLe h k → ℂ_[p]) j) = 0 := funext fun j => smul_zero (σ : padicInertiaSubgroup p)
  rw [e, map_zero]

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
