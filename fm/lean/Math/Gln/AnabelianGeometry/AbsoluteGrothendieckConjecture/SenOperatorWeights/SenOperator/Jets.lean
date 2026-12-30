import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.JetsAtOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixCongruence

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem jet_eigenvector_mod_subspace (hS : Sen p act N U T) (k : ℕ) {ι : Type} [Fintype ι]
    (π : convergentVectors p h R (torsionPointRadius p k) →ₗ[ℂ_[p]] ι → ℂ_[p]) {B : ℝ}
    (hbd : ∀ v, ‖π v‖ ≤ B * vectorGaussNorm (torsionPointRadius p k) v.1) (Q : Submodule ℂ_[p] (ι → ℂ_[p]))
    {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    (hact : ∀ σ ∈ K, ∀ v, π v ∈ Q → π (actionConvergent act U k σ v) ∈ Q) :
    (∀ v, π v ∈ Q → π (senOperatorConvergent hS k v) ∈ Q) ∧
    ∀ (v : convergentVectors p h R (torsionPointRadius p k)) (w : ℤ) (K' : Subgroup (padicInertiaSubgroup p)), IsOpen (K' : Set (padicInertiaSubgroup p)) →
      (∀ σ ∈ K', π (actionConvergent act U k σ v) - chi p (σ : padicAbsGaloisGroup p) ^ w • π v ∈ Q) →
      π (senOperatorConvergent hS k v) - (w : ℂ_[p]) • π v ∈ Q := by
  let L := (Module.finBasis ℂ_[p] ((ι → ℂ_[p]) ⧸ Q)).equivFun.toLinearMap.comp Q.mkQ
  have hL : ∀ y, L y = 0 ↔ y ∈ Q := fun y => by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  obtain ⟨⟨Th, hTh⟩, h2⟩ := jet_gen hS k (L.comp π) (B := ‖LinearMap.toContinuousLinearMap L‖ * B)
    (fun v => ((LinearMap.toContinuousLinearMap L).le_opNorm (π v)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd v) (norm_nonneg _))) hK
    (fun σ hσ v hv => (hL _).2 (hact σ hσ v ((hL _).1 hv)))
  refine ⟨fun v hv => (hL _).1 ((hTh v).trans ?_), fun v w K' hK' hσ => (hL _).1 ?_⟩
  · rw [LinearMap.comp_apply, (hL _).2 hv, map_zero]
  · rw [map_sub, map_smul, sub_eq_zero]
    refine h2 v w K' hK' fun σ hs => ?_
    have := (hL _).2 (hσ σ hs)
    rwa [map_sub, map_smul, sub_eq_zero] at this

theorem exists_open_subgroup_congruenceLevel (hL : Lat p act N) (n : ℕ) : ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ act.G ∧
    ∀ σ ∈ K, σ ∈ inertiaCongruenceLevelSet p act n := by
  obtain ⟨S, hS, hSo, h1⟩ := eventually_nhds_iff.1 (eventually_dvd_openActionMatrixEntry_sub_one act hL.2.1 (continuous_lattice_action hL) n)
  obtain ⟨H, hH, hle, hHS⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.exists_openSubgroup_inertia_subset p act.G_open (Subtype.val ⁻¹' S)
    (hSo.preimage continuous_subtype_val) h1
  refine ⟨H ⊓ AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n, hH.inter (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n), inf_le_left.trans hle,
    fun σ hσ => ⟨hσ.2, fun i j => ?_⟩⟩
  have := hS σ (hHS ⟨σ, hle hσ.1⟩ hσ.1) i j
  rwa [Matrix.one_apply] at this

theorem tor_rad {n : ℕ} {z : Fin h → ℂ_[p]} (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) :
    ∃ m, ∀ i, ‖z i‖ ≤ torsionPointRadius p m :=
  (Filter.eventually_all.2 fun i => (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tendsto_cyclotomicRadius_one p).eventually
    (eventually_ge_nhds (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.sub_root_norm n z hz i))).exists

def jetLinearMap (R : ℕ) {m : ℕ} {z : Fin h → ℂ_[p]} (hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p m) (k : ℕ) :
    convergentVectors p h R (torsionPointRadius p m) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) where
  toFun v := jetCoeffsAt z k v.1
  map_add' v v' := funext fun jK => taylorCoeffAt_add (radius_pos_and_lt_one m).1 hzm (v.2 _) (v'.2 _) _
  map_smul' a v := by
    rw [Submodule.coe_smul, smul_vector_eq_C_mul]
    exact funext fun jK => taylorCoeffAt_C_mul a _ _

variable {m : ℕ} {z : Fin h → ℂ_[p]} (hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p m) (k : ℕ)

theorem jetL_bd (v : convergentVectors p h R (torsionPointRadius p m)) :
    ‖jetLinearMap R hzm k v‖ ≤ 1 / torsionPointRadius p m ^ k * vectorGaussNorm (torsionPointRadius p m) v.1 := by
  obtain ⟨hr0, hr1⟩ := radius_pos_and_lt_one (p := p) m
  have h0 := vectorGaussNorm_nonneg₂ (r := torsionPointRadius p m) v.1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun jK => ?_
  refine (norm_taylorCoeffAt_le hr0 hzm (v.2 jK.1) jK.2.1).trans ?_
  rw [one_div_mul_eq_div]
  exact div_le_div₀ h0 (polyradiusGaussNorm_le_vectorGaussNorm₂ _ _) (pow_pos hr0 _)
    (pow_le_pow_of_le_one hr0.le hr1.le (mem_multiIndicesDegreeLe_iff.1 jK.2.2))

theorem jetL_act {n : ℕ} (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) {σ : padicInertiaSubgroup p}
    (hσ : σ ∈ inertiaCongruenceLevelSet p act (n + 1)) (v : convergentVectors p h R (torsionPointRadius p m)) :
    jetLinearMap R hzm k (actionConvergent act U m σ v) =
      twistedActionJetMap (cocycleOverPadicComplex p U σ) z (translatedActionSeries p act σ z) fun j => σ • jetLinearMap R hzm k v j :=
  (jet_a_jet_act act U (Nat.le_add_left 1 n) z (fun i => by rw [pow_succ, pow_mul, hz i, one_pow])
    (radius_pos_and_lt_one m).1 (radius_pos_and_lt_one m).2 hzm σ hσ k v.2).2

theorem jet_tor (hS : Sen p act N U T) {n : ℕ} (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) :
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
end AbsoluteGrothendieck.OpenSubgroupModule.Sen
