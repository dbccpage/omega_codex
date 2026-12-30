import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.JetFunctionals.GroupLift

namespace AbsoluteGrothendieck.UniformWeights.LA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries
  Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] (M : Dat p) {ζ : Fin M.h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (k : ℕ)
include hζ

theorem exists_jet_eq_jet_shift (u : Fin M.R → padicComplexPowerSeries p M.h) : ∃ v : Fin M.R → padicComplexPowerSeries p M.h, (∀ r, v r ∈ openDiscConvergentSubring p M.h) ∧
    torsionPointJetMap M.R ζ k u = torsionPointJetMap M.R ζ k fun r => shift p ζ (v r) := by
  classical
  let G : Submodule ℂ_[p] (Fin M.R × multiIndexDegLe M.h k → ℂ_[p]) :=
    { carrier := {t | ∃ v : Fin M.R → padicComplexPowerSeries p M.h, (∀ r, v r ∈ openDiscConvergentSubring p M.h) ∧
        t = torsionPointJetMap M.R ζ k fun r => shift p ζ (v r)}
      add_mem' := by
        rintro _ _ ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
        refine ⟨fun r => v r + v' r, fun r => add_mem (hv r) (hv' r), ?_⟩
        rw [← map_add]
        exact congrArg _ (funext fun r => (shift_add_of_mem_openDisc hζ (hv r) (hv' r)).symm)
      zero_mem' := ⟨fun _ => C 0, fun _ => C_mem_openDiscConvergentSubring _, by
        have e : (fun _ : Fin M.R => shift p ζ (C 0 : padicComplexPowerSeries p M.h)) = 0 := funext fun _ => by
          rw [torsionShift_C₃, map_zero]; rfl
        rw [e, map_zero]⟩
      smul_mem' := by
        rintro c _ ⟨v, hv, rfl⟩
        refine ⟨fun r => C c * v r, fun r => mul_mem (C_mem_openDiscConvergentSubring _) (hv r), ?_⟩
        rw [← map_smul]
        exact congrArg _ (funext fun r => by
          rw [shift_mul_of_mem_openDisc hζ (C_mem_openDiscConvergentSubring _) (hv r), torsionShift_C₃, Pi.smul_apply, smul_eq_C_mul]) }
  show torsionPointJetMap M.R ζ k u ∈ G
  have e : u = ∑ r, u r • translatedVector hζ (Pi.single r 1) := funext fun s => by
    simp [translatedVector, Pi.single_apply, apply_ite (iwasawaShiftRingHom hζ)]
  rw [e, map_sum]
  exact sum_mem fun r _ => torsionPointJetMap_smul_translatedVector_mem hζ k G _ (fun a => ⟨fun s => zA p _, fun s => zA_mem_H _, rfl⟩) _

theorem jet_theta_congr {u v : Fin M.R → padicComplexPowerSeries p M.h} (e : torsionPointJetMap M.R ζ k u = torsionPointJetMap M.R ζ k v) :
    torsionPointJetMap M.R ζ k (senOperatorLinearMap₂ M.N (M.T.map (shift p ζ)) u) = torsionPointJetMap M.R ζ k (senOperatorLinearMap₂ M.N (M.T.map (shift p ζ)) v) := by
  rw [← sub_eq_zero, ← map_sub] at e
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  have h := (torsionPointJetMap_eq_zero_iff hζ k).1 e
  refine (torsionPointJetMap_eq_zero_iff hζ k).2 fun r => ?_
  exact add_mem (matrixDerivation_mem_seriesOrderGeIdeal M.N (h r)) (sum_mem fun l (_ : l ∈ Finset.univ) => Ideal.mul_mem_left _ _ (h l))

theorem jet_theta_sub_smul_mem (hS : Sen p M.act M.N M.U M.T) : ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧
    K ≤ M.act.G ∧ ∃ W : padicInertiaSubgroup p → Module.End ℂ_[p] (Fin M.R × multiIndexDegLe M.h k → ℂ_[p]),
    (∀ σ ∈ K, ∀ x, W σ (σ • torsionPointJetMap M.R ζ k (translatedVector hζ x)) = torsionPointJetMap M.R ζ k (translatedVector hζ (auxiliaryActionDatum p M.act M.U σ x))) ∧
    (∀ σ ∈ K, ∀ y ∈ relationJets M ζ k, W σ (σ • y) ∈ relationJets M ζ k) ∧
    ∀ (Q : Submodule ℂ_[p] (Fin M.R × multiIndexDegLe M.h k → ℂ_[p])) (K' : Subgroup (padicInertiaSubgroup p)),
      IsOpen (K' : Set (padicInertiaSubgroup p)) → K' ≤ K → (∀ σ ∈ K', ∀ y ∈ Q, W σ (σ • y) ∈ Q) →
      (∀ u, torsionPointJetMap M.R ζ k u ∈ Q → torsionPointJetMap M.R ζ k (senOperatorLinearMap₂ M.N (M.T.map (shift p ζ)) u) ∈ Q) ∧
      ∀ (u : Fin M.R → padicComplexPowerSeries p M.h) (w : ℤ),
        (∀ σ ∈ K', W σ (σ • torsionPointJetMap M.R ζ k u) - chi p (σ : padicAbsGaloisGroup p) ^ w • torsionPointJetMap M.R ζ k u ∈ Q) →
        torsionPointJetMap M.R ζ k (senOperatorLinearMap₂ M.N (M.T.map (shift p ζ)) u) - (w : ℂ_[p]) • torsionPointJetMap M.R ζ k u ∈ Q := by
  obtain ⟨n, hn⟩ := id hζ
  have hz : ∀ i, (1 + (ζ i - 1)) ^ p ^ n = 1 := fun i => by rw [add_sub_cancel, hn]
  obtain ⟨m, hzm⟩ := Sen.tor_rad hz
  obtain ⟨K, hK, hKG, hlev⟩ := Sen.exists_open_subgroup_congruenceLevel hS.1 (n + 1)
  obtain ⟨W, hW⟩ : ∃ W : padicInertiaSubgroup p → Module.End ℂ_[p] (Fin M.R × multiIndexDegLe M.h k → ℂ_[p]), ∀ σ ∈ K, ∀ v,
      Sen.jetLinearMap M.R hzm k (Sen.actionConvergent M.act M.U m σ v) = W σ (σ • Sen.jetLinearMap M.R hzm k v) :=
    ⟨_, fun σ hσ v => Sen.jetL_act hzm k hz (hlev σ hσ) v⟩
  have hH : ∀ v : Fin M.R → padicComplexPowerSeries p M.h, (∀ r, v r ∈ openDiscConvergentSubring p M.h) → v ∈ Sen.convergentVectors p M.h M.R (torsionPointRadius p m) :=
    fun v hv r => hv r _ (rho_mem_admissibleNormRadii₂ m)
  have hJ : ∀ v, Sen.jetLinearMap M.R hzm k v = torsionPointJetMap M.R ζ k fun r => shift p ζ (v.1 r) :=
    fun v => (torsionPointJetMap_shift hζ k v.1).symm
  have h1 : ∀ σ ∈ K, ∀ x,
      W σ (σ • torsionPointJetMap M.R ζ k (translatedVector hζ x)) = torsionPointJetMap M.R ζ k (translatedVector hζ (auxiliaryActionDatum p M.act M.U σ x)) := fun σ hσ x => by
    have := hW σ hσ ⟨fun r => zA p (x r), hH _ fun r => zA_mem_H _⟩
    rw [hJ, hJ] at this
    simp only [Sen.actionConvergent, Sec.act_baseChange_vector] at this
    exact this.symm
  have h2 : ∀ σ ∈ K, ∀ y ∈ relationJets M ζ k, W σ (σ • y) ∈ relationJets M ζ k := by
    rintro σ hσ _ ⟨x, hx, rfl⟩
    let G : Submodule ℂ_[p] (Fin M.R × multiIndexDegLe M.h k → ℂ_[p]) :=
      { carrier := {y | W σ (σ • y) ∈ relationJets M ζ k}
        add_mem' := fun {a b} ha hb => by
          show W σ (σ • (a + b)) ∈ relationJets M ζ k
          rw [inertia_smul_add_pi, map_add]; exact add_mem ha hb
        zero_mem' := by
          show W σ (σ • (0 : Fin M.R × multiIndexDegLe M.h k → ℂ_[p])) ∈ relationJets M ζ k
          rw [inertia_smul_zero_pi, map_zero]; exact zero_mem _
        smul_mem' := fun c a ha => by
          show W σ (σ • (c • a)) ∈ relationJets M ζ k
          rw [inertia_smul_smul_pi, map_smul]; exact Submodule.smul_mem _ _ ha }
    obtain ⟨c, hc⟩ := (mem_relationSpanModOrder_iff M ζ _).1 hx
    have h0 : torsionPointJetMap M.R ζ k (x - ∑ l, c l • translatedVector hζ (M.ρ l)) = 0 := (torsionPointJetMap_eq_zero_iff hζ k).2 fun r => by
      simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, translatedVector, shZ_apply] using hc r
    rw [map_sub, sub_eq_zero, map_sum] at h0
    show _ ∈ G
    rw [h0]
    refine sum_mem fun l _ => torsionPointJetMap_smul_translatedVector_mem hζ k G _ (fun a => ?_) _
    show W σ _ ∈ relationJets M ζ k
    obtain ⟨e, he⟩ := M.ρ_act σ (hKG hσ) l
    rw [h1 σ hσ, torsionPointJetMap_mem_relationJets_iff M hζ, OpenGroupFoxCalculus.omv_smul_semilinear, he]
    exact translatedVector_mem_relationSpanModOrder M hζ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)))
  refine ⟨K, hK, hKG, W, h1, h2, fun Q K' hK' hle hQ => ?_⟩
  have h3 := Sen.jet_eigenvector_mod_subspace hS m (Sen.jetLinearMap M.R hzm k) (Sen.jetL_bd hzm k) Q hK'
    (fun σ hσ v hv => by rw [hW σ (hle hσ)]; exact hQ σ hσ _ hv)
  have h4 : ∀ u : Fin M.R → padicComplexPowerSeries p M.h, ∃ v, Sen.jetLinearMap M.R hzm k v = torsionPointJetMap M.R ζ k u ∧
      Sen.jetLinearMap M.R hzm k (Sen.senOperatorConvergent hS m v) = torsionPointJetMap M.R ζ k (senOperatorLinearMap₂ M.N (M.T.map (shift p ζ)) u) := fun u => by
    obtain ⟨v, hv, e⟩ := exists_jet_eq_jet_shift M hζ k u
    refine ⟨⟨v, hH v hv⟩, by rw [hJ, e], ?_⟩
    rw [hJ, jet_theta_congr M hζ k e]
    exact congrArg _ (funext fun r => shift_senOperator M hζ hv r)
  refine ⟨fun u hu => ?_, fun u w hσ => ?_⟩
  · obtain ⟨v, e1, e2⟩ := h4 u
    rw [← e2]; exact h3.1 v (e1 ▸ hu)
  · obtain ⟨v, e1, e2⟩ := h4 u
    rw [← e2, ← e1]
    exact h3.2 v w K' hK' fun σ hs => by rw [hW σ (hle hs), e1]; exact hσ σ hs

end
end AbsoluteGrothendieck.UniformWeights.LA
