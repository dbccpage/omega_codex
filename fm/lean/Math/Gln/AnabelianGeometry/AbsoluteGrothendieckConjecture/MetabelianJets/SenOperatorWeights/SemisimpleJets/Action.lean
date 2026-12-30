import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.RelationJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.TorsionPointJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.PrimitiveRow
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem inertia_smul_smul_pi {ι : Type} (σ : padicInertiaSubgroup p) (c : ℂ_[p]) (y : ι → ℂ_[p]) : σ • (c • y) = (σ • c) • (σ • y) :=
  funext fun i => smul_mul' σ c (y i)

theorem inertia_smul_add_pi {ι : Type} (σ : padicInertiaSubgroup p) (x y : ι → ℂ_[p]) : σ • (x + y) = σ • x + σ • y := smul_add σ x y
theorem inertia_smul_zero_pi {ι : Type} (σ : padicInertiaSubgroup p) : σ • (0 : ι → ℂ_[p]) = 0 := smul_zero σ
theorem inertia_smul_sum_pi {ι κ : Type} [Fintype κ] (σ : padicInertiaSubgroup p) (x : κ → ι → ℂ_[p]) : σ • ∑ q, x q = ∑ q, σ • x q :=
  Finset.smul_sum
theorem inertia_smul_add_padicComplex₃ (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y := smul_add σ x y
theorem inertia_smul_mul_padicComplex₂ (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y := smul_mul' σ x y
theorem inertia_smul_zero_padicComplex₂ (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 := smul_zero σ
theorem inertia_inv_smul_smul_padicComplex₂ (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ⁻¹ • σ • x = x := inv_smul_smul σ x

variable (M : Dat p) {ζ : Fin M.h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (k : ℕ)

def relationJets (ζ : Fin M.h → ℂ_[p]) (k : ℕ) : Submodule ℂ_[p] (Fin M.R × multiIndexDegLe M.h k → ℂ_[p]) :=
  (relationSpanModOrder p M ζ (k + 1)).map (torsionPointJetMap M.R ζ k)

include hζ
theorem torsionPointJetMap_mem_relationJets_iff {x : Fin M.R → padicComplexPowerSeries p M.h} : torsionPointJetMap M.R ζ k x ∈ relationJets M ζ k ↔ x ∈ relationSpanModOrder p M ζ (k + 1) := by
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  have h0 : torsionPointJetMap M.R ζ k (x - y) = 0 := by rw [map_sub, e, sub_self]
  have h1 : x - y ∈ relationSpanModOrder p M ζ (k + 1) :=
    (mem_relationSpanModOrder_iff M ζ _).2 ⟨0, fun r => by simpa using (torsionPointJetMap_eq_zero_iff hζ k).1 h0 r⟩
  simpa using add_mem h1 hy

theorem translatedVector_mem_relationSpanModOrder (j : ℕ) {x : Fin M.R → padicIntMvPowerSeries p M.h} (hx : x ∈ Submodule.span (padicIntMvPowerSeries p M.h) (Set.range M.ρ)) :
    translatedVector hζ x ∈ relationSpanModOrder p M ζ j := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  refine (mem_relationSpanModOrder_iff M ζ _).2 ⟨fun l => iwasawaShiftRingHom hζ (c l), fun r => ?_⟩
  simp only [translatedVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, ← shZ_apply hζ, sub_self,
    zero_mem]

theorem senOperatorAt_sub_smul_mem_of_weight (hS : Sen p M.act M.N M.U M.T) : ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧
    K ≤ M.act.G ∧ ∃ W : padicInertiaSubgroup p → Module.End ℂ_[p] (Fin M.R × multiIndexDegLe M.h k → ℂ_[p]),
    (∀ σ ∈ K, ∀ x, W σ (σ • torsionPointJetMap M.R ζ k (translatedVector hζ x)) = torsionPointJetMap M.R ζ k (translatedVector hζ (auxiliaryActionDatum p M.act M.U σ x))) ∧
    (∀ σ ∈ K, ∀ y ∈ relationJets M ζ k, W σ (σ • y) ∈ relationJets M ζ k) ∧
    ∀ (n : ℕ) (c : Fin n → ℂ_[p]) (x : Fin n → Fin M.R → padicIntMvPowerSeries p M.h) (w : ℤ) (u : Fin M.R → padicComplexPowerSeries p M.h)
      (K' : Subgroup (padicInertiaSubgroup p)), IsOpen (K' : Set (padicInertiaSubgroup p)) → K' ≤ K → u = ∑ q, c q • translatedVector hζ (x q) →
      (∀ σ ∈ K', W σ (σ • torsionPointJetMap M.R ζ k u) - chi p (σ : padicAbsGaloisGroup p) ^ w • torsionPointJetMap M.R ζ k u ∈ relationJets M ζ k) →
      senOperatorAt p M ζ u - (w : padicComplexPowerSeries p M.h) • u ∈ relationSpanModOrder p M ζ (k + 1) := by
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
  refine ⟨K, hK, hKG, W, h1, h2, fun n c x w u K' hK' hle hu hσ => ?_⟩
  have hv : ∀ r, ∑ q, C (c q) * zA p (x q r) ∈ openDiscConvergentSubring p M.h :=
    fun r => sum_mem fun q _ => mul_mem (C_mem_openDiscConvergentSubring _) (zA_mem_H _)
  have hs : (fun r => shift p ζ (∑ q, C (c q) * zA p (x q r))) = u := funext fun r => by
    rw [hu, shift_sum_of_mem_openDisc hζ _ fun q => mul_mem (C_mem_openDiscConvergentSubring _) (zA_mem_H _), Finset.sum_apply]
    exact Finset.sum_congr rfl fun q _ => by
      rw [shift_mul_of_mem_openDisc hζ (C_mem_openDiscConvergentSubring _) (zA_mem_H _), torsionShift_C₃, Pi.smul_apply, smul_eq_C_mul]; rfl
  have h3 := (Sen.jet_eigenvector_mod_subspace hS m (Sen.jetLinearMap M.R hzm k) (Sen.jetL_bd hzm k) (relationJets M ζ k) hK
    (fun σ hσ v hv => by rw [hW σ hσ]; exact h2 σ hσ _ hv)).2 ⟨_, hH _ hv⟩ w K' hK' (fun σ hs' => by
      rw [hW σ (hle hs'), hJ]
      simp only [hs]
      exact hσ σ hs')
  rw [hJ, hJ] at h3
  have h4 : (fun r => shift p ζ (SenOperatorOnVectors p M.N M.T (fun r => ∑ q, C (c q) * zA p (x q r)) r)) = senOperatorAt p M ζ u :=
    funext fun r => by rw [shift_senOperator M hζ hv, hs]; rfl
  rw [← torsionPointJetMap_mem_relationJets_iff M hζ, Int.cast_smul_eq_zsmul, ← Int.cast_smul_eq_zsmul ℂ_[p], map_sub, map_smul, ← h4]
  simp only [hs] at h3
  exact h3

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
