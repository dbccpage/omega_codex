import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.SenOperatorInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.CosetStabiliser

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ab_reps {G : Type} [Group G] (W : Subgroup G) [Finite (G ⧸ W)] :
    ∃ (f : ℕ) (q : Fin f → G), ∀ y, ∃! k, y * (q k)⁻¹ ∈ W := by
  obtain ⟨f, ⟨E⟩⟩ := Finite.exists_equiv_fin (G ⧸ W)
  refine ⟨f, fun k => (E.symm k).out⁻¹, fun y => ?_⟩
  have key : ∀ k, y * ((E.symm k).out⁻¹)⁻¹ ∈ W ↔ k = E (QuotientGroup.mk y⁻¹) := fun k => by
    rw [inv_inv, ← E.symm_apply_eq, eq_comm, ← QuotientGroup.out_eq' (E.symm k), QuotientGroup.eq, inv_inv,
      QuotientGroup.out_eq']
  exact ⟨_, (key _).2 rfl, fun k hk => (key k).1 hk⟩

theorem ab_pairt (X : SurfaceGroupLiftData p) {V : Subgroup X.F} {h : ℕ} {act : OpenInertiaAction p h} {ab : X.F → Fin h → ℤ_[p]}
    (hP : Pair p X.ρ V act ab) : Pair p X.ρt (V.comap X.pr) act fun y => ab (X.pr y) := by
  have he := X.lift.2.2.2.2.2.2.2.1
  refine ⟨hP.1, fun σ hσ u => ?_, fun i => ⟨((hP.2.2.1 i).1).comp X.lift.2.2.1.continuousOn fun y hy => hy,
    fun x hx y hy => ?_⟩, fun a => ?_, fun σ hσ v hv i => ?_⟩
  · rw [Subgroup.mem_comap, Subgroup.mem_comap, he]
    exact hP.2.1 σ hσ _
  · simp only [map_mul]
    exact (hP.2.2.1 i).2 _ hx _ hy
  · obtain ⟨v, hv, e⟩ := hP.2.2.2.1 a
    obtain ⟨y, rfl⟩ := X.lift.2.2.2.1 v
    exact ⟨y, hv, e⟩
  · simp only [he]
    exact hP.2.2.2.2 σ hσ _ hv i

section
variable {h R : ℕ} {act : OpenInertiaAction p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]}

theorem ab_twistedDualAction {σ : padicInertiaSubgroup p} (hc : ∀ j, ∑ i, U σ i j * (th p (δ i) - 1) = openActionSubst p act σ (th p (δ j) - 1))
    (x : Fin R → padicIntMvPowerSeries p h) : dZ p δ (auxiliaryActionDatum p act U σ x) = openActionSubst p act σ (dZ p δ x) := by
  have e : openActionSubst p act σ (dZ p δ x) = ∑ j, openActionSubst p act σ (x j) * openActionSubst p act σ (th p (δ j) - 1) := by
    rw [dZ, OpenGroupFoxCalculus.openActionSubst_eq_galoisSubstRingHom, map_sum]
    simp only [map_mul]
  rw [e]
  simp only [← hc, dZ, auxiliaryActionDatum, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ab_psh_id (f : padicComplexPowerSeries p h) : psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (W71.Ex.identityLatticeMap p h) f = f :=
  W71.Ex.pshC_one_identityLatticeMap f

theorem sum_senMatrix_mul_groupElem_sub_one (hF : Fun_Cut p) {N : Matrix (Fin h) (Fin h) ℂ_[p]} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
    (hS : Sen p act N U T) (h1 : Sen p act N (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) 0)
    (hc : ∀ σ ∈ act.G, ∀ j, ∑ i, U σ i j * (th p (δ i) - 1) = openActionSubst p act σ (th p (δ j) - 1)) (r : Fin R) :
    ∑ l, T l r * zA p (th p (δ l) - 1) = LogarithmicVectorField p N (zA p (th p (δ r) - 1)) := by
  have hid : psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (W71.Ex.identityLatticeMap p h) = id := funext ab_psh_id
  have h2 := (hF h R h 1 act act N N U _ T 0 hS h1 1 (W71.Ex.identityLatticeMap p h)
    (Matrix.of fun _ l => th p (δ l) - 1) act.G act.G_open fun τ hτ => ⟨fun i => ?_, ?_⟩).2
  · have h3 := congrFun (congrFun h2 0) r
    rw [hid, Matrix.zero_mul, add_zero, Matrix.map_id] at h3
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · funext l
    simp [acZ, W71.Ex.identityLatticeMap, Finset.sum_apply, Pi.single_apply]
  · rw [hid, Matrix.map_id, Matrix.one_mul, one_mul, inv_one, mul_one]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← hc τ hτ j, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_comm]
end

theorem cocycle_abelianisation_action_mul_inv {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
    (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ V act ab)
    (hK : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ y, ρ σ y * y⁻¹ ∈ V) (z : F) :
    Coc p act act.G fun σ => ab (SenOperatorOnFunctions.ac p ρ σ z * z⁻¹) := by
  have hac : ∀ σ (hσ : σ ∈ H0) y, SenOperatorOnFunctions.ac p ρ σ y = ρ ⟨σ, hσ⟩ y := fun σ hσ y => dif_pos hσ
  refine ⟨act.G_open, le_rfl, ?_, fun σ hσ τ hτ => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun σ : act.G => ρ ⟨σ, hP.1 σ.2⟩ z * z⁻¹ :=
      (hA.comp ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)).mul continuous_const
    have h2 : ContinuousOn ab V := continuousOn_pi.2 fun i => (hP.2.2.1 i).1
    refine (h2.comp_continuous h1 fun σ => hK ⟨σ, hP.1 σ.2⟩ σ.2 z).congr fun σ => ?_
    exact congrArg (fun t => ab (t * z⁻¹)) (hac σ (hP.1 σ.2) z).symm
  · have hv := hK ⟨τ, hP.1 hτ⟩ hτ z
    have e : ρ ⟨σ * τ, H0.mul_mem (hP.1 hσ) (hP.1 hτ)⟩ z * z⁻¹ =
        ρ ⟨σ, hP.1 hσ⟩ (ρ ⟨τ, hP.1 hτ⟩ z * z⁻¹) * (ρ ⟨σ, hP.1 hσ⟩ z * z⁻¹) := by
      rw [map_mul, map_inv, ← MulAut.mul_apply, ← map_mul]
      simp only [mul_assoc, inv_mul_cancel_left]
      rfl
    simp only
    rw [hac _ (H0.mul_mem (hP.1 hσ) (hP.1 hτ)), hac _ (hP.1 hσ), hac _ (hP.1 hτ), e,
      OpenGroupFoxCalculus.abelianCoords_mul hP.2.2.1 ((hP.2.1 ⟨σ, hP.1 hσ⟩ hσ _).2 hv) (hK ⟨σ, hP.1 hσ⟩ hσ z),
      abelianisation_action_equivariant hP ⟨σ, hP.1 hσ⟩ hσ hv, add_comm]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Abelianisation
