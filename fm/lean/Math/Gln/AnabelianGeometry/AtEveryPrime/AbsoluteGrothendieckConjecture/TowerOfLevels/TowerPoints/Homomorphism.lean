import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Homomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CongruenceSubgroup02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.IndexBound02


namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem isQ_mul_and_gHom_comp_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hCnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedWithMatrixAction T f)
    (hP : Φ.SendsGeneratorsToChain a T f τ) (q : (Φ.z 0).G.De → X.F) (hq : Φ.IsLiftingSection T τ q) (l : ℕ) :
    ∃ W : Subgroup (Φ.z 0).G.De,
      (∀ σ, σ ∈ W ↔ Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V l) ∧ (Φ.z 0).G.HoldsOnOpenGaussSubgroup (· ∈ W) ∧ W.index < (Φ.M l).R ∧
      (∀ σ ∈ W, ∀ σ' ∈ W, q (σ * σ') = q σ * q σ') ∧
      ∀ (h : ℕ) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p (Φ.V l) fun v => P v i) →
        (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => P (q σ) := by
  have hVl : IsOpen (Φ.V l : Set X.F) := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.1
  refine ⟨twWAtEveryPrime Φ T τ hq (Φ.V l), fun σ => Iff.rfl, tw_gal_ev_atEveryPrime hI hYY hG hT hP hq _ hVl,
    tw_index_atEveryPrime hYY hNL hCnt hG hT hP hq l, fun σ h σ' h' => (tw_q_mul_atEveryPrime Φ T τ hq h.1 h'.1).2, ?_⟩
  intro h P hPh
  obtain ⟨S, hS, hW⟩ := tw_gal_ev_atEveryPrime hI hYY hG hT hP hq _ hVl
  refine ⟨S, hS, fun σ σ' h1 h2 => ?_, fun k => ?_⟩
  · show P (q (σ * σ')) = P (q σ) + P (q σ')
    rw [(tw_q_mul_atEveryPrime Φ T τ hq (hW σ h1).1 (hW σ' h2).1).2]
    funext i
    exact (hPh i).2 _ (hW σ h1).2 _ (hW σ' h2).2
  · obtain ⟨S', hS', h'⟩ := tw_gal_ev_atEveryPrime hI hYY hG hT hP hq _ (tw_congruenceKernelSubgroup_open_atEveryPrime _ hVl P hPh k)
    exact ⟨S', hS', fun σ hσ => (h' σ hσ).2.2⟩

end

end AbsoluteGrothendieck.LevelTower.Tw
