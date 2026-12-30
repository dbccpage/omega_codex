import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.ConjugateChain02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.CocycleSubgroup02


namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_alg_atEveryPrime (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A}
    {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedWithMatrixAction T f) (hP : Φ.SendsGeneratorsToChain a T f τ) :
    isAlgebraicOverSubfield (Φ.z 0).G.FF (τ T.x) := by
  obtain ⟨j, hj⟩ := hT.2.2.2.1
  have h1 := ((hYY X A hG Φ a 0).2 _ (hP.2.2 0).1).2.2.2.2.2.1 j
  rw [hj]; exact h1

theorem tw_gal_ev_atEveryPrime (hI : InAtEveryPrime p) (hYY : LimitPointPropertiesAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A}
    {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedWithMatrixAction T f) (hP : Φ.SendsGeneratorsToChain a T f τ)
    {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsLiftingSection T τ q) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    (Φ.z 0).G.HoldsOnOpenGaussSubgroup fun σ => Φ.Cov T τ σ (q σ) ∧ q σ ∈ V := by
  obtain ⟨q', S, hS, hq'⟩ :=
    (hI.gal X A T V hV).2.2.2.2.2.2.2 _ (Φ.z 0).G τ hP.1 (tw_alg_atEveryPrime hYY hG hT hP)
  refine ⟨S, hS, fun σ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := hq' σ hσ
  have hc : Φ.Cov T τ σ (q' σ) := ⟨(Subgroup.mem_inf.1 h1).1, h2⟩
  have hc' := hq σ ⟨_, hc⟩
  exact ⟨hc', (tw_cov_uniq_atEveryPrime Φ T τ hc' hc) ▸ (Subgroup.mem_inf.1 h1).2⟩

theorem nv_one_apply₃_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (Φ : FamAtEveryPrime A) (l : ℕ) (y : Φ.J l → Φ.C 0) : Φ.nv l 1 y = y := by
  have h1 : Φ.N l (SemidirectProduct.inl 1) = 1 := (hNL X A Φ.toScAtEveryPrime l).2.1 1 (Φ.V l).one_mem
  rw [map_one] at h1
  simp only [ScAtEveryPrime.nv, h1]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem overQ_galois_comp_atEveryPrime {Φ : FamAtEveryPrime A} {T : Pre0AtEveryPrime A} {τ : T.KK →+* Φ.C 0} (hτ : Φ.IsOverPadicAlgClosure τ) (σ : (Φ.z 0).G.De) :
    Φ.IsOverPadicAlgClosure (σ.1.toRingHom.comp τ) := fun s => by
  change σ.1 (τ _) = _
  rw [hτ s]; exact gaussGalois_apply_io _ σ _

theorem tw_chain_sig_atEveryPrime (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A} {a : Φ.J 0} {T : Pre0AtEveryPrime A}
    {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedWithMatrixAction T f) (hP : Φ.SendsGeneratorsToChain a T f τ) (σ : (Φ.z 0).G.De) :
    Φ.Chain a fun m j => σ.1 (τ (f m j)) := by
  intro m
  refine ⟨?_, fun j => by simp only [hT.2.2.1 m j]⟩
  have hc := (hYY X A hG Φ a m).2 _ (hP.2.2 m).1
  have hS : ∀ s : Qb p, (σ.1.toRingHom.comp τ) (algebraMap (Qb p) T.KK s) =
      (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (glAtEveryPrime (1 : ArithSemidirectProduct₂AtEveryPrime A) s)) := fun s => by
    rw [overQ_galois_comp_atEveryPrime hP.1 σ s]
    simp [glAtEveryPrime]
  have hsum : ∑ j, (Φ.z 0).G.θ j * (σ.1.toRingHom.comp τ) (f m (Φ.ι0 m j)) = 0 := by
    have h0 := hc.2.2.2.2.1
    have h1 := congrArg σ.1 h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, tw_fix_θ]; rfl
  have h := hc.1 1 Φ.E0.one_mem T.KK (f m) τ (σ.1.toRingHom.comp τ) hP.1 (fun j => rfl) hS hsum
  rw [nv_one_apply₃_atEveryPrime hNL] at h
  exact h

end

end AbsoluteGrothendieck.LevelTower.Tw
