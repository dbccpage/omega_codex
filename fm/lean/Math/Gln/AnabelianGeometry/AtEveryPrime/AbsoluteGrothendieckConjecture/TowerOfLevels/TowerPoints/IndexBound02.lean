import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.IndexBound02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.ConjugateChain02


namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_index_atEveryPrime (hYY : LimitPointPropertiesAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hCnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) {Φ : FamAtEveryPrime A}
    {a : Φ.J 0} {T : Pre0AtEveryPrime A} {f : ∀ l, Φ.J l → T.KK} {τ : T.KK →+* Φ.C 0} (hT : Φ.GeneratedWithMatrixAction T f)
    (hP : Φ.SendsGeneratorsToChain a T f τ) {q : (Φ.z 0).G.De → X.F} (hq : Φ.IsLiftingSection T τ q) (l : ℕ) :
    (twWAtEveryPrime Φ T τ hq (Φ.V l)).index < (Φ.M l).R := by
  set W := twWAtEveryPrime Φ T τ hq (Φ.V l)
  have key : ∀ (n : ℕ) (r : Fin n → (Φ.z 0).G.De),
      (∀ i j, (QuotientGroup.mk (r i) : (Φ.z 0).G.De ⧸ W) = QuotientGroup.mk (r j) → i = j) →
      n < (Φ.M l).R := by
    intro n r hr
    refine (hCnt X A hG Φ a).2.1 l n (fun i m j => (r i).1 (τ (f m j)))
      (fun i => tw_chain_sig_atEveryPrime hYY hNL hG hT hP (r i)) fun i j v hv hvv => ?_
    have hV0 : v ∈ Φ.V 0 := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.1 hv
    obtain ⟨hD, hu⟩ := hT.2.2.2.2.2 v hV0 ((r j).1.toRingHom.comp τ) ((r i).1.toRingHom.comp τ)
      (overQ_galois_comp_atEveryPrime hP.1 _) (overQ_galois_comp_atEveryPrime hP.1 _) fun m => (hvv m).symm
    have hc : Φ.Cov T τ ((r j)⁻¹ * r i) v := by
      refine ⟨hD, fun u => ?_⟩
      have h1 : (r i).1 (τ u) = (r j).1 (τ (T.a v u)) := hu u
      change ((r j).1⁻¹) ((r i).1 (τ u)) = _
      rw [h1]; simp
    have hc' := hq _ ⟨_, hc⟩
    have hW : (r j)⁻¹ * r i ∈ W := ⟨hc', (tw_cov_uniq_atEveryPrime Φ T τ hc' hc) ▸ hv⟩
    exact (hr j i (QuotientGroup.eq.2 hW)).symm
  have h1 : 1 < (Φ.M l).R := key 1 (fun _ => 1) fun i j _ => Subsingleton.elim i j
  by_cases hfin : Finite ((Φ.z 0).G.De ⧸ W)
  · let e := Finite.equivFin ((Φ.z 0).G.De ⧸ W)
    have := key _ (fun i => (e.symm i).out) fun i j hij => by
      rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hij
      exact e.symm.injective hij
    exact this
  · have : Infinite ((Φ.z 0).G.De ⧸ W) := not_finite_iff_infinite.1 hfin
    rw [Subgroup.index, Nat.card_eq_zero_of_infinite]
    omega

end

end AbsoluteGrothendieck.LevelTower.Tw
