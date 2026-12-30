import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem CF_of_decompositionGroupConj_ON : DecompositionGroupConj → GeneratedTowerStatement → BranchedCoverFamilyProperty := by
  classical
  rintro lod on p _ Y E _ _ _ _ _ _ j κ W - - - ι Z V i y T B U J ⟨b1, b2, b3, b4⟩ ⟨f1, f2, c, hc⟩ ex
  have gl := glu_holds₂ _ _ Y.Q ι T T U U J J ex ex
  have g : adjoin (Qb p) (B.image J : Set U.KK) = fx (Qb p) U.af ⊤ := by
    rw [gl.2.2.2.1 ⊤ isOpen_univ, ← f2, Finset.coe_image]
    refine le_antisymm (adjoin.mono _ _ _ (Set.image_mono (subset_adjoin _ _))) (adjoin_le_iff.2 ?_)
    rintro _ ⟨z, m, rfl⟩
    exact (adjoin_le_iff (T := ((adjoin (Qb p) (J '' B)).toSubfield.comap J).toIntermediateField fun x => by
      show J _ ∈ adjoin (Qb p) (J '' B)
      rw [ex.cst]; exact IntermediateField.algebraMap_mem _ _)).2 (fun b h => subset_adjoin _ _ ⟨b, h, rfl⟩) m
  have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (c.image ι : Set (Qb p))) := finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  refine on p Y Z _ (lod p Y Z V y).1 U _ ((gl.2.2.2.2 _).1 f1) g ⟨OpenSubgroup.comap Z.pr Z.con.2.2 ⟨_, (adjoin ℚ_[p] (c.image ι : Set (Qb p))).fixingSubgroup_isOpen⟩, fun e he m => ?_⟩
  obtain ⟨a, a1, a2⟩ := b4 e
  obtain ⟨σ₀, hσ₀⟩ := exists_algEquiv_restrict_of_fixes_base₄ (K := W.K) ι (Z.pr e).toRingEquiv fun x => (algebraMap (Qb p) V.Ω).injective ((V.pr e _).symm.trans (by rw [← b1, a1, AlgEquiv.commutes]))
  obtain ⟨e3, τ3, x3, o3⟩ := hc σ₀ fun x h => ι.injective ((hσ₀ x).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 m _ (subset_adjoin _ _ (Finset.mem_image_of_mem _ h))))
  have iA : ∀ z : CoordinateIntegralClosure W.K W.t, i z ∈ CoordinateIntegralClosure (Qb p) V.t := fun z => map_mem_integralElements_of_mem_range i (fun a => ⟨_, b1 a⟩) (fun n => b2.ge ⟨_, ⟨n, rfl⟩, rfl⟩) z.2
  obtain ⟨q, hq⟩ := W.un (RingHom.ker W.x) (RingHom.ker_ne_top _) (e3⁻¹ * a) fun z z' h => by
    have m : W.Φ e3 z' ∈ CoordinateIntegralClosure W.K W.t := map_mem_integralElements_of_mem_range (W.Φ e3 : W.N →+* W.N) (fun a => ⟨a, (W.Φ e3).commutes a⟩) (fun n => ⟨n, ((W.fix _).2 (subset_adjoin _ _ (.inl ⟨n, rfl⟩)) e3).symm⟩) z'.2
    have k := (V.de y e).1 he ⟨_, iA z⟩ ⟨_, iA ⟨_, m⟩⟩ (by
      show i (W.Φ e3 z') = V.π e (i z)
      rw [a1, h, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left])
    rw [b3 z ⟨_, iA z⟩ rfl, b3 ⟨_, m⟩ ⟨_, iA ⟨_, m⟩⟩ rfl, x3 z' ⟨_, m⟩ rfl] at k
    rw [RingHom.mem_ker, map_sub, σ₀.injective (ι.injective (k.trans (hσ₀ _).symm)), sub_self]
  obtain ⟨τ4, o4, j4⟩ := exists_lift_constantExtension_of_lift (glu_holds₂ _ _ Y.Q) ex σ₀.toRingEquiv (Z.pr e).toRingEquiv hσ₀ o3
  have := lift_over_comp_mul (B := B.image J) ⟨o4.1, o4.2.1, fun z m => by
    obtain ⟨b, h, rfl⟩ := Finset.mem_image.1 m
    rw [j4, o3.2.2 b h]⟩ (lift_over_id_conj q fun z m => g.le (subset_adjoin _ _ m))
  rw [← hq, ← map_mul, mul_inv_cancel_left, ← a2] at this
  exact ⟨_, this⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
