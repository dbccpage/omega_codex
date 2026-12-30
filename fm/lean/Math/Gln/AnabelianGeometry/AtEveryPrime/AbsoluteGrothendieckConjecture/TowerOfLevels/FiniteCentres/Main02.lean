import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.FixedCentre02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.FormKillsCentre02


namespace AbsoluteGrothendieck.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction AbsoluteGrothendieck.LevelTower.Rm
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def cuspClassNormalisedPointsAtEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (t : X.F) (e : ℤ_[p] → X.F) : Set (Fin (M.d + 1) → Qb p) :=
  {y | (∃ j0, y j0 = 1) ∧ (∃ b, t * e b * t⁻¹ ∈ M.V ∧ M.ab (t * e b * t⁻¹) ≠ 0) ∧
    ∀ b, t * e b * t⁻¹ ∈ M.V → ∀ j j', algebraMap (Qb p) ℂ_[p] (y j) * form (z.c j') (M.ab (t * e b * t⁻¹)) =
      algebraMap (Qb p) ℂ_[p] (y j') * form (z.c j) (M.ab (t * e b * t⁻¹))}

theorem cuspClassNormalisedPoints_finite_atEveryPrime (hI : InAtEveryPrime p) {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (hM : M.IsFull) (t : X.F) (e : ℤ_[p] → X.F) :
    (cuspClassNormalisedPointsAtEveryPrime z t e).Finite := by
  rcases (cuspClassNormalisedPointsAtEveryPrime z t e).eq_empty_or_nonempty with h | ⟨y0, -, ⟨b, hb, h0⟩, -⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨j1, hj1⟩ := exists_form_ne_zero_of_ab_ne_zero_atEveryPrime hI z hM hb h0
  refine (Set.finite_iUnion fun j0 => Set.Subsingleton.finite
    (s := {y ∈ cuspClassNormalisedPointsAtEveryPrime z t e | y j0 = 1}) fun y hy y' hy' => funext fun j => ?_).subset
    fun y hy => by
      obtain ⟨j0, h⟩ := hy.1
      exact Set.mem_iUnion.2 ⟨j0, hy, h⟩
  have h1 := fun j => hy.1.2.2 b hb j j0
  have h2 := hy'.1.2.2 b hb j j0
  rw [hy'.2, map_one, one_mul] at h2
  simp only [hy.2, map_one, one_mul] at h1
  refine (algebraMap (Qb p) ℂ_[p]).injective (mul_right_cancel₀ (fun h => hj1 ?_) ((h1 j).trans h2.symm))
  rw [← h1 j1, h, mul_zero]

theorem Z_mv_atEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {v : X.F} (hv : v ∈ M.V) (t : X.F) (e : ℤ_[p] → X.F) :
    cuspClassNormalisedPointsAtEveryPrime z (v * t) e ⊆ cuspClassNormalisedPointsAtEveryPrime z t e := fun y ⟨h1, ⟨b, hb, h0⟩, h3⟩ => by
  have hb' := (finiteCentre_mv_atEveryPrime M hv t _).1.1 hb
  refine ⟨h1, ⟨b, hb', by rwa [(finiteCentre_mv_atEveryPrime M hv t _).2 hb'] at h0⟩, fun b hb => ?_⟩
  rw [← (finiteCentre_mv_atEveryPrime M hv t _).2 hb]
  exact h3 b ((finiteCentre_mv_atEveryPrime M hv t _).1.2 hb)

theorem finite_centres_of_nontrivial_stabiliser_atEveryPrime (hI : InAtEveryPrime p) (hyy : LimitPointPropertiesAtEveryPrime p) (hB : levelCurveFormBoundAtEveryPrime p) : ramifiedPlaceCentresFiniteAtEveryPrime p := by
  classical
  intro X A hG
  obtain ⟨cB, hcB⟩ := hB X A hG
  obtain ⟨e, he, hcyc⟩ := finiteCentre_ex_atEveryPrime X
  choose δ hδ hδ' using finiteCentre_del_atEveryPrime e
  choose n hn using fun (M0 : L0.ModAtEveryPrime X) (z0 : PtAtEveryPrime M0) (M : L0.ModAtEveryPrime X) => finiteCentre_arith (p := p) (cB M0 z0 M) (hδ M)
  refine ⟨fun M0 z0 M => n M0 z0 M + M.V.relIndex M0.V, fun Φ hΦ a T f τ hT hτ hP hC => ?_⟩
  obtain ⟨S, hS, hs⟩ := finiteCentre_cos_atEveryPrime (Φ.M 0).ex.1
  refine ⟨⋃ c, ⋃ t ∈ S, cuspClassNormalisedPointsAtEveryPrime (Φ.z 0) t (e c),
    Set.finite_iUnion fun c => hS.biUnion fun t _ => cuspClassNormalisedPoints_finite_atEveryPrime hI _ (Φ.full 0) t _, fun O g hg hne hO y hy => ?_⟩
  obtain ⟨j0, h1, hy⟩ := hy
  obtain ⟨c, t, hct⟩ := hC O
  have hd := hct g hg hO
  obtain ⟨b0, hb0⟩ := hcyc c t _ hd
  have hgi : (g : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (t * e c b0 * t⁻¹) := by
    rw [← hb0]
    exact SemidirectProduct.ext rfl hg
  have hV : t * e c b0 * t⁻¹ ∈ Φ.V 0 := (inl_mem_E0_iff_mem_levelSubgroup_zero₂_atEveryPrime Φ.toScAtEveryPrime _).1 (hgi ▸ hT.2.1 g.2)
  have h0 : (Φ.M 0).ab (t * e c b0 * t⁻¹) ≠ 0 := fun h => hne (Subtype.ext (by
    rw [hgi, hI.perf X A (Φ.M 0) (by have := hG.2.1; omega) (Φ.full 0) _ hV ⟨c, t, hb0 ▸ hd⟩ h, map_one]
    rfl))
  have key := form_kills_centre_second_key_atEveryPrime hI Φ (he c t) hV h0 (fun l => δ (Φ.M l)) (fun l => cB (Φ.M 0) (Φ.z 0) (Φ.M l))
    (fun l => hδ _) (fun l => hδ' _ c t)
    (fun l => hn _ _ _ _ l ((Nat.add_le_add_left
      (levelMatricesCocycle_holds₉_atEveryPrime hI X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _).trans (hΦ l)))
    (fun j => algebraMap (Qb p) ℂ_[p] (y j)) fun l => by
      obtain ⟨y', e1, e2, e3⟩ := exists_centre_at_level₂_atEveryPrime hI hyy hG hT hτ h1 hy (l + 1)
      refine ⟨fun j => algebraMap (Qb p) ℂ_[p] (y' j), fun j => congrArg _ (e2 j), fun i => ?_, fun lam la hl hla => ?_⟩
      · rw [← hgi]
        exact centre_fixed_by_matrix₂_atEveryPrime hI hT hτ.1 g hg hO _ j0 e1 i
      · simpa only [e2] using hcB Φ a T f τ hT hτ hP l lam la hl hla _ e3
  obtain ⟨t0, ht0, v, hv, rfl⟩ := hs t
  refine Set.mem_iUnion.2 ⟨c, Set.mem_iUnion₂.2 ⟨t0, ht0, Z_mv_atEveryPrime _ hv _ _
    ⟨⟨j0, h1⟩, ⟨b0, hV, h0⟩, fun b hb j j' => ?_⟩⟩⟩
  have hb00 : GaussFieldAbelConverse.zc p b0 ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_zc₂, norm_ne_zero_iff]
    rintro rfl
    refine h0 (funext fun i => ?_)
    have := finiteCentre_pow_hom_atEveryPrime (he c _) (Φ.M 0).ex.1 hV (genusZero_isHom_ab_coord_atEveryPrime _ i) 0
    rwa [zero_mul, zero_mul] at this
  have h2 := key (Pi.single j (form ((Φ.z 0).c j') ((Φ.M 0).ab (v * t0 * e c b0 * (v * t0)⁻¹))) -
    Pi.single j' (form ((Φ.z 0).c j) ((Φ.M 0).ab (v * t0 * e c b0 * (v * t0)⁻¹)))) (by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  have h3 := fun j => cross_form_atEveryPrime (he c _) (Φ.M 0) hV hb ((Φ.z 0).c j)
  refine mul_left_cancel₀ hb00 ?_
  linear_combination GaussFieldAbelConverse.zc p b * h2 - algebraMap (Qb p) ℂ_[p] (y j) * h3 j' + algebraMap (Qb p) ℂ_[p] (y j') * h3 j

end

end AbsoluteGrothendieck.LevelTower.Fi
