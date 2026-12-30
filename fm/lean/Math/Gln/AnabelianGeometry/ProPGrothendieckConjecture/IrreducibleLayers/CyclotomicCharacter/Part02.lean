import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CharacteristicLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FunctionField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.WeightUnderLifts

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
theorem arithmeticActionOneLayer_of (og : ProPGrothendieck.IR.OneLayerGivesAllLayers) (fa : ProPGrothendieck.IR.ArithmeticActionCriterion) : ProPGrothendieck.IR.ArithmeticActionOneLayer := by
  rintro p _ k _ _ K _ hp sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro
  classical
  refine Iff.trans (and_congr_right fun ⟨S, ar⟩ => ?_) (fa p hp k K sK Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro)
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  rw [show {c : Q → Q | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} = cs κ.range from Set.ext fun c =>
    ⟨fun ⟨e, b⟩ => ⟨_, ⟨e, rfl⟩, funext fun y => ij ((hκ e y).trans (b y).symm)⟩, by rintro ⟨_, ⟨e, rfl⟩, rfl⟩; exact ⟨e, hκ e⟩⟩]
  obtain ⟨o1, o2⟩ := og p Y E κ (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj ij hκ) (by rintro _ ⟨q, rfl⟩; exact ⟨_, kj q⟩)
  obtain ⟨ζ, hζ⟩ := FreeGroupTowers.exists_fixing_toZMod_cyclotomicCharacter_eq_one p Ω
  obtain ⟨B, b1, b2, b3⟩ : ∃ B : Finset Ω, A ⊆ B ∧ S ⊆ B ∧ ζ ∈ B := ⟨insert ζ (A ∪ S), Finset.subset_union_left.trans (Finset.subset_insert _ _),
    Finset.subset_union_right.trans (Finset.subset_insert _ _), Finset.mem_insert_self _ _⟩
  have ak : ∀ c, IsAlgebraic K (algebraMap k Ω c) := fun c => (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  have : Algebra.IsAlgebraic (adjoin K (B : Set Ω)) Ω := isAlgebraic_of_mem_algebraicClosure (adjoin k (A : Set Ω)) fun x =>
    (adjoin_le_iff (T := (algebraicClosure (adjoin K (B : Set Ω)) Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((ak c).tower_top _))).2
      (fun y o => (algebraicClosure (adjoin K (B : Set Ω)) Ω).algebraMap_mem ⟨y, subset_adjoin _ _ (b1 o)⟩) x.2
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (B : Set Ω))
  obtain ⟨_, ⟨s, rfl⟩, n⟩ := (MarkedSurfaceGroups.infinite_range_cyclotomicCharacter_of_subPadic (Ω := Ω) (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K (adjoin K (B : Set Ω)) sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨B, rfl⟩)))).nontrivial.exists_ne 1
  have sB : ∀ z ∈ B, s z = z := fun z o => s.commutes ⟨z, subset_adjoin _ _ o⟩
  obtain ⟨c, c1, c2, c3⟩ := ar s.toRingEquiv (fun z o => sB z (b2 o)) fun z o => s.commutes (algebraMap K _ ⟨z, o⟩)
  replace c3 : ∀ e, ∃ e', (∀ z, π e' (s z) = s (π e z)) ∧ c * κ e * c⁻¹ = κ e' := fun e => (c3 e).imp fun e' h => ⟨h.1, MulEquiv.ext fun y => ij (by
    simpa [hκ] using h.2 (c.symm y) _ (hκ e _))⟩
  refine ⟨o2 c (fun h => ⟨?_, fun ⟨e, w⟩ => ?_⟩) _ c1 (fun f => n ?_) c2, o1⟩
  · rintro ⟨e, rfl⟩
    exact (c3 e).imp fun _ h => h.2.symm
  · obtain ⟨t, ht, -⟩ := exists_algEquiv_adjoin_of_fixes₃ (K := k) (A := A) (s.toRingEquiv.trans ((π e).toRingEquiv.trans s.toRingEquiv.symm)) (fun x => s.symm_apply_eq.2 (by
      obtain ⟨y, o⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ ((isAlgebraic_algEquiv_apply _ s (ak x)).tower_top k)
      change π e (s _) = _
      rw [← o]
      exact (π e).commutes (algebraMap k _ y))) fun z o => s.symm_apply_eq.2 (by
        change π e (s _) = _
        rw [sB z (b1 o)]
        exact (π e).commutes ⟨z, subset_adjoin _ _ o⟩)
    obtain ⟨d, rfl⟩ := ho t
    obtain ⟨e', u, v⟩ := c3 d
    obtain ⟨q, r⟩ := hk.le (show e * e'⁻¹ ∈ π.ker by
      simp [show π e = π e' from AlgEquiv.ext fun z => by
        obtain ⟨z, rfl⟩ := s.surjective z
        rw [u, ht]; exact (s.apply_symm_apply _).symm])
    refine ⟨j (c⁻¹ q) * d, (MulAut.conj c).injective (Eq.trans ?_ w)⟩
    rw [← inv_mul_cancel_right e e', ← r, map_mul, map_mul, map_mul, kj, kj, ← v]
    exact congrArg (· * _) (MulEquiv.ext fun y => by simp)
  · obtain ⟨N, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 f
    exact Units.ext (FreeGroupTowers.eq_of_pow_eq_of_toZMod_eq_one hp n0.ne' (hζ _ (sB _ b3)) (map_one _) (by rw [← Units.val_pow_eq_pow_val, e]; simp))
end ProPGrothendieck.IR
