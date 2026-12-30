import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.LevelMaps.UniqueFieldMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.LevelMaps.ThricePuncturedLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.MarkedLine
theorem n3p_main (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (nt : HyperbolicInfiniteImageOfTripod) (ib : InfiniteImageOfUnitEquation) (ilp : IL') (nr : BirationalMapToCompleteCurve) : N3' := by
  rintro p _ P K Ω₀ Ω E _ _ _ _ _ _ _ _ L _ L' _ _ e _ _ _ _ φ j hp pP g ⟨A, hA⟩ fg cj sj kj cφ op ga tr rfl hy
  have t1 := (hs_tr L').symm.trans tr
  obtain ⟨⟨t, tl⟩, ht⟩ := (trdeg_ne_zero_iff.1 (tr.trans_ne one_ne_zero)).1
  replace ht : Transcendental K t := fun o => ht (isAlgebraic_iff.2 o)
  have m := mem_adjoin_simple_self K t
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one t1 t ht
  have cv : Cv K⟮t⟯ ∅ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t ht
  let y : K⟮t⟯ := ⟨t * (1 - t), mul_mem m (sub_mem (one_mem _) m)⟩
  have y0 : y.1 ≠ 0 := mul_ne_zero (transcendental_inv_and_one_sub ht).1 (transcendental_inv_and_one_sub (transcendental_inv_and_one_sub ht).2.2).1
  have y1 : y ≠ 0 := fun o => y0 (congrArg Subtype.val o)
  have fD := (rationalPointDecomposition_holds K Ω _ ∅ ⊤ cv).2.2 y y1
  generalize hD : {W : ValuationSubring K⟮t⟯ | _} = D at fD
  have c : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap K⟮t⟯ Ω) ∉ D ↔ V.valuation (t * (1 - t)) = 1) := fun V v => by
    rw [← hD, Set.mem_ofPred_eq, and_iff_right fun c => by exact v.2 _ (isAlgebraic_algebraMap c), not_not, valuation_eq_one_iff_mem_and_inv_mem₁₀ y1, valuation_eq_one_iff_mem_and_inv_mem₁₀ y0]
    rfl
  replace cv : Cv K⟮t⟯ D := ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, fD⟩
  have na := exists_commutator_notMem_tripod p ht rfl (gs p K K g).1 cv c
  obtain ⟨M₀, l₀, f₀, x₀, n₀⟩ := exists_complete_level_nonabelian hp cv (gs p K K g).1 na
  have := hs_alg l₀
  have d₀ := (hs_tr M₀).trans t1
  obtain ⟨M, l, ⟨G, rfl⟩, fx, iu⟩ : ∃ M, M₀ ≤ M ∧ M.FG ∧ (∀ u ∈ MaximalProPKernel L' P, ∀ x ∈ M, u.1 x = x) ∧ HasInfiniteOuterImage₂ {p} M ∅ := by
    rcases hy with hy | ⟨rfl, mi⟩
    · refine ⟨M₀, le_rfl, f₀, fun u a x b => ?_, nt p {p} K Ω M₀ ∅ t D hp (.inl rfl) g f₀ d₀ Set.finite_empty n₀ ⟨ht, c⟩ (hasTripodInfiniteImage_transfer hy ⟨ht, c⟩)⟩
      obtain ⟨ρ, r1, -, r0, -⟩ := klR (C := D) (fun _ => .rfl) (inclusion (adjoin_simple_le_iff.2 tl) : K⟮t⟯ →+* L') fun _ => rfl
      refine (r0 u x).symm.trans (x₀ _ ?_ x b)
      rw [klE]
      exact klA ρ r1 (Set.empty_subset _) (Subgroup.mem_sInf.2 fun U o => Subgroup.mem_sInf.1 a U ⟨o.1, o.2.1, fun q i k => (o.2.2.1 q i k : q = p) ▸ pP⟩)
    · obtain ⟨M, l, f, -, i⟩ := ilp p _ K Ω M₀ ∅ hp pP g f₀ d₀ Set.finite_empty n₀ (nt p _ K Ω M₀ ∅ t D hp (.inr rfl) g f₀ d₀ Set.finite_empty n₀ ⟨ht, c⟩
        (ib p _ K Ω _ D hp pP g cv.1 cv.2.1 fD na rfl ⟨t, ⟨ht, fun s _ => s.1.commutes ⟨t, m⟩, fun V v o => (valuation_mul_one_sub_eq_one_iff.1 ((c V v).1 o)).1⟩, (transcendental_inv_and_one_sub ht).2.2,
          fun s _ => s.1.commutes (1 - ⟨t, m⟩), fun V v o => (valuation_mul_one_sub_eq_one_iff.1 ((c V v).1 o)).2⟩ mi))
      refine ⟨M, l, f, fun u a => ?_, i⟩
      obtain ⟨U, o, w⟩ := klO (L := L') f
      have := compactSpace_Ge L'
      replace o : IsOpen (U.subgroupOf (Ge L') : Set (Ge L')) := o.preimage continuous_subtype_val
      have := Subgroup.quotient_finite_of_isOpen _ o
      have : (U.subgroupOf (Ge L')).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      exact w _ (Subgroup.normalCore_le (U.subgroupOf (Ge L')) (Subgroup.mem_sInf.1 a _ ⟨inferInstance,
        Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o)), fun _ _ _ => trivial⟩))
  have := hs_alg l
  have n := (sm p {p} K Ω M₀ ∅ hp rfl g f₀ d₀ Set.finite_empty n₀ _ l ∅ ⟨G, rfl⟩ (fun _ => id) Set.finite_empty).1
  refine exists_algHom_extension_of_levels nr ⟨hp, pP, g, hA.symm, fg, tr, cj, sj, kj, cφ, op, ga⟩ G (fun s a x o => ?_) fun M' _ f a => ?_
  · obtain ⟨s, b, rfl⟩ := kj.le a
    exact fx s b x (subset_adjoin _ _ o)
  · have := sm p {p} K Ω _ ∅ hp rfl g ⟨G, rfl⟩ ((hs_tr _).trans t1) Set.finite_empty n M' (adjoin_le_iff.2 a) ∅ f (fun _ => id) Set.finite_empty
    exact ⟨this.1, this.2.1 iu⟩
theorem n3p_of (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (nt : ProPGrothendieck.HyperbolicCurves.HyperbolicInfiniteImageOfTripod)
    (ib : ProPGrothendieck.HyperbolicCurves.InfiniteImageOfUnitEquation) (ilp : ProPGrothendieck.HyperbolicCurves.IL') (nr : ProPGrothendieck.HyperbolicCurves.BirationalMapToCompleteCurve) : ProPGrothendieck.HyperbolicCurves.N3' := (fun _ => n3p_main gs sm nt ib ilp nr) hY
end ProPGrothendieck.HyperbolicCurves
