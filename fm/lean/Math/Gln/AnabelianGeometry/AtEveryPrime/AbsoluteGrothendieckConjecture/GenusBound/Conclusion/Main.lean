import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGeneratorsUnit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ActionOnFunctionField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.PowerRootsAtPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.FreeSystem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement


namespace AbsoluteGrothendieck.W83.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem curveOfGenusBound_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : CurveOfGenusBoundAtEveryPrime p := by
  classical
  intro X A T _ hn hF hg
  have hG := h.w.gal
  have hE := hF.1
  obtain ⟨la, hla⟩ := CoordinateOnTheLine.exists_unit_pw_canonicalCuspGenerator_atEveryPrime hG h.w.lam h.w.cuspCondition₂ T hF hn
  obtain ⟨ι, π, i1, i3, i4, i5, i6, i8⟩ := exists_galois_quotient_valuationSubring_conj_atEveryPrime T.toPre0AtEveryPrime hG hE
  have hP : ProP p X.F := X.hyp.1.2.2.1
  have hx := CoordinateOnTheLine.cusp_generator_ne_one_of_two_le_atEveryPrime A h.w.cuspCondition₂ hn
  have hcl := (h.w.cuspCondition₂ X A ⊤ isOpen_univ).1
  have hinj := CoordinateOnTheLine.cuspBasePlace_injective_atEveryPrime T.toPre0AtEveryPrime hF hx hcl
  have hker : ∀ γ, FixesMaxProPUnramifiedOutside p (Finset.univ.image (CoordinateOnTheLine.cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF)) γ → π γ = 1 := by
    intro γ hγ
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := π γ)) (Ne.symm hne)
    refine hN (hγ (N.toSubgroup.comap π) inferInstance (N.isOpen.preimage i3) ?_ ?_) rfl
    · rw [Subgroup.index_comap_of_surjective _ i4]
      exact hP _ N.isOpen inferInstance
    · intro a O' ha hO' δ hδ
      have h0 : ∀ r : T.M ⊤, (r : T.KK) ∈ O'.comap ι ↔ r ∈ a.1 := fun r => by
        rw [← hO', ValuationSubring.mem_comap, i1]; rfl
      let O1 : Place (Qb p) T.KK := ⟨O'.comap ι, fun c => (h0 (algebraMap (Qb p) (T.M ⊤) c)).mpr (a.2.1 c),
        fun ht => a.2.2 (eq_top_iff.mpr fun r _ => (h0 r).mp (ht ▸ ValuationSubring.mem_top _))⟩
      have hm : T.MapsPlaceTo₃ (π δ) O1 O1 := (moves_place_iff_lineAction_atEveryPrime _ hE _ _ _).2 fun z => by
        show ι z ∈ O' ↔ ι _ ∈ O'
        rw [← i5]
        exact hδ _
      rcases hF.2.2.2 O1 with h6 | ⟨c, t, h6⟩
      · show π δ ∈ N.toSubgroup
        rw [h6 _ hm]
        exact one_mem _
      · exact (ha (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, (CoordinateOnTheLine.fixedFieldPlace_top_eq_of_mv_atEveryPrime _ hE (CoordinateOnTheLine.mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj_atEveryPrime _ hF O1 c t h6)).trans
          (Subtype.ext (ValuationSubring.ext _ _ h0))⟩)).elim
  obtain ⟨m, hm, b, hb⟩ := exists_freeSys_top_atEveryPrime X
  obtain ⟨g1, g2⟩ := h.genG (T.M ⊤) (Finset.univ.image (CoordinateOnTheLine.cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF)) m X.F b π
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩ hP hb i3 i4 hker
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at g1 g2
  let el : A.G1 →* T.E := SemidirectProduct.inr.codRestrict T.E fun _ => hE ▸ Subgroup.mem_top _
  have hel : ∀ (σ : A.G1) (g : X.F) z, T.act (el σ) (lnAAtEveryPrime T.toPre0AtEveryPrime hE g z) =
      lnAAtEveryPrime T.toPre0AtEveryPrime hE (A.ρ1 σ g) (T.act (el σ) z) := fun σ => by
    let e : T.E := el σ
    have he : ∀ (g : X.F) z, T.act e (lnAAtEveryPrime T.toPre0AtEveryPrime hE g z) = lnAAtEveryPrime T.toPre0AtEveryPrime hE (A.ρ1 σ g) (T.act e z) := by
      intro g z
      have h6 : e * ⟨SemidirectProduct.inl g, mem_geometricSubgroup_of_eq_top_atEveryPrime _ hE g⟩ = ⟨SemidirectProduct.inl (A.ρ1 σ g), mem_geometricSubgroup_of_eq_top_atEveryPrime _ hE _⟩ * e := by
        apply Subtype.ext
        show SemidirectProduct.inr σ * SemidirectProduct.inl g =
          SemidirectProduct.inl (A.ρ1 σ g) * (SemidirectProduct.inr σ : ArithSemidirectProduct₂AtEveryPrime A)
        rw [SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]
      have h7 := congrArg (fun u => T.act u z) h6
      simp only [map_mul] at h7
      exact h7
    exact he
  have hM : ∀ (σ : A.G1) (r : T.M ⊤), T.act (el σ) r ∈ T.M ⊤ := fun σ r => (mem_fixedField_iff_lineAction_atEveryPrime _ hE ⊤ _).2 fun d _ => by
    obtain ⟨d, rfl⟩ := (A.ρ1 σ).surjective d
    rw [← hel, (mem_fixedField_iff_lineAction_atEveryPrime _ hE ⊤ _).1 r.2 d trivial]
  have hinv : ∀ (σ : A.G1) z, T.act (el σ⁻¹) (T.act (el σ) z) = z := fun σ z => by
    rw [← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]; rfl
  let a : A.G1 →* RingAut (T.M ⊤) := MonoidHom.mk' (fun σ =>
    { toFun := fun r => ⟨_, hM σ r⟩
      invFun := fun r => ⟨_, hM σ⁻¹ r⟩
      left_inv := fun r => Subtype.ext (hinv σ r)
      right_inv := fun r => Subtype.ext (by simpa using hinv σ⁻¹ r)
      map_mul' := fun r r' => Subtype.ext (map_mul (T.act (el σ)) (r : T.KK) r')
      map_add' := fun r r' => Subtype.ext (map_add (T.act (el σ)) (r : T.KK) r') }) fun σ τ =>
    RingEquiv.ext fun r => Subtype.ext (by
      change T.act (el (σ * τ)) r = T.act (el σ) (T.act (el τ) r)
      rw [map_mul, map_mul]; rfl)
  refine ⟨T.M ⊤, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, CoordinateOnTheLine.cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF, _, π,
    a, rootOfUnityPadicPow₂ p (la⁻¹ : ℤ_[p]ˣ), by omega, hinj, fun V => by simp, i3, i4, fun γ => ⟨g2 (by omega) γ, hker γ⟩,
    fun z => ?_, fun σ => ⟨fun s => Subtype.ext (T.semi (el σ) s), fun c z => ?_, ?_⟩, rootOfUnityPadicPow_primitive_compatible p _, fun c => ?_⟩
  · obtain ⟨N, U, -, u1, u2⟩ := T.cont z
    exact ⟨U, u1, fun σ hσ => Subtype.ext (u2 (el σ) N.one_mem hσ)⟩
  · exact (CoordinateOnTheLine.towerFieldAction_mem_cuspGroupPlace_iff_atEveryPrime T.toPre0AtEveryPrime hF (SemidirectProduct.inr σ) c z z.2).symm
  · obtain ⟨T1, hT⟩ := i6 (T.act (el σ))
    refine ⟨T1, fun z => by rw [← i1, hT, ← i1]; rfl, fun γ γ' hγ => ?_⟩
    refine eq_of_lineAction_eq_atEveryPrime T.toPre0AtEveryPrime hE fun z => ι.injective ?_
    obtain ⟨z, rfl⟩ := (T.act (el σ)).surjective z
    rw [← i5, ← hT, hγ, i5, hT, hel]
  · have u0 := CoordinateOnTheLine.cuspGroupPlace_spec_atEveryPrime T.toPre0AtEveryPrime hF c
    obtain ⟨e, e1, e2, e3⟩ := hla c
    obtain ⟨O', hO'⟩ := exists_valuationSubring_comap_eq₁₇ ι (CoordinateOnTheLine.cuspGroupPlaceAtEveryPrime T.toPre0AtEveryPrime hF c).1
    have hm : ∀ z, ι z ∈ O' ↔ z ∈ (CoordinateOnTheLine.cuspGroupPlaceAtEveryPrime T.toPre0AtEveryPrime hF c).1 := fun z => by rw [← hO']; rfl
    obtain ⟨γ0, hγ0⟩ := i4 (X.x c)
    have hxx := (moves_place_iff_lineAction_atEveryPrime _ hE _ _ _).1 ((u0 (X.x c)⁻¹).2 (inv_mem (CoordinateOnTheLine.self_mem_cyc₅ _)))
    obtain ⟨δ, hδ1, hδ2⟩ := i8 (O'.comap (γ0⁻¹ : GaM (T.M ⊤)).toRingEquiv.toRingHom) O' fun z => by
      show γ0⁻¹ (ι z) ∈ O' ↔ _
      rw [i5, hm, hm, map_inv, hγ0, ← hxx]
    have hπ : π (δ * γ0) = X.x c := by rw [map_mul, hδ1, hγ0, one_mul]
    have hb' : O'.comap (algebraMap (T.M ⊤) (AlgebraicClosure (T.M ⊤))) = (CoordinateOnTheLine.cuspBasePlaceAtEveryPrime T.toPre0AtEveryPrime hF c).1 :=
      ValuationSubring.ext _ _ fun r => by rw [ValuationSubring.mem_comap, ← i1, hm]; rfl
    have hst : stabilisesValuationRing O' (δ * γ0) := fun z => by
      rw [AlgEquiv.mul_apply, ← hδ2]
      show _ ↔ γ0.symm (γ0 z) ∈ O'
      rw [AlgEquiv.symm_apply_apply]
    refine ⟨O', δ * γ0, hb', hst, by rw [hπ], fun t k r ht hr => ?_⟩
    generalize δ * γ0 = γ at hπ hst
    have hN : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
    obtain ⟨s, hs⟩ := exists_valuation_pow_prime_pow_eq_atEveryPrime T.toPre0AtEveryPrime hG hE _ ((u0 _).2 (CoordinateOnTheLine.self_mem_cyc₅ _)) k
      ((TowerFormsPoints.genusZeroGroupCentreless_holds_atEveryPrime p h.w X c 1 _ (by simpa using CoordinateOnTheLine.self_mem_cyc₅ (X.x c)) (hx c)).1 _ hN) ht
    have hval : ∀ u v, O'.valuation (ι u) = O'.valuation (ι v) ↔
        (CoordinateOnTheLine.cuspGroupPlaceAtEveryPrime T.toPre0AtEveryPrime hF c).1.valuation u = (CoordinateOnTheLine.cuspGroupPlaceAtEveryPrime T.toPre0AtEveryPrime hF c).1.valuation v := fun u v =>
      (CoordinateOnTheLine.valuation_eq_iff_valuation_map_eq ι _ _ (fun z => (hm z).symm) u v).symm
    obtain ⟨ζ, z1, z2, z3, z4⟩ := exists_actsByConstant_of_root hb' ht hst hN hr (s := ι s) (by
      rw [hr, ← i1, ← map_pow, ← map_pow, hval, map_pow, hs])
    have hk : ∀ c : Qb p, algebraMap (Qb p) (AlgebraicClosure (T.M ⊤)) c = ι (algebraMap (Qb p) T.KK c) := fun c =>
      (IsScalarTower.algebraMap_apply (Qb p) (T.M ⊤) _ c).trans (i1 _).symm
    have hk' : ∀ c' : Qb p, algebraMap (Qb p) (AlgebraicClosure (T.M ⊤)) c' ∈ O' := fun c' => by
      rw [hk, hm]; exact (CoordinateOnTheLine.cuspGroupPlaceAtEveryPrime T.toPre0AtEveryPrime hF c).2.1 c'
    obtain ⟨N, n1, n2⟩ := exists_isOpen_lineAction_fixed_atEveryPrime T.toPre0AtEveryPrime hE s
    obtain ⟨j, j1, j2⟩ := exists_nat_near_padicInt e1 n1 la k
    have z5 := acts_npow hk' hst z3 z4 j
    have z6 := (CoordinateOnTheLine.canonicalCuspGenerator_gen_atEveryPrime hG T.toPre0AtEveryPrime hF c).2 _ s k (GA.par_of_isUnif_fixedFieldPlace_atEveryPrime _ _ _ ht) hs
    have z7 : X.x c ^ j = CoordinateOnTheLine.canonicalCuspGeneratorAtEveryPrime hG T.toPre0AtEveryPrime hF c * e (Multiplicative.ofAdd ((j : ℤ_[p]) - la)) := by
      rw [← e3, ← map_mul, ← ofAdd_add, add_sub_cancel, ← e2, ← map_pow, ← ofAdd_nsmul, nsmul_one]
    unfold actsByConstant congruentToConstant at z5
    rw [i5, map_pow, hπ, z7, lineAction_mul_atEveryPrime, n2 _ j1, hk, ← map_div₀, ← map_sub, ← CoordinateOnTheLine.valuation_lt_one_iff_valuation_map_lt_one ι _ _ fun z => (hm z).symm]
      at z5
    rw [action_eq_lineAction_atEveryPrime _ hE] at z6
    have z8 : ζ ^ j = algClosureRootOfUnity p k := eq_of_congruentToConstant_algebraMap (CoordinateOnTheLine.cuspGroupPlaceAtEveryPrime T.toPre0AtEveryPrime hF c).2.1 (by
      unfold congruentToConstant
      rw [← sub_sub_sub_cancel_left _ _ (lnAAtEveryPrime T.toPre0AtEveryPrime hE (CoordinateOnTheLine.canonicalCuspGeneratorAtEveryPrime hG T.toPre0AtEveryPrime hF c) s / s)]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt z6 z5))
    rw [z2, eq_rootOfUnityPadicPow_inv z1 z8 j2, IsScalarTower.algebraMap_apply (Qb p) (T.M ⊤)]

end

end AbsoluteGrothendieck.W83.En
