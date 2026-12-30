import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_open_normal_prime_pow_index_killed {N P : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N] [Group P]
    [Finite P] (hP : IsPGroup p P) (U B : Subgroup N) [B.Normal] (hBU : B ≤ U) (hU : IsOpen (U : Set N)) (a : ℕ)
    (ha : B.index = p ^ a) (s : U →* P) (hs : IsLocallyConstant s) :
    ∃ C : Subgroup N, C.Normal ∧ IsOpen (C : Set N) ∧ (∃ a : ℕ, C.index = p ^ a) ∧
      ∀ u : U, (u : N) ∈ C → s u = 1 := by
  let V : Subgroup N := s.ker.map U.subtype
  have hV : IsOpen (V : Set N) := hU.isOpenMap_subtype_val _ (hs {1})
  have : Finite (N ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hC : IsOpen (V.normalCore : Set N) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hP
  have hG : IsPGroup p (N ⧸ V.normalCore) := by
    intro y
    induction y using QuotientGroup.induction_on with | _ y => ?_
    refine ⟨a + b, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
    have h1 : y ^ p ^ a ∈ B := ha ▸ Subgroup.pow_index_mem B y
    intro c
    have h2 : c * y ^ p ^ a * c⁻¹ ∈ B := Subgroup.Normal.conj_mem inferInstance _ h1 c
    refine ⟨(⟨_, hBU h2⟩ : U) ^ p ^ b, ?_, ?_⟩
    · change s _ = 1
      rw [map_pow, ← hb, pow_card_eq_one']
    · simp
  have : Finite (N ⧸ V.normalCore) := Subgroup.quotient_finite_of_isOpen _ hC
  refine ⟨V.normalCore, inferInstance, hC, IsPGroup.iff_card.1 hG, fun u hu => ?_⟩
  obtain ⟨w, hw, e⟩ := V.normalCore_le hu
  obtain rfl : w = u := Subtype.ext e
  exact hw

theorem fd_Proj_main : fd_Proj p := by
  intro F _ _ _ _ _ _ r e N F1 _ _ _ _ _ _ q D he hN hq hD
  have hP1 : ProP p F1 := ((ProLQuotients.gr_up p F N hN).2 F1 q hq).1
  refine ⟨ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP1 D, fun P Q _ _ π hC t ht => ?_⟩
  have := hC.1
  have : Finite Q := Finite.of_surjective π hC.2.2.1
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 (ht {1})
  have h1 : (1 : F1) ∈ O := by
    have : (1 : D) ∈ Subtype.val ⁻¹' O := by rw [hOt]; exact map_one t
    exact this
  obtain ⟨B, hB⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  have : DiscreteTopology (F1 ⧸ B.toSubgroup) := QuotientGroup.discreteTopology B.isOpen
  let φ : D →* F1 ⧸ B.toSubgroup := (QuotientGroup.mk' B.toSubgroup).comp D.subtype
  have hk : φ.rangeRestrict.ker ≤ t.ker := fun d hd => by
    have h2 : (d : F1) ∈ B.toSubgroup := (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val hd)
    have h3 : d ∈ Subtype.val ⁻¹' O := hB h2
    rwa [hOt] at h3
  let τ : φ.range →* Q := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨t, hk⟩
  have hτ : ∀ d : D, τ (φ.rangeRestrict d) = t d := fun d =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ d
  let W : Subgroup F1 := φ.range.comap (QuotientGroup.mk' B.toSubgroup)
  have hW : IsOpen (W : Set F1) := 
    (isOpen_discrete (φ.range : Set (F1 ⧸ B.toSubgroup))).preimage QuotientGroup.continuous_mk
  let U0 : Subgroup N := W.comap q
  have hU0 : IsOpen (U0 : Set N) := hW.preimage hq.1
  let U : Subgroup F := U0.map N.subtype
  have hU : IsOpen (U : Set F) := hN.isOpenMap_subtype_val _ hU0
  let ε : U0 ≃* U := U0.equivMapOfInjective N.subtype N.subtype_injective
  have hε : Continuous ε := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace U0 := isCompact_iff_compactSpace.1 (U0.isClosed_of_isOpen hU0).isCompact
  have hε' : Continuous ε.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := ε.toEquiv) hε
  let r0 : U0 →* W := (q.comp U0.subtype).codRestrict W fun u => u.2
  have hr0 : Continuous r0 := (hq.1.comp continuous_subtype_val).subtype_mk _
  have hrs : Function.Surjective r0 := fun w => by
    obtain ⟨u, hu⟩ := hq.2.1 w
    exact ⟨⟨u, show q u ∈ W from hu ▸ w.2⟩, Subtype.ext hu⟩
  let m : W →* φ.range := ((QuotientGroup.mk' B.toSubgroup).comp W.subtype).codRestrict _ fun w => w.2
  have hm : Continuous m := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  obtain ⟨s0, hs0l, hs0⟩ := ProLQuotients.gr_proj U e he hU P Q π hC.2.2.1 (τ.comp (m.comp (r0.comp ε.symm.toMonoidHom)))
    ((IsLocallyConstant.of_discrete τ).comp_continuous (hm.comp (hr0.comp hε')))
  let s1 : U0 →* P := s0.comp ε.toMonoidHom
  have hs1 : IsLocallyConstant s1 := hs0l.comp_continuous hε
  obtain ⟨a, ha⟩ := hP1 B.toSubgroup B.isOpen inferInstance
  obtain ⟨C, c1, c2, c3, c4⟩ := exists_open_normal_prime_pow_index_killed p hC.2.1 U0 (B.toSubgroup.comap q)
    (fun u hu => by
      change (QuotientGroup.mk' B.toSubgroup) (q u) ∈ φ.range
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (q u)).2 hu]; exact one_mem _) hU0 a
    (by rw [Subgroup.index_comap_of_surjective _ hq.2.1, ha]) s1 hs1
  have hk1 : r0.ker ≤ s1.ker := fun u hu => c4 u ((hq.2.2 u).1 (congrArg Subtype.val hu) C c1 c2 c3)
  let s2 : W →* P := r0.liftOfSurjective hrs ⟨s1, hk1⟩
  have hs2 : ∀ u : U0, s2 (r0 u) = s1 u := fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u
  have hq0 := hr0.isClosedMap.isQuotientMap hr0 hrs
  have hl2 : IsLocallyConstant s2 := fun S => hq0.isOpen_preimage.1 (by
    have : r0 ⁻¹' (s2 ⁻¹' S) = s1 ⁻¹' S := Set.ext fun u => by simp only [Set.mem_preimage, hs2]
    rw [this]; exact hs1 S)
  have hDW : D ≤ W := fun d hd => ⟨⟨d, hd⟩, rfl⟩
  refine ⟨s2.comp (Subgroup.inclusion hDW), hl2.comp_continuous (continuous_subtype_val.subtype_mk _), fun d => ?_⟩
  obtain ⟨u, hu⟩ := hrs (Subgroup.inclusion hDW d)
  change π (s2 (Subgroup.inclusion hDW d)) = _
  rw [← hu, hs2]
  change π (s0 (ε u)) = _
  rw [hs0, ← hτ]
  change τ (m (r0 (ε.symm (ε u)))) = _
  rw [ε.symm_apply_apply, hu]
  rfl

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
