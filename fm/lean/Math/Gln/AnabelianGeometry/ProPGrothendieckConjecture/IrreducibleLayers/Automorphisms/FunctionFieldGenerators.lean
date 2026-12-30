import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.GeometricPart

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
theorem exists_function_field_equivariant_embedding {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {k K Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {M : IntermediateField K Ω} (η : k →+* Qb p) (ι : k ≃+* algebraicClosure K Ω) {h : ProPGrothendieck.Ge M →* Y.Q} (hC : Cv M ∅) (hq : IsStableUnramifiedProPQuotient M ∅ p h) (hk : h.ker = MaxProPUnramifiedKernel M ∅ p) :
    ∃ (T : BranchedGaloisCover k Y.Q) (ε : T.KK →+* Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ c, ε (algebraMap _ _ c) = ι c) ∧ (∀ u z, ε (T.af (h u) z) = u.1 (ε z)) ∧
      (∀ s : Ω ≃ₐ[M] Ω, ∃ τ : RingAut T.KK, ∀ z, ε (τ z) = s (ε z)) ∧ ∀ x ∈ M, ∃ z, ε z = x := by
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨⟨T0, e, hR⟩, -, h1⟩ := br1_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq
  have h2 := (gk_holds p K Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd hC Y.sf hq ⟨η.comp ι.symm⟩ T0 e hR).2 hk
  obtain ⟨T, J, hJ⟩ := bcx_holds _ k Y.Q (ι.symm : _ →+* _) T0
  have h3 : ∀ c, J (algebraMap _ _ (ι c)) = algebraMap _ _ c := fun c => (hJ.cst _).trans (congrArg _ (ι.symm_apply_apply c))
  have h4 : Function.Surjective J := fun z => by
    have : adjoin k (Set.range J) ≤ J.fieldRange.toIntermediateField fun c => ⟨_, h3 c⟩ := adjoin_le_iff.2 fun _ h => h
    exact this (hJ.gen ▸ mem_top)
  let J' := RingEquiv.ofBijective J ⟨J.injective, h4⟩
  have h5 : ∀ z, J'.symm (J z) = z := J'.symm_apply_apply
  refine ⟨T, e.toRingHom.comp J'.symm.toRingHom, ((glu_holds₂ _ k Y.Q _ T0 T0 T T J J hJ hJ).2.2.2.2 _).1 h2, fun c => ?_, fun u z => ?_, fun s => ?_, fun x m => ?_⟩
  · show e (J'.symm _) = _
    rw [← h3, h5, e.commutes]
    rfl
  · obtain ⟨z, rfl⟩ := h4 z
    show e (J'.symm _) = u.1 (e (J'.symm _))
    rw [← hJ.eqv, h5, h5, hR.2]
  · obtain ⟨-, τ, -, -, h6, -⟩ := h1 T0 e hR s
    exact ⟨(J'.symm.trans τ).trans J', fun z => (congrArg e (J'.symm_apply_apply _)).trans (h6 _)⟩
  · obtain ⟨z, rfl⟩ := (hR.1 x).2 fun s _ => s.1.commutes ⟨x, m⟩
    exact ⟨J z, congrArg e (h5 z)⟩
theorem curve_group_fixes_function_field_generators : OpenSubgroupCriterionThirdCase.ForAllGaloisActions fun p _ Y k _ _ _ _ _ _ _ _ _ π κ => SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π → ∃ (T : BranchedGaloisCover k Y.Q) (B : Finset T.KK), T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin k B = fx k T.af ⊤ ∧ ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) B := by
  rintro p _ Y k _ _ _ F E _ _ _ _ _ _ _ _ j π κ - - ⟨η⟩ j1 j2 - - j3 j4 ⟨Ω, _, _, _, M, θ, i, hC, ic, is, ik, ie⟩
  classical
  have : CharZero F := (algebraMap F k).charZero
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have hn := Ge_normal₃ M
  obtain ⟨h, hh, h1, h2, h3⟩ := exists_geometric_surjective_hom j1 j2 j3 ic is ik ie
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨T, ε, t1, t2, t3, t4, t5⟩ := exists_function_field_equivariant_embedding Y η ι.toRingEquiv hC ⟨h1, h2, h3.ge, h3 ▸ normal_map_Nu M ∅ p⟩ h3
  replace t2 : ∀ c, ε (algebraMap _ _ c) = θ c := fun c => (t2 c).trans (hι c)
  obtain ⟨S, hS⟩ := hC.1
  have hB : ∀ (s : Ω ≃ₐ[M] Ω), ∀ z ∈ S.preimage ε ε.injective.injOn, s (ε z) = ε z := fun s z m =>
    s.commutes ⟨_, hS ▸ subset_adjoin _ _ (Finset.mem_preimage.1 m)⟩
  refine ⟨T, S.preimage ε ε.injective.injOn, t1, le_antisymm (adjoin_le_iff.2 fun z m => (tower_mem_fixedField_top_iff T z).2 (h2.forall.2 fun u => ε.injective ((t3 u z).trans (hB _ z m)))) fun z m => ?_, fun e => ?_⟩
  · let N := (adjoin k (S.preimage ε ε.injective.injOn : Set T.KK)).toSubfield.map ε
    have a1 : ∀ c, θ c ∈ N := fun c => ⟨_, IntermediateField.algebraMap_mem _ c, t2 c⟩
    have a2 : M ≤ N.toIntermediateField fun c => θ.commutes c ▸ a1 _ := hS.ge.trans (adjoin_le_iff.2 fun x o => by
      obtain ⟨w, rfl⟩ := t5 x (hS ▸ subset_adjoin _ _ o)
      exact ⟨w, subset_adjoin _ _ (Finset.mem_preimage.2 o), rfl⟩)
    let N' : IntermediateField M Ω := N.toIntermediateField fun c => a2 c.2
    have : ε z ∈ fixedField N'.fixingSubgroup := (mem_fixedField_iff _ _).2 fun s o => by
      have g : s ∈ ProPGrothendieck.Ge M := (mem_Ge_iff_fixes_algebraic M s).2 fun x hx => by
        have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 o _ (a1 (ι.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩))
        simpa [← hι] using this
      exact (t3 ⟨s, g⟩ z).symm.trans (by rw [(tower_mem_fixedField_top_iff T z).1 m])
    rw [InfiniteGalois.fixedField_fixingSubgroup] at this
    obtain ⟨w, o, r⟩ := this
    exact ε.injective r ▸ o
  obtain ⟨s, rfl⟩ := is e
  obtain ⟨τ, hτ⟩ := t4 s
  refine ⟨τ, fun c => ε.injective ?_, fun d z => ε.injective ?_, fun z m => ε.injective ((hτ z).trans (hB s z m))⟩
  · rw [hτ, t2, t2, ie]
  · obtain ⟨v, rfl⟩ := h2 d
    have : κ (i s) (h v) = h ⟨s * v.1 * s⁻¹, hn.conj_mem _ v.2 s⟩ := j2 (by simp [j4, hh])
    rw [hτ, t3, this, t3, hτ]
    simp
end ProPGrothendieck.IR
