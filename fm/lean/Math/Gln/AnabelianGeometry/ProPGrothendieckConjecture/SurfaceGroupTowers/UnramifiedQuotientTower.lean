import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SemilinearAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [T2Space Q]
  {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
omit [TopologicalSpace Q] [T2Space Q] in
theorem mem_act (π : GaM M →* Q) (hs : Function.Surjective π) : ∃ af : Q →* RingAut (CrossedProductExtension.Fx π),
    ∀ γ z, ((af (π γ) z : CrossedProductExtension.Fx π) : AlgebraicClosure M) = γ z := by
  have kp : ∀ (γ : GaM M) w, w ∈ CrossedProductExtension.Fx π → γ w ∈ CrossedProductExtension.Fx π := fun γ w hw δ => by
    have := hw ⟨γ⁻¹ * δ * γ, by simpa using π.normal_ker.conj_mem _ δ.2 γ⁻¹⟩
    have h2 := congrArg γ this
    change γ (γ.symm ((δ : GaM M) (γ w))) = _ at h2
    rwa [AlgEquiv.apply_symm_apply] at h2
  have ex : ∀ d, ∃ t : RingAut (CrossedProductExtension.Fx π), ∀ γ, π γ = d → ∀ z, ((t z : CrossedProductExtension.Fx π) : AlgebraicClosure M) = γ z := fun d => by
    obtain ⟨γ, rfl⟩ := hs d
    obtain ⟨t, ht⟩ := exists_ringAut_restrict_of_range_stable (algebraMap (CrossedProductExtension.Fx π) (AlgebraicClosure M)) γ.toRingEquiv fun w =>
      ⟨fun ⟨z, hz⟩ => ⟨⟨w, by simpa using kp γ⁻¹ (γ w) (by rw [show γ w = z from hz.symm]; exact z.2)⟩, rfl⟩,
        fun ⟨z, hz⟩ => ⟨⟨γ w, kp γ w (hz ▸ z.2)⟩, rfl⟩⟩
    refine ⟨t, fun γ' h z => (ht z).trans ?_⟩
    have := congrArg γ (z.2 ⟨γ⁻¹ * γ', by simp [h]⟩)
    change γ (γ.symm (γ' z)) = _ at this
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  choose f hf using ex
  refine ⟨MonoidHom.mk' f fun d e => ?_, fun γ => hf _ γ rfl⟩
  obtain ⟨γ, rfl⟩ := hs d
  obtain ⟨δ, rfl⟩ := hs e
  refine RingEquiv.ext fun z => Subtype.ext ?_
  rw [hf _ (γ * δ) (map_mul _ _ _)]
  show _ = ((f (π γ) (f (π δ) z) : CrossedProductExtension.Fx π) : AlgebraicClosure M)
  rw [hf _ γ rfl, hf _ δ rfl]
  rfl
theorem mem_tw (π : GaM M →* Q) (hc : Continuous π) (hs : Function.Surjective π)
    (hI : ∀ (V : Place k M) O δ, CurveSurfaceGroup.Ine V O δ → π δ = 1) : ∃ T : BranchedGaloisCover k Q, T.IsFreeOnPlacesWithGenus (FunctionFieldAdelesRiemannRoch.gen k M) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨af, h⟩ := mem_act π hs
  let a0 : GaM M →* RingAut (AlgebraicClosure M) := MulSemiringAction.toRingAut _ _
  let j : M →ₐ[k] AlgebraicClosure M := IsScalarTower.toAlgHom k M _
  have hL : ProfiniteSurfaceGroupLocal.Lin k a0 := ⟨fun f c => f.commutes (algebraMap k M c), fun z => stabilizer_isOpen_of_isIntegral z⟩
  have hF : ProfiniteSurfaceGroupLocal.Fix a0 j := fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).symm
  have hk : IsClosed (π.ker : Set (GaM M)) := isClosed_singleton.preimage hc
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hk.isCompact
  have hL' : ProfiniteSurfaceGroupLocal.Lin k (a0.comp π.ker.subtype) := ⟨fun f => hL.1 f, fun z => (hL.2 z).preimage continuous_subtype_val⟩
  let i : CrossedProductExtension.Fx π →ₐ[k] AlgebraicClosure M :=
    { toRingHom := algebraMap (CrossedProductExtension.Fx π) (AlgebraicClosure M), commutes' := fun _ => rfl }
  have hF' : ProfiniteSurfaceGroupLocal.Fix (a0.comp π.ker.subtype) i := fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨m, hm⟩ => by
    subst hm
    exact m.2⟩
  let j' : M →ₐ[k] CrossedProductExtension.Fx π := IsScalarTower.toAlgHom k M _
  have e : fx k af ⊤ = j'.fieldRange := by
    refine (congrArg (IntermediateField.adjoin k) (?_ : {z | ∀ d ∈ (⊤ : Subgroup Q), af d z = z} = (j'.fieldRange : Set _))).trans
      (IntermediateField.adjoin_self k _)
    refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := (hF z).1 fun γ => (h γ z).symm.trans (congrArg Subtype.val (hz _ trivial))
      exact ⟨m, Subtype.ext hm⟩
    · rintro ⟨m, rfl⟩ d -
      obtain ⟨γ, rfl⟩ := hs d
      exact Subtype.ext ((h γ _).trans (γ.commutes m))
  have gn : IsFunctionFieldOfGenus k (fx k af ⊤) (FunctionFieldAdelesRiemannRoch.gen k M) := by
    rw [e]
    exact ((genusBasicProperties_holds k M _ _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl k) (AlgEquiv.ofInjectiveField j').toRingEquiv
      (AlgEquiv.ofInjectiveField j').commutes _).2 rfl
  have fr : ∀ (O : Place k (CrossedProductExtension.Fx π)) d, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → d = 1 := fun O d hd => by
    obtain ⟨γ, rfl⟩ := hs d
    obtain ⟨o1, -, o3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ _ _ _ i hL' hF'
    obtain ⟨O', hO'⟩ := o1 O
    obtain ⟨V, hV⟩ := (ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ _ _ _ j hL hF).2.1 O'
    obtain ⟨f, hf⟩ := (o3 O' ⟨O'.1.comap (a0 γ).toRingHom, fun c => by
      show a0 γ _ ∈ O'.1
      rw [hL.1]
      exact O'.2.1 c, fun ht => O'.2.2 (eq_top_iff.2 fun z _ => by
        have : γ.symm z ∈ O'.1.comap (a0 γ).toRingHom := ht.ge (ValuationSubring.mem_top _)
        change γ (γ.symm z) ∈ O'.1 at this
        rwa [AlgEquiv.apply_symm_apply] at this)⟩).1 (ValuationSubring.ext _ _ fun z => by
      rw [hO', hd z, ← hO']
      show ((af (π γ) z : CrossedProductExtension.Fx π) : AlgebraicClosure M) ∈ O'.1 ↔ γ z ∈ O'.1
      rw [h])
    have := hI V O'.1 (γ * f) ⟨hV, hf⟩
    rwa [map_mul, show π f = 1 from f.2, mul_one] at this
  refine ⟨⟨CrossedProductExtension.Fx π, af, ⟨fun d c => ?_, fun z => ?_⟩, (injective_iff_map_eq_one _).2 fun d hd => ?_, ⟨_, gn⟩,
    ∅, fun O d h1 h2 => (h1 (fr O d h2)).elim⟩, gn, fr⟩
  · obtain ⟨γ, rfl⟩ := hs d
    exact Subtype.ext ((h γ _).trans (hL.1 γ c))
  · refine (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 ?_
    convert hL.2 z using 1
    exact Set.ext fun γ => ⟨fun hz => (h γ z).symm.trans (congrArg Subtype.val hz), fun hz => Subtype.ext ((h γ z).trans hz)⟩
  · obtain ⟨γ, rfl⟩ := hs d
    have : γ ∈ (IntermediateField.fixedField π.ker).fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => (h γ ⟨z, hz⟩).symm.trans (by rw [hd]; rfl)
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker, hk⟩] at this
end ProPGrothendieck
