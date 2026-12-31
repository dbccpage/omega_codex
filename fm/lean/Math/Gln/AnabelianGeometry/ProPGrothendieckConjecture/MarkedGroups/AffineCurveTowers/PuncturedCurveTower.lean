import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.PuncturedCurveTower

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Classical
variable {p : ℕ} {k Q M : Type} [Field k] [Group Q] [TopologicalSpace Q] [Field M] [Algebra k M] {S : Finset (Place k M)} {π : GaM M →* Q}
theorem mem_kernelFixedField_of_preserves_points (hπ : Grp p S π) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M) (a : M ≃+* M) (ha : ∀ m, Ψ (algebraMap M _ m) = algebraMap M (AlgebraicClosure M) (a m))
    (hc : ∀ c : k, ∃ c' : k, a (algebraMap k M c') = algebraMap k M c) (hV : ∀ V ∈ S, SurfaceActionWeightCriterion.PreservesValuationSubring₃ a V.1) (w : _) (hw : Ψ w ∈ CrossedProductExtension.Fx π) : w ∈ CrossedProductExtension.Fx π := by
  choose c0 hc0 using as_conj (M := M) Ψ fun z => ⟨a.symm z, by rw [ha]; simp⟩
  let c : GaM M →* GaM M := MonoidHom.mk' c0 fun γ δ => AlgEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := Ψ.surjective z
    rw [hc0, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc0, hc0]
  have hs : Function.Surjective c := fun δ => by
    obtain ⟨δ', h⟩ := as_conj (M := M) Ψ.symm (fun z => ⟨a z, by rw [← ha]; simp⟩) δ
    refine ⟨δ', AlgEquiv.ext fun z => ?_⟩
    have := hc0 δ' (Ψ.symm z)
    rw [h] at this
    show c0 δ' z = δ z
    simpa using this
  have hk : Continuous c := continuous_algEquiv_of_eventually_eq _ fun x z => by
    obtain ⟨w, rfl⟩ := Ψ.surjective z
    refine Filter.mem_of_superset ((isOpen_setOf_algEquiv_apply_eq w (x w)).mem_nhds rfl) fun y hy => ?_
    show c0 y (Ψ w) = c0 x (Ψ w)
    rw [hc0, hc0, show y w = x w from hy]
  refine fun γ => Ψ.injective ((hc0 γ w).symm.trans (hw ⟨c γ, (hπ.2.2 _).2 fun N hN hNo hi hU => ?_⟩))
  refine (hπ.2.2 γ).1 γ.2 (N.comap c) (hN.comap _) (hNo.preimage hk) (by rwa [Subgroup.index_comap_of_surjective _ hs]) fun U O δ hU' ⟨hO, hδ⟩ => ?_
  let W : Place k M := ⟨U.1.comap a.symm.toRingHom, fun r => by
    obtain ⟨r', hr⟩ := hc r
    show a.symm _ ∈ U.1
    rw [← hr, a.symm_apply_apply]
    exact U.2.1 _, fun h => U.2.2 (eq_top_iff.2 fun z _ => by
      obtain ⟨z, rfl⟩ := a.symm.surjective z
      exact h.ge (ValuationSubring.mem_top z))⟩
  refine hU W (O.comap Ψ.symm.toRingHom) (c δ) (fun h => hU' ((show W = U from Subtype.ext (ValuationSubring.ext _ _ fun z => ?_)) ▸ h)) ⟨ValuationSubring.ext _ _ fun z => ?_, fun z => ?_⟩
  · rw [← hV W h]
    show a.symm (a z) ∈ U.1 ↔ _
    rw [a.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := a.surjective z
    show Ψ.symm (algebraMap M _ (a z)) ∈ O ↔ a.symm (a z) ∈ U.1
    rw [← ha, Ψ.symm_apply_apply, a.symm_apply_apply, ← hO]
    rfl
  · obtain ⟨z, rfl⟩ := Ψ.surjective z
    show Ψ.symm (Ψ z) ∈ O ↔ Ψ.symm (c0 δ (Ψ z)) ∈ O
    rw [hc0, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
    exact hδ z
theorem exists_lift_to_algebraicClosure_preserving_base (hπ : Grp p S π) (σ : k ≃+* k) (θ : RingAut M) (hθ : ∀ c, θ (algebraMap k M c) = algebraMap k M (σ c)) (hV : ∀ V ∈ S, SurfaceActionWeightCriterion.PreservesValuationSubring₃ θ V.1) : ∃ τ : RingAut (CrossedProductExtension.Fx π),
    (∀ z, τ (algebraMap M _ z) = algebraMap M _ (θ z)) ∧ ∀ z, (τ z).1 ∈ Set.range (algebraMap M (AlgebraicClosure M)) ↔ z.1 ∈ Set.range (algebraMap M (AlgebraicClosure M)) := by
  have hΨ := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure M) (AlgebraicClosure M) θ
  generalize IsAlgClosure.equivOfEquiv (AlgebraicClosure M) (AlgebraicClosure M) θ = Ψ at hΨ
  obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_range (algebraMap (CrossedProductExtension.Fx π) _) Ψ fun w => ⟨fun ⟨z, hz⟩ => ⟨⟨w, mem_kernelFixedField_of_preserves_points hπ Ψ θ hΨ (fun c => ⟨σ.symm c, by rw [hθ]; simp⟩) hV w (by rw [← hz]; exact z.2)⟩, rfl⟩,
    fun ⟨z, hz⟩ => ⟨⟨Ψ w, mem_kernelFixedField_of_preserves_points hπ Ψ.symm θ.symm (fun m => by rw [Ψ.symm_apply_eq, hΨ]; simp) (fun c => ⟨σ c, by rw [← hθ]; simp⟩)
      (fun V h z => by rw [← hV V h]; simp) _ (by rw [Ψ.symm_apply_apply, ← hz]; exact z.2)⟩, rfl⟩⟩
  exact ⟨τ, fun z => Subtype.ext ((hτ _).trans (hΨ z)), fun z => by rw [show (τ z).1 = Ψ z from hτ z, mem_range_iff_of_ringAut_lift _ Ψ θ hΨ]⟩
def placeOfValuationSubringOver {V : Place k M} {O : ValuationSubring (AlgebraicClosure M)} (hO : O.comap (algebraMap M _) = V.1) : Place k (AlgebraicClosure M) :=
  ⟨O, fun c => hO.ge (V.2.1 c), fun ht => V.2.2 (eq_top_iff.2 fun _ _ => hO.le (ht.ge (ValuationSubring.mem_top _)))⟩
variable [CharZero k]
theorem exists_galois_conj_valuationSubring_of_comap_eq {V : Place k M} {O O' : ValuationSubring (AlgebraicClosure M)} (h : O.comap (algebraMap M _) = V.1) (h' : O'.comap (algebraMap M _) = V.1) :
    ∃ γ : GaM M, ∀ z, z ∈ O ↔ γ z ∈ O' := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let a0 : GaM M →* RingAut (AlgebraicClosure M) := MulSemiringAction.toRingAut _ _
  let j : M →ₐ[k] AlgebraicClosure M := IsScalarTower.toAlgHom k M _
  have hL : ProfiniteSurfaceGroupLocal.Lin k a0 := ⟨fun f c => f.commutes (algebraMap k M c), fun z => stabilizer_isOpen_of_isIntegral z⟩
  have hF : ProfiniteSurfaceGroupLocal.Fix a0 j := fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).symm
  exact ((ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ _ _ _ j hL hF).2.2 (placeOfValuationSubringOver h) (placeOfValuationSubringOver h')).1 (h.trans h'.symm)
variable [IsAlgClosed k] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M]
theorem exists_tower_isRamifiedOnlyAtMarks (hπ : Grp p S π) : ∃ (T : BranchedGaloisCover k Q) (ι : T.KK →ₐ[k] AlgebraicClosure M) (μ : M ≃ₐ[k] fx k T.af ⊤), (∀ γ z, ι (T.af (π γ) z) = γ (ι z)) ∧
    (∀ w, (∃ z, ι z = w) ↔ ∀ γ, π γ = 1 → γ w = w) ∧ (∀ z, ι (μ z) = algebraMap M _ z) ∧
    ∀ (I : Type) (V : I → Place k M) (O : I → ValuationSubring (AlgebraicClosure M)) (x : I → Q), (∀ W, W ∈ S ↔ ∃ c, V c = W) →
      (∀ c, (O c).comap (algebraMap M _) = (V c).1 ∧ ∀ f, (∃ γ, Ine (V c) (O c) γ ∧ π γ = f) ↔ f ∈ Cyc (x c)) →
      ∃ P, IsRamifiedOnlyAtMarks T x P ∧ (∀ c z, z ∈ (P c).1 ↔ ι z ∈ O c) ∧ ((∀ c, x c ≠ 1) → Kx T) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have ⟨hc, hs, _⟩ := hπ
  obtain ⟨af, h⟩ := mem_act π hs
  let a0 : GaM M →* RingAut (AlgebraicClosure M) := MulSemiringAction.toRingAut _ _
  let j : M →ₐ[k] AlgebraicClosure M := IsScalarTower.toAlgHom k M _
  have hL : ProfiniteSurfaceGroupLocal.Lin k a0 := ⟨fun f c => f.commutes (algebraMap k M c), fun z => stabilizer_isOpen_of_isIntegral z⟩
  have hF : ProfiniteSurfaceGroupLocal.Fix a0 j := fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).symm
  have hk : IsClosed (π.ker : Set (GaM M)) := isClosed_singleton.preimage hc
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hk.isCompact
  have hL' : ProfiniteSurfaceGroupLocal.Lin k (a0.comp π.ker.subtype) := ⟨fun f => hL.1 f, fun z => (hL.2 z).preimage continuous_subtype_val⟩
  let i : CrossedProductExtension.Fx π →ₐ[k] AlgebraicClosure M := { toRingHom := algebraMap (CrossedProductExtension.Fx π) (AlgebraicClosure M), commutes' := fun _ => rfl }
  have hF' : ProfiniteSurfaceGroupLocal.Fix (a0.comp π.ker.subtype) i := fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.2⟩
  let j' : M →ₐ[k] CrossedProductExtension.Fx π := IsScalarTower.toAlgHom k M _
  have fi : ∀ z, (∀ d, af d z = z) ↔ z.1 ∈ Set.range (algebraMap M (AlgebraicClosure M)) := fun z =>
    hs.forall.trans ((forall_congr' fun γ => by rw [Subtype.ext_iff, h]; rfl).trans (hF z))
  have e : fx k af ⊤ = j'.fieldRange := (congrArg (IntermediateField.adjoin k) (show {z | ∀ d ∈ (⊤ : Subgroup Q), af d z = z} = (j'.fieldRange : Set _) from Set.ext fun z => ⟨fun hz => ((fi z).1 fun d => hz d trivial).imp fun _ => Subtype.ext,
    fun ⟨m, hm⟩ d _ => (fi z).2 ⟨m, congrArg Subtype.val hm⟩ d⟩)).trans (IntermediateField.adjoin_self k _)
  have gn : IsFunctionFieldOfGenus k (fx k af ⊤) (FunctionFieldAdelesRiemannRoch.gen k M) := by
    rw [e]
    exact ((genusBasicProperties_holds k M _ _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl k) (AlgEquiv.ofInjectiveField j').toRingEquiv (AlgEquiv.ofInjectiveField j').commutes _).2 rfl
  obtain ⟨o1, o2, o3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ _ _ _ i hL' hF'
  obtain ⟨u1, u2, u3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ _ _ _ j hL hF
  have mv : ∀ {A B : Place k (AlgebraicClosure M)} {C D : Place k (CrossedProductExtension.Fx π)}, A.1.comap (i : _ →+* _) = C.1 → B.1.comap (i : _ →+* _) = D.1 → ∀ γ,
      ProfiniteSurfaceGroupLocal.MapsPlaceTo af (π γ) C D ↔ ∀ z : CrossedProductExtension.Fx π, z.1 ∈ A.1 ↔ γ z ∈ B.1 := fun hA hB γ => forall_congr' fun z => by rw [← hA, ← hB, ← h]; rfl
  have st : ∀ {A : Place k (AlgebraicClosure M)} {C : Place k (CrossedProductExtension.Fx π)}, A.1.comap (i : _ →+* _) = C.1 → ∀ d, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d C C → ∃ γ, ProfiniteSurfaceGroupLocal.MapsPlaceTo a0 γ A A ∧ π γ = d := fun {A C} hA d hd => by
    obtain ⟨γ, rfl⟩ := hs d
    obtain ⟨f, hf⟩ := (o3 A ⟨A.1.comap (a0 γ).toRingHom, fun c => by
      show a0 γ _ ∈ A.1
      rw [hL.1]
      exact A.2.1 c, fun ht => A.2.2 (eq_top_iff.2 fun z _ => by
        obtain ⟨z, rfl⟩ := γ.surjective z
        exact ht.ge (ValuationSubring.mem_top z))⟩).1 (ValuationSubring.ext _ _ ((mv hA hA γ).1 hd))
    exact ⟨γ * f, hf, by rw [map_mul, show π f = 1 from f.2, mul_one]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : M ≃ₐ[k] fx k af ⊤, ∀ z, (μ z).1 = algebraMap M _ z := ⟨(AlgEquiv.ofInjectiveField j').trans (IntermediateField.equivOfEq e.symm), fun _ => rfl⟩
  have op : ∀ z, IsOpen {f | af f z = z} := fun z => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 (by
    convert hL.2 z using 1
    exact Set.ext fun γ => ⟨fun hz => (h γ z).symm.trans (congrArg Subtype.val hz), fun hz => Subtype.ext ((h γ z).trans hz)⟩)
  have ij : Function.Injective af := (injective_iff_map_eq_one _).2 fun d hd => by
    obtain ⟨γ, rfl⟩ := hs d
    have : γ ∈ (IntermediateField.fixedField π.ker).fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => (h γ ⟨z, hz⟩).symm.trans (by rw [hd]; rfl)
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker, hk⟩] at this
  have ra : ∀ (O : Place k (CrossedProductExtension.Fx π)) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ W ∈ S, ∀ (A : Place k (AlgebraicClosure M)) (C : Place k (CrossedProductExtension.Fx π)),
      A.1.comap (j : _ →+* _) = W.1 → A.1.comap (i : _ →+* _) = C.1 → ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f C O := fun O d h1 hd => by
    obtain ⟨B, hB⟩ := o1 O
    obtain ⟨W, hW⟩ := u2 B
    obtain ⟨γ, hγ, rfl⟩ := st hB d hd
    refine ⟨W, by_contra fun hn => h1 ((hπ.2.2 γ).2 fun N _ _ _ hN => hN W B.1 γ hn ⟨hW, hγ⟩), fun A C hA hC => ?_⟩
    obtain ⟨f, hf⟩ := (u3 A B).1 (hA.trans hW.symm)
    exact ⟨π f, (mv hC hB f).2 fun z => hf z⟩
  have kx : ∀ (σ : k ≃+* k) (θ : RingAut (fx k af ⊤)), (∀ a, θ (algebraMap k _ a) = algebraMap k _ (σ a)) → (∀ W ∈ S, ∀ z w, μ w = θ (μ z) → (w ∈ W.1 ↔ z ∈ W.1)) →
      ∃ (τ : RingAut (CrossedProductExtension.Fx π)) (κ : MulAut Q), (∀ c, τ (algebraMap k _ c) = algebraMap k _ (σ c)) ∧ (∀ d z, τ (af d z) = af (κ d) (τ z)) ∧ ∀ z : fx k af ⊤, τ z.1 = (θ z).1 := fun σ θ hθ hK => by
    obtain ⟨θ', h'⟩ : ∃ θ' : RingAut M, ∀ z, μ (θ' z) = θ (μ z) := ⟨μ.toRingEquiv.trans (θ.trans μ.toRingEquiv.symm), fun z => μ.apply_symm_apply _⟩
    have hθ' : ∀ c, θ' (algebraMap k M c) = algebraMap k M (σ c) := fun c => μ.injective (by rw [h', μ.commutes, μ.commutes]; exact hθ c)
    exact (exists_lift_to_algebraicClosure_preserving_base hπ σ θ' hθ' fun W hW z => hK W hW z _ (h' z)).elim fun τ h5 => (exists_mulAut_of_preserves_fixedField ij op τ fun z => by rw [fi, fi, h5.2]).elim fun κ hκ =>
      ⟨τ, κ, fun c => (h5.1 (algebraMap k M c)).trans (by rw [hθ']; rfl), hκ, μ.surjective.forall.2 fun z =>
        (congrArg τ (hμ z)).trans ((h5.1 z).trans ((hμ _).symm.trans (congrArg Subtype.val (h' z))))⟩
  choose up hup using u1
  choose dn hdn using o2
  have pn : ∀ (I : Type) (V : I → Place k M) (O : I → ValuationSubring (AlgebraicClosure M)) (x : I → Q), (∀ W, W ∈ S ↔ ∃ c, V c = W) →
      (∀ c, (O c).comap (algebraMap M _) = (V c).1 ∧ ∀ f, (∃ γ, Ine (V c) (O c) γ ∧ π γ = f) ↔ f ∈ Cyc (x c)) →
      ∃ P : I → Place k (CrossedProductExtension.Fx π), ((∀ c d, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d (P c) (P c) ↔ d ∈ Cyc (x c)) ∧ ∀ (O : Place k (CrossedProductExtension.Fx π)) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ c f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f (P c) O) ∧
        (∀ c z, z ∈ (P c).1 ↔ i z ∈ O c) ∧ ∀ c z, (μ z).1 ∈ (P c).1 ↔ z ∈ (V c).1 := fun I V O x hS hO => by
    have hP := fun c => hdn (placeOfValuationSubringOver (hO c).1)
    refine ⟨fun c => dn (placeOfValuationSubringOver (hO c).1), ⟨fun c d => Iff.trans ⟨fun hd => (st (hP c) d hd).imp fun γ h => ⟨⟨(hO c).1, h.1⟩, h.2⟩, ?_⟩ ((hO c).2 d), fun C d h1 h2 => ?_⟩,
      fun c z => (SetLike.ext_iff.1 (hP c) _).symm, fun c z => ?_⟩
    · rintro ⟨γ, h, rfl⟩
      exact (mv (hP c) (hP c) γ).2 fun z => h.2 z
    · obtain ⟨W, hW, h3⟩ := ra C d h1 h2
      obtain ⟨c, rfl⟩ := (hS W).1 hW
      exact ⟨c, h3 _ _ (hO c).1 (hP c)⟩
    · rw [hμ]
      exact (SetLike.ext_iff.1 (hP c) _).symm.trans (SetLike.ext_iff.1 (hO c).1 z)
  have rg : ∀ w, (∃ z, i z = w) ↔ ∀ γ, π γ = 1 → γ w = w := fun w => ⟨by
    rintro ⟨z, rfl⟩ γ hγ
    exact z.2 ⟨γ, hγ⟩, fun hw => ⟨⟨w, fun γ => hw γ γ.2⟩, rfl⟩⟩
  exact ⟨⟨CrossedProductExtension.Fx π, af, ⟨fun d c => (fi _).2 ⟨algebraMap k M c, rfl⟩ d, op⟩, ij, ⟨_, gn⟩, S.image (dn ∘ up), fun O d h1 h2 => (ra O d h1 h2).elim fun W hW =>
    ⟨_, Finset.mem_image_of_mem _ hW.1, hW.2 _ _ (hup W) (hdn _)⟩⟩, i, μ, h, rg, fun z => congrArg i (hμ z), fun I V O x hS hO => (pn I V O x hS hO).imp fun P hP =>
      ⟨hP.1, hP.2.1, fun hx σ θ hθ hK => (kx σ θ hθ fun W hW z w e => ((hS W).1 hW).elim fun c hc => hc ▸ (hP.2.2 c w).symm.trans (Iff.trans
        (iff_of_eq (congrArg (fun y : fx k af ⊤ => y.1 ∈ (P c).1) e)) ((hK _ _ (hx c) ((hP.1.1 c _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))) _).trans (hP.2.2 c z)))).imp fun τ =>
          Exists.imp fun κ h => ⟨⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩, h.2.2⟩⟩⟩
end ProPGrothendieck.MarkedSurfaceGroups
