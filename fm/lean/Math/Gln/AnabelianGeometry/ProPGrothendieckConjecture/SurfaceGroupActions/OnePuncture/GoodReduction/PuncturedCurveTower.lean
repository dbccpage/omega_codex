import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.UnramifiedQuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.AutomorphismLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {p : ℕ} {k Q M : Type} [Field k] [Group Q] [TopologicalSpace Q] [Field M] [Algebra k M] {V : Place k M} {π : GaM M →* Q}
theorem mem_kernel_fixedField_of_fixes_point (hπ : Grp p {V} π) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M) (a : M ≃+* M) (ha : ∀ m, Ψ (algebraMap M _ m) = algebraMap M (AlgebraicClosure M) (a m))
    (hc : ∀ c : k, ∃ c' : k, a (algebraMap k M c') = algebraMap k M c) (hV : PreservesValuationSubring₃ a V.1) (w : _) (hw : Ψ w ∈ CrossedProductExtension.Fx π) : w ∈ CrossedProductExtension.Fx π := by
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
  refine hU W (O.comap Ψ.symm.toRingHom) (c δ) (fun h => hU' (Finset.mem_singleton.2 (Subtype.ext (ValuationSubring.ext _ _ fun z => ?_)))) ⟨ValuationSubring.ext _ _ fun z => ?_, fun z => ?_⟩
  · rw [← hV, ← Finset.mem_singleton.1 h]
    show _ ↔ a.symm (a z) ∈ U.1
    rw [a.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := a.surjective z
    show Ψ.symm (algebraMap M _ (a z)) ∈ O ↔ a.symm (a z) ∈ U.1
    rw [← ha, Ψ.symm_apply_apply, a.symm_apply_apply, ← hO]
    rfl
  · obtain ⟨z, rfl⟩ := Ψ.surjective z
    show Ψ.symm (Ψ z) ∈ O ↔ Ψ.symm (c0 δ (Ψ z)) ∈ O
    rw [hc0, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
    exact hδ z
theorem exists_lift_preserving_range_algebraMap (hπ : Grp p {V} π) (σ : k ≃+* k) (θ : RingAut M) (hθ : ∀ c, θ (algebraMap k M c) = algebraMap k M (σ c)) (hV : PreservesValuationSubring₃ θ V.1) : ∃ τ : RingAut (CrossedProductExtension.Fx π),
    (∀ z, τ (algebraMap M _ z) = algebraMap M _ (θ z)) ∧ ∀ z, (τ z).1 ∈ Set.range (algebraMap M (AlgebraicClosure M)) ↔ z.1 ∈ Set.range (algebraMap M (AlgebraicClosure M)) := by
  have hΨ := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure M) (AlgebraicClosure M) θ
  generalize IsAlgClosure.equivOfEquiv (AlgebraicClosure M) (AlgebraicClosure M) θ = Ψ at hΨ
  obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_range (algebraMap (CrossedProductExtension.Fx π) _) Ψ fun w => ⟨fun ⟨z, hz⟩ => ⟨⟨w, mem_kernel_fixedField_of_fixes_point hπ Ψ θ hΨ (fun c => ⟨σ.symm c, by rw [hθ]; simp⟩) hV w (by rw [← hz]; exact z.2)⟩, rfl⟩,
    fun ⟨z, hz⟩ => ⟨⟨Ψ w, mem_kernel_fixedField_of_fixes_point hπ Ψ.symm θ.symm (fun m => by rw [Ψ.symm_apply_eq, hΨ]; simp) (fun c => ⟨σ c, by rw [← hθ]; simp⟩)
      (fun z => by rw [← hV]; simp) _ (by rw [Ψ.symm_apply_apply, ← hz]; exact z.2)⟩, rfl⟩⟩
  exact ⟨τ, fun z => Subtype.ext ((hτ _).trans (hΨ z)), fun z => by rw [show (τ z).1 = Ψ z from hτ z, mem_range_iff_of_ringAut_lift _ Ψ θ hΨ]⟩
variable [CharZero k] [IsAlgClosed k] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M]
omit [CompactSpace Q] in
theorem inertia_image_iff_mem_cyclic_relator [Fact p.Prime] (ι : k →+* Qb p) (hπ : Grp p {V} π) : ∃ (a b : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → Q) (O : ValuationSubring (AlgebraicClosure M)),
    (∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α β : _ → P, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β) ∧
    O.comap (algebraMap M _) = V.1 ∧ ∀ f, (∃ γ, Ine V O γ ∧ π γ = f) ↔ f ∈ Cyc (rel a b) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) {V}
  obtain ⟨α, β, x, -, hE, hI, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E 1 (fun _ => V) {V} ρ (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective)
    ⟨Function.injective_of_subsingleton _, fun W => by simp [eq_comm]⟩ ⟨hc, hs, hk⟩
  obtain ⟨q, hq, hqπ⟩ := as_lift ρ π hc hs hπ.1 fun γ h => (hπ.2.2 γ).2 fun N h1 h2 _ h4 => (hk γ).1 h N h1 h2 h4
  have hx : ∀ {P : Type} [Group P] (t : E →* P) c, t (x c) = (rel (t ∘ α) (t ∘ β))⁻¹ := fun t c => by
    have := congrArg t hE.1
    rw [as_rel_map, map_one, CuspedSurfaceGroupWeights.rel, List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Subsingleton.elim 0 c] at this
    exact eq_inv_of_mul_eq_one_right this
  obtain ⟨O, hO, hI⟩ := hI 0
  refine ⟨q ∘ α, q ∘ β, O, fun P _ _ hP a b => ?_, hO, fun f => ?_⟩
  · obtain ⟨t, ⟨h1, h2, h3, -⟩, hu⟩ := hE.2 P a b (fun _ => (rel a b)⁻¹) (by simp [CuspedSurfaceGroupWeights.rel, rel])
    let : TopologicalSpace P := ⊥
    have : DiscreteTopology P := ⟨rfl⟩
    have hl : IsLocallyConstant (t.comp ρ) := h1.comp_continuous hc
    obtain ⟨s, hsc, hsπ⟩ := as_lift π (t.comp ρ) hπ.1 hπ.2.1 hl.continuous fun γ h => eq_one_of_kills_inertia_of_mem_unramifiedKernel hP _ hl (fun V O δ hV hδ => by
      rw [MonoidHom.comp_apply, (hk δ).2 fun N _ _ h4 => h4 V O δ hV hδ, map_one]) ((hπ.2.2 γ).1 h)
    have hst : ∀ y, s (q y) = t y := fun y => by
      obtain ⟨γ, rfl⟩ := hs y
      rw [hqπ, hsπ]; rfl
    refine ⟨s, ⟨(IsLocallyConstant.iff_continuous _).2 hsc, funext fun i => (hst _).trans (h2 i), funext fun i => (hst _).trans (h3 i)⟩, ?_⟩
    rintro s' ⟨k1, rfl, rfl⟩
    have e := hu (s'.comp q) ⟨k1.comp_continuous hq, fun _ => rfl, fun _ => rfl, hx _⟩
    ext y
    obtain ⟨γ, rfl⟩ := hπ.2.1 y
    rw [← hqπ, hst, ← e]; rfl
  · rw [Cyc, ← Subgroup.zpowers_inv, ← hx q 0, ← Cyc, ← CurveGroupType.Cv.procyclic_map_of_compact q hq]
    exact ⟨fun ⟨γ, h, e⟩ => ⟨ρ γ, (hI _).1 ⟨γ, h, rfl⟩, (hqπ γ).trans e⟩, fun ⟨y, h, e⟩ => ((hI y).2 h).imp fun γ h => ⟨h.1, by rw [← hqπ, h.2, e]⟩⟩
theorem exists_tower_automorphism_over (hπ : Grp p {V} π) {O₀ : ValuationSubring (AlgebraicClosure M)} (hO : O₀.comap (algebraMap M _) = V.1) {x : Q} (hx : ∀ f, (∃ γ, Ine V O₀ γ ∧ π γ = f) ↔ f ∈ Cyc x) :
    ∃ (T : BranchedGaloisCover k Q) (P : _) (μ : M ≃ₐ[k] fx k T.af ⊤), IsRamifiedOnlyAtPuncture T (FunctionFieldAdelesRiemannRoch.gen k M) x P ∧ (∀ z, (μ z).1 ∈ P.1 ↔ z ∈ V.1) ∧
    ∀ (σ : k ≃+* k) (θ : RingAut M), (∀ c, θ (algebraMap k M c) = algebraMap k M (σ c)) → PreservesValuationSubring₃ θ V.1 → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ ∀ z, τ (μ z) = μ (θ z) := by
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
  obtain ⟨-, u2, u3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ _ _ _ j hL hF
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
  let A : Place k (AlgebraicClosure M) := ⟨O₀, fun c => hO.ge (V.2.1 c), fun ht => V.2.2 (eq_top_iff.2 fun z _ => hO.le (ht.ge (ValuationSubring.mem_top _)))⟩
  obtain ⟨P, hP⟩ := o2 A
  have pm : ∀ z, algebraMap M _ z ∈ P.1 ↔ z ∈ V.1 := fun z => (SetLike.ext_iff.1 hP _).symm.trans (SetLike.ext_iff.1 hO z)
  have cy : ∀ d, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d P P ↔ d ∈ Cyc x := fun d => Iff.trans ⟨fun hd => (st hP d hd).imp fun γ h => ⟨⟨hO, h.1⟩, h.2⟩, by
    rintro ⟨γ, h, rfl⟩
    exact (mv hP hP γ).2 fun z => h.2 z⟩ (hx d)
  obtain ⟨μ, hμ⟩ : ∃ μ : M ≃ₐ[k] fx k af ⊤, ∀ z, (μ z).1 = algebraMap M _ z := ⟨(AlgEquiv.ofInjectiveField j').trans (IntermediateField.equivOfEq e.symm), fun _ => rfl⟩
  have ra : ∀ (O : Place k (CrossedProductExtension.Fx π)) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f P O := fun O d h1 hd => by
    obtain ⟨B, hB⟩ := o1 O
    obtain ⟨W, hW⟩ := u2 B
    obtain ⟨γ, hγ, rfl⟩ := st hB d hd
    obtain rfl : W = V := by_contra fun hn => h1 ((hπ.2.2 γ).2 fun N _ _ _ hN => hN W B.1 γ (mt Finset.mem_singleton.1 hn) ⟨hW, hγ⟩)
    obtain ⟨f, hf⟩ := (u3 A B).1 (hO.trans hW.symm)
    exact ⟨π f, (mv hP hB f).2 fun z => hf z⟩
  have op : ∀ z, IsOpen {f | af f z = z} := fun z => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 (by
    convert hL.2 z using 1
    exact Set.ext fun γ => ⟨fun hz => (h γ z).symm.trans (congrArg Subtype.val hz), fun hz => Subtype.ext ((h γ z).trans hz)⟩)
  have ij : Function.Injective af := (injective_iff_map_eq_one _).2 fun d hd => by
    obtain ⟨γ, rfl⟩ := hs d
    have : γ ∈ (IntermediateField.fixedField π.ker).fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => (h γ ⟨z, hz⟩).symm.trans (by rw [hd]; rfl)
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker, hk⟩] at this
  refine ⟨⟨CrossedProductExtension.Fx π, af, ⟨fun d c => (fi _).2 ⟨algebraMap k M c, rfl⟩ d, op⟩, ij, ⟨_, gn⟩, {P}, fun O d h1 h2 => ⟨P, Finset.mem_singleton_self P, ra O d h1 h2⟩⟩, P,
    μ, ⟨gn, cy, ra⟩, fun z => (hμ z).symm ▸ pm z, fun σ θ hθ hV => ?_⟩
  exact (exists_lift_preserving_range_algebraMap hπ σ θ hθ hV).elim fun τ h5 => (exists_mulAut_of_preserves_fixedField ij op τ fun z => by rw [fi, fi, h5.2]).elim fun κ hκ =>
    ⟨τ, κ, ⟨fun c => (h5.1 (algebraMap k M c)).trans (by rw [hθ]; rfl), hκ, fun _ h => absurd h (Finset.notMem_empty _)⟩, fun z => (congrArg τ (hμ z)).trans ((h5.1 z).trans (hμ _).symm)⟩
end
theorem puncturedCurveTower_holds : OncePuncturedCurveTower := by
  rintro p _ k M _ _ _ _ _ g V ⟨ι⟩ hg ⟨_, _, _, rfl⟩
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, h3⟩ := curveGroupExists_holds p k M (AlgebraicClosure M) {V}
  obtain ⟨a, b, O, hF, hO, hx⟩ := inertia_image_iff_mem_cyclic_relator ι hπ
  obtain ⟨T, P, μ, hT⟩ := exists_tower_automorphism_over hπ hO hx
  obtain ⟨-, u, hu, h1, -⟩ := MarkedGraphOfGroups.exists_padicPower (h3 Q π hπ).1 (rel a b) 0
  refine ⟨Q, _, _, ‹_›, ‹_›, ‹_›, ‹_›, a, b, u, T, P, μ, fun U => ?_, ⟨hg, hF⟩, hu, h1, hT⟩
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ := (h3 Q π hπ).1 U.toSubgroup.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
  exact ((Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (hn ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)).imp fun _ h => h.2
end ProPGrothendieck.SurfaceActionWeightCriterion
