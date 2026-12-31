import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.RestrictionField.Places

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
attribute [-instance] CurveHodgeTateWeights.FixedFieldTower.algebraConstantsKernelFixedField
theorem exists_full_curve_group_with_inertia {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {j : Q →* E} {π : E →* Γ} {g n : ℕ} {α β : Fin g → Q} {y x : Fin n → Q} (hp : p ≠ 2) (o : IsOpen (Γ : Set (padicAbsGaloisGroup p)))
    (πc : Continuous π) (jc : Continuous j) (ji : Function.Injective j) (πs : Function.Surjective π) (pk : π.ker = j.range) (hM : IsHyperbolicProfinitePresentation α β y) (hC : IsQuotE p j π x g True) :
    ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ k.fixingSubgroup = Γ ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p Set.univ (MarkInertiaGroups x) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = (π e).1 ∧ ∀ q, j (c q) = e * j q * e⁻¹ := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), k.fixingSubgroup = Γ := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨Γ, Γ.isClosed_of_isOpen o⟩⟩
  have hk := (InfiniteGalois.isOpen_iff_finite k).1 o
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -, c13, c14⟩, -⟩ := hC
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨O, -, ⟨p5, p6⟩, p7⟩ := ProLQuotientsDensityOne.RestrictionField.restrictionField_places_trivial_stabilizer (ac := Φ.comp j) c4 c5 c10 c3 c6 c13 c14
  have p3 := ProPCurveIsomorphisms.PlaceStabilisers.fixed_iff_mem_range_algebraMap_kernelField (ac := Φ.comp j) c5 c10
  have hl : Lin (Qb p) (Φ.comp j) := ⟨fun f s => (p3 _).2 ⟨algebraMap (Qb p) M s, rfl⟩ f, fun z => (c9 z).preimage jc⟩
  have gn : IsFunctionFieldOfGenus (Qb p) (ProPGrothendieck.fx (Qb p) (Φ.comp j) ⊤) g := by
    let u : M →+* ProPGrothendieck.fx (Qb p) (Φ.comp j) ⊤ := (algebraMap M _).codRestrict _ fun z => (mem_fixedField_top_iff₂ _ hl.1 _).2 ((p3 _).2 ⟨z, rfl⟩)
    exact ((genusBasicProperties_holds _ M _ g ⟨_, ‹_›, ‹_›, c1⟩).1 (.refl _) (.ofBijective u ⟨u.injective, fun z =>
      ((p3 _).1 ((mem_fixedField_top_iff₂ _ hl.1 _).1 z.2)).imp fun _ h => Subtype.ext h⟩) (fun _ => rfl) g).2 rfl
  have rm : ∀ (W : Place (Qb p) _) d, d ≠ 1 → MapsPlaceTo (Φ.comp j) d W W → ∃ W0 ∈ Finset.univ.image O, ∃ f, MapsPlaceTo (Φ.comp j) f W0 W := fun W d h1 h2 => by
    obtain ⟨c, h⟩ := (p6 W).resolve_right fun h => h1 (h d h2)
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), h⟩
  let T : ProPGrothendieck.BranchedGaloisCover (Qb p) Q := { KK := CrossedProductExtension.Fx ρ, af := Φ.comp j, lin := hl, inj := c8.comp ji, curveCondition := ⟨g, gn⟩, ram := ⟨_, rm⟩ }
  have ty : TowerHasGroupType p Set.univ T := by
    obtain ⟨h3, h⟩ := hM
    rcases n with _ | m
    · obtain rfl : y = ClosedSurfaceTowers.nil Q := funext fun c => c.elim0
      exact .inl ⟨g, α, β, ⟨hp, trivial, ProSigmaSurfaceGroups.profiniteSurface_of_preAll (by omega) h, fun _ _ _ _ => trivial⟩, gn, fun W => (p6 W).resolve_left fun h => h.elim fun c _ => c.elim0⟩
    · obtain ⟨e, he⟩ := profiniteSurfaceGroupLocal_Fr Q g _ α β y (by omega) h
      exact .inr ⟨_, ⟨hp, trivial, ⟨e, by omega, fun G _ _ _ v => by simpa only [funext_iff, Function.comp_apply] using he G v⟩, fun _ _ _ _ => trivial⟩, g, _, gn, Finset.univ_nonempty.image _, by
        have := (Finset.card_image_le (s := .univ) (f := O)).trans_eq (Finset.card_fin _); omega, rm⟩
  have fr : ∀ W : Place (Qb p) T.KK, (∀ d, MapsPlaceTo T.af d W W → d = 1) → {d | MapsPlaceTo T.af d W W} = {1} := fun W h =>
    Set.eq_singleton_iff_unique_mem.2 ⟨fun z => by rw [map_one]; rfl, h⟩
  have st : ∀ (W : Place (Qb p) T.KK) c q, (∀ z, z ∈ W.1 ↔ T.af q⁻¹ z ∈ (O c).1) → {d | MapsPlaceTo T.af d W W} = ProcyclicUniformWeights.Cyc (q * x c * q⁻¹) := fun W c q h =>
    Set.ext fun d => by simpa using FieldAction₂.ac_st (y := q * x c * q⁻¹) h (fun d => (p5 c d).trans (by simp [mul_assoc])) d
  have sb : PlaceStabilizers (Qb p) T.af = MarkInertiaGroups x := by
    refine Set.ext fun H => ⟨?_, ?_⟩
    · rintro ⟨W, rfl⟩
      rcases p6 W with ⟨c, f, h⟩ | h
      · refine .inr ⟨c, f, st W c f fun z => ?_⟩
        rw [h, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      · exact .inl (fr W h)
    · rintro (rfl | ⟨c, q, rfl⟩)
      · have : Infinite (Place (Qb p) M) := FunctionFieldAdelesRiemannRoch.infinite_places
        obtain ⟨V, h⟩ := Infinite.exists_notMem_finset S
        obtain ⟨W, hW⟩ := (place_orbits_holds (Qb p) M Q _ _ (IsScalarTower.toAlgHom (Qb p) M (ProPCurveIsomorphisms.KernelFixedField₃ ρ)) hl p3).1 V
        exact ⟨W, (fr _ (p7 W fun c e => h ((c3 V).2 ⟨c, Subtype.ext (e.symm.trans hW)⟩))).symm⟩
      · obtain ⟨W, hW⟩ := FieldAction₂.ac_mv hl (O c) q⁻¹
        exact ⟨W, (st W c q hW).symm⟩
  let π' : E →* (Qb p ≃ₐ[k] Qb p) := k.fixingSubgroupEquiv.toMonoidHom.comp π
  have ps : Function.Surjective π' := k.fixingSubgroupEquiv.surjective.comp πs
  have pk' : π'.ker = j.range := pk ▸ Subgroup.ext fun e => map_eq_one_iff _ k.fixingSubgroupEquiv.injective
  have pc : Continuous π' := continuous_of_isLocallyConstant_action (af := MulSemiringAction.toRingAut (Qb p ≃ₐ[k] Qb p) (Qb p)) (fun a b h => AlgEquiv.ext fun z => DFunLike.congr_fun h z)
    (fun z => stabilizer_isOpen_of_isIntegral (K := k) z) π' fun z => (SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ z).comp_continuous (continuous_subtype_val.comp πc)
  have : j.range.Normal := pk ▸ π.normal_ker
  obtain ⟨Ω, _, _, _, L, C, θ, h, i, mc, -, -, ih, iθ⟩ := curveTower_FN curveTower_F0 p (Qb p) Q hp ⟨RingHom.id _⟩ k E j π'
    ((MulAut.congr (MonoidHom.ofInjective ji).symm).toMonoidHom.comp MulAut.conjNormal) ⟨k, _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id k⟩⟩
    ⟨jc, ji, pc, by rw [MonoidHom.range_eq_top.2 ps]; exact isOpen_univ, pk', fun e q => MonoidHom.apply_ofInjective_symm ji _⟩ ps Set.univ T Φ ty
    ⟨fun e s => (c11 e (algebraMap (Qb p) M s)).trans (congrArg (algebraMap M (CrossedProductExtension.Fx ρ)) ((c7 _).1 s)), c9⟩ rfl
  refine ⟨k, hk, rfl, Ω, _, _, ‹_›, L, C, θ, h, sb ▸ mc, ?_⟩
  rintro s σ c a1 ⟨e, a2, a3⟩
  obtain ⟨q, hq⟩ := pk'.le (show i s * e⁻¹ ∈ π'.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact AlgEquiv.ext fun y => θ.injective (((iθ s y).trans (a1 y).symm).trans (congrArg θ (congrFun a2 y))))
  refine ⟨q, fun u v o => ji ?_⟩
  rw [map_mul, map_mul, map_inv, a3, hq, ih, ih, o, map_mul, map_mul, map_inv]
  group
end ProPGrothendieck.MarkedSurfaceGroups
