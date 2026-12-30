import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CompleteCurveTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
attribute [-instance] CurveHodgeTateWeights.FixedFieldTower.algebraConstantsKernelFixedField
theorem Fq_of_proP_of_markSys {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {g m : ℕ} {α β : Fin g → Q} {x : Fin (m + 1) → Q}
    (hp : p ≠ 2) (hP : ProP p Q) (h : CuspedSurfaceGroupWeights.MarkSys p α β x) : ProSigmaFreeGroups.IsFreeProSigmaOfRank p {p} Q (g + g + m) := by
  obtain ⟨a, ha⟩ : ∃ a, FreeSys p (⊤ : Subgroup Q) (g + g + m) a := ⟨_, CurveSurfaceGroup.as_free (show CurveSurfaceGroup.Pre p α β x from h.2.2)⟩
  refine ⟨hp, rfl, ⟨fun i => a i, by have := h.2.1; omega, fun G _ _ o v => ?_⟩, fun U q a b => ?_⟩
  · obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ha G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun a b => o _ a b)) v
    refine ⟨t.comp ((MonoidHom.id Q).codRestrict ⊤ Subgroup.mem_top), ⟨t1.comp_continuous (continuous_id.subtype_mk _), funext t2⟩, fun s ⟨s1, s2⟩ => ?_⟩
    rw [← t3 (s.comp (Subgroup.subtype _)) ⟨s1.comp_continuous continuous_subtype_val, congrFun s2⟩]
    rfl
  · obtain ⟨e, he⟩ := hP _ U.isOpen inferInstance
    exact (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow (he ▸ b))
theorem genusZero_CV_holds : LocalCurveComparison := by
  classical
  intro p _ k Q E _ _ _ _ _ _ _ _ _ _ _ j π g n α β x hk hp hP πc jc ji πs pk hM hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, c1, c2, c3, c4, c5, c6, c7, -, c9, c10, c11, -, c13, c14⟩ := hC
  obtain ⟨p1, -, p3, p4, p5, p6⟩ := (ProPCurveIsomorphisms.place_stabilisers_holds p M Q _ x b S ρ ε ⟨c4, c5, fun γ => (c6 γ).trans (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩ c13
    ⟨c2, c3, fun c => let ⟨O, γ, d1, d2, d3, d4⟩ := c14 c; ⟨γ, ⟨O, ⟨d1, d2⟩, d4⟩, d3⟩⟩).2 (Φ.comp j) c10
  have hl : Lin (Qb p) (Φ.comp j) := ⟨fun f s => (p3 _).2 ⟨algebraMap (Qb p) M s, rfl⟩ f, fun z => (c9 z).preimage jc⟩
  have gn : IsFunctionFieldOfGenus (Qb p) (ProPGrothendieck.fx (Qb p) (Φ.comp j) ⊤) g := by
    let u : M →+* ProPGrothendieck.fx (Qb p) (Φ.comp j) ⊤ := (algebraMap M _).codRestrict _ fun z => (mem_fixedField_top_iff₂ _ hl.1 _).2 ((p3 _).2 ⟨z, rfl⟩)
    exact ((genusBasicProperties_holds _ M _ g ⟨_, ‹_›, ‹_›, c1⟩).1 (.refl _) (.ofBijective u ⟨u.injective, fun z =>
      ((p3 _).1 ((mem_fixedField_top_iff₂ _ hl.1 _).1 z.2)).imp fun _ h => Subtype.ext h⟩) (fun _ => rfl) g).2 rfl
  choose O hO using p4
  have rm : ∀ (W : Place (Qb p) _) d, d ≠ 1 → MapsPlaceTo (Φ.comp j) d W W → ∃ W0 ∈ Finset.univ.image (O ∘ b), ∃ f, MapsPlaceTo (Φ.comp j) f W0 W := fun W d h1 h2 => by
    obtain ⟨V, v1, v2, -⟩ := p6 W
    obtain ⟨c, rfl⟩ := (c3 V).1 (by_contra fun h => h1 (v2 h d h2))
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), p5 _ _ ((hO _).trans v1.symm)⟩
  let T : ProPGrothendieck.BranchedGaloisCover (Qb p) Q := { KK := CrossedProductExtension.Fx ρ, af := Φ.comp j, lin := hl, inj := p1, curveCondition := ⟨g, gn⟩, ram := ⟨_, rm⟩ }
  have ty : TowerHasGroupType p {p} T := .inr ⟨_, Fq_of_proP_of_markSys hp hP hM, g, _, gn, Finset.univ_nonempty.image _, by
    have := (Finset.card_image_le (s := .univ) (f := O ∘ b)).trans_eq (Finset.card_fin _); omega, rm⟩
  have fr : ∀ W : Place (Qb p) T.KK, (∀ d, MapsPlaceTo T.af d W W → d = 1) → {d | MapsPlaceTo T.af d W W} = {1} := fun W h =>
    Set.eq_singleton_iff_unique_mem.2 ⟨fun z => by rw [map_one]; rfl, h⟩
  have sb : PlaceStabilizers (Qb p) T.af = insert {1} {S : Set Q | ∃ c q, S = ProcyclicUniformWeights.Cyc (q * x c * q⁻¹)} := by
    refine Set.ext fun H => ⟨?_, ?_⟩
    · rintro ⟨W, rfl⟩
      obtain ⟨V, -, v2, v3⟩ := p6 W
      by_cases h : V ∈ S
      · obtain ⟨c, rfl⟩ := (c3 V).1 h
        obtain ⟨t, ht⟩ := v3 c rfl
        exact .inr ⟨c, t, Set.ext ht⟩
      · exact .inl (fr W (v2 h))
    · rintro (rfl | ⟨c, q, rfl⟩)
      · have : Infinite (Place (Qb p) M) := FunctionFieldAdelesRiemannRoch.infinite_places
        obtain ⟨V, h⟩ := Infinite.exists_notMem_finset S
        obtain ⟨V', v1, v2, -⟩ := p6 (O V)
        obtain rfl : V = V' := Subtype.ext ((hO V).symm.trans v1)
        exact ⟨O V, (fr _ (v2 h)).symm⟩
      · obtain ⟨V, v1, -, v3⟩ := p6 (O (b c))
        obtain ⟨t, ht⟩ := v3 c (Subtype.ext (v1.symm.trans (hO _)))
        obtain ⟨W, hW⟩ := FieldAction₂.ac_mv hl (O (b c)) (t * q⁻¹)
        rw [show t * x c * t⁻¹ = t * q⁻¹ * (q * x c * q⁻¹) * (t * q⁻¹)⁻¹ by group] at ht
        exact ⟨W, Set.ext fun d => by simpa using (FieldAction₂.ac_st hW ht d).symm⟩
  let π' : E →* (Qb p ≃ₐ[k] Qb p) := k.fixingSubgroupEquiv.toMonoidHom.comp π
  have ps : Function.Surjective π' := k.fixingSubgroupEquiv.surjective.comp πs
  have pk' : π'.ker = j.range := pk ▸ Subgroup.ext fun e => map_eq_one_iff _ k.fixingSubgroupEquiv.injective
  have pc : Continuous π' := continuous_of_isLocallyConstant_action (af := MulSemiringAction.toRingAut (Qb p ≃ₐ[k] Qb p) (Qb p)) (fun a b h => AlgEquiv.ext fun z => DFunLike.congr_fun h z)
    (fun z => stabilizer_isOpen_of_isIntegral (K := k) z) π' fun z => (SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ z).comp_continuous (continuous_subtype_val.comp πc)
  have : j.range.Normal := pk ▸ π.normal_ker
  obtain ⟨Ω, _, _, _, L, C, θ, h, i, mc, -, -, ih, iθ⟩ := curveTower_FN curveTower_F0 p (Qb p) Q hp ⟨RingHom.id _⟩ k E j π'
    ((MulAut.congr (MonoidHom.ofInjective ji).symm).toMonoidHom.comp MulAut.conjNormal) ⟨k, _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id k⟩⟩
    ⟨jc, ji, pc, by rw [MonoidHom.range_eq_top.2 ps]; exact isOpen_univ, pk', fun e q => MonoidHom.apply_ofInjective_symm ji _⟩ ps {p} T Φ ty
    ⟨fun e s => (c11 e (algebraMap (Qb p) M s)).trans (congrArg (algebraMap M (CrossedProductExtension.Fx ρ)) ((c7 _).1 s)), c9⟩ rfl
  refine ⟨Ω, _, _, ‹_›, L, C, θ, h, sb ▸ mc, ?_⟩
  rintro s σ c a1 ⟨e, a2, a3⟩
  obtain ⟨q, hq⟩ := pk'.le (show i s * e⁻¹ ∈ π'.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact AlgEquiv.ext fun y => θ.injective (((iθ s y).trans (a1 y).symm).trans (congrArg θ (congrFun a2 y))))
  refine ⟨q, fun u v o => ji ?_⟩
  rw [map_mul, map_mul, map_inv, a3, hq, ih, ih, o, map_mul, map_mul, map_inv]
  group
end ProPGrothendieck.SurfaceGroupOuterActions.K
