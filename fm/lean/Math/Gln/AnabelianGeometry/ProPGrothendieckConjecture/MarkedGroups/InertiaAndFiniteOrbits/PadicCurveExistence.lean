import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
attribute [-instance] CurveHodgeTateWeights.FixedFieldTower.algebraConstantsKernelFixedField
theorem exists_branchedGaloisCover_of_marked_tower {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {Q KK : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Field KK] [Algebra (Qb p) KK] {af : Q →* RingAut KK} {g n : ℕ} {α β : Fin g → Q} {x : Fin n → Q} (h3 : 3 ≤ 2 * g + n) (pa : PreAll α β x) (H : ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ x g) :
    ∃ a b c d, TowerHasGroupType p Set.univ (⟨KK, af, a, b, c, d⟩ : ProPGrothendieck.BranchedGaloisCover (Qb p) Q) ∧ PlaceStabilizers (Qb p) af = MarkInertiaGroups x := by
  classical
  obtain ⟨hl, p1, ⟨M, _, _, _, _, _, j, p3, c1⟩, O, p4, p5⟩ := H
  simp only [sup_bot_eq, Subgroup.mem_bot] at p1 p4 p5
  have gn : IsFunctionFieldOfGenus (Qb p) (ProPGrothendieck.fx (Qb p) af ⊤) g := by
    let u : M →+* ProPGrothendieck.fx (Qb p) af ⊤ := j.toRingHom.codRestrict _ fun z => (mem_fixedField_top_iff₂ _ hl.1 _).2 ((p3 _).2 ⟨z, rfl⟩)
    exact ((genusBasicProperties_holds _ M _ g ⟨_, ‹_›, ‹_›, c1⟩).1 (.refl _) (.ofBijective u ⟨u.injective, fun z =>
      ((p3 _).1 ((mem_fixedField_top_iff₂ _ hl.1 _).1 z.2)).imp fun _ h => Subtype.ext h⟩) (fun c => Subtype.ext (j.commutes c)) g).2 rfl
  have rm : ∀ (W : Place (Qb p) _) d, d ≠ 1 → MapsPlaceTo af d W W → ∃ W0 ∈ Finset.univ.image O, ∃ f, MapsPlaceTo af f W0 W := fun W d h1 h2 =>
    (p5 W).elim (fun ⟨c, f⟩ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), f⟩) fun h => (h1 (h d h2)).elim
  have fr : ∀ W : Place (Qb p) KK, (∀ d, MapsPlaceTo af d W W → d = 1) → {d | MapsPlaceTo af d W W} = {1} := fun W h =>
    Set.eq_singleton_iff_unique_mem.2 ⟨fun z => by rw [map_one]; rfl, h⟩
  have st : ∀ (W : Place (Qb p) KK) c q, (∀ z, z ∈ W.1 ↔ af q⁻¹ z ∈ (O c).1) → {d | MapsPlaceTo af d W W} = ProcyclicUniformWeights.Cyc (q * x c * q⁻¹) := fun W c q h => Set.ext fun d => by
    simpa using FieldAction₂.ac_st (y := q * x c * q⁻¹) h (fun d => by rw [show q⁻¹ * (q * x c * q⁻¹) * q⁻¹⁻¹ = x c by group]; exact p4 c d) d
  refine ⟨hl, (injective_iff_map_eq_one _).2 fun f => (p1 f).1, ⟨g, gn⟩, ⟨_, rm⟩, ?_, Set.ext fun H => ⟨?_, ?_⟩⟩
  · rcases n with _ | n
    · exact .inl ⟨g, α, β, ⟨hp, trivial, ProSigmaSurfaceGroups.profiniteSurface_of_preAll (by omega) (by rwa [Subsingleton.elim (ClosedSurfaceTowers.nil Q) x]), fun _ _ _ _ => trivial⟩, gn,
        fun W => (p5 W).resolve_left fun ⟨c, _⟩ => c.elim0⟩
    obtain ⟨a, ha⟩ := profiniteSurfaceGroupLocal_Fr Q _ _ α β x n.succ_pos pa
    refine .inr ⟨_, ⟨hp, trivial, ⟨a, by omega, fun G _ _ _ b => ?_⟩, fun _ _ _ _ => trivial⟩, g, _, gn, Finset.univ_nonempty.image _, by
      have := (Finset.card_image_le (s := .univ) (f := O)).trans_eq (Finset.card_fin _); omega, rm⟩
    obtain ⟨t, ⟨h0, hb⟩, hu⟩ := ha G b
    exact ⟨t, ⟨h0, funext hb⟩, fun t1 ⟨k0, kb⟩ => hu t1 ⟨k0, congrFun kb⟩⟩
  · rintro ⟨W, rfl⟩
    refine (p5 W).symm.imp (fr W) fun ⟨c, q, h⟩ => ⟨c, q, st W c q fun z => ?_⟩
    rw [h, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  · rintro (rfl | ⟨c, q, rfl⟩)
    · have : Infinite (Place (Qb p) M) := FunctionFieldAdelesRiemannRoch.infinite_places
      obtain ⟨o1, o2, o3⟩ := CompactGroupGalois.compact_group_place_orbits _ _ _ _ _ j hl p3
      choose P hP using o2
      obtain ⟨V, h⟩ := Infinite.exists_notMem_finset (Finset.univ.image (P ∘ O))
      obtain ⟨W, w⟩ := o1 V
      exact ⟨W, (fr W ((p5 W).resolve_left fun ⟨c, e⟩ => h (Finset.mem_image.2 ⟨c, Finset.mem_univ c, Subtype.ext ((hP _).symm.trans (((o3 _ _).2 e).trans w))⟩))).symm⟩
    · obtain ⟨W, hW⟩ := FieldAction₂.ac_mv hl (O c) q⁻¹
      exact ⟨W, (st W c q hW).symm⟩
theorem exists_padic_curve_of_type (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {g n : ℕ} (h3 : 3 ≤ 2 * g + n) : ∃ (k : IntermediateField ℚ_[p] (Qb p)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
    (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* k.fixingSubgroup) (α β : Fin g → π.ker) (x : Fin n → π.ker), FiniteDimensional ℚ_[p] k ∧ Continuous π ∧ Function.Surjective π ∧
      PreAll α β x ∧ MkAll p π x ∧ (∀ e : E, ∀ y ∈ ⋃₀ MarkInertiaGroups x, MulAut.conjNormal e y ∈ ⋃₀ MarkInertiaGroups x) ∧
      SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p Set.univ (MarkInertiaGroups x) fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = (π e).1 ∧ ∀ q, (c q).1 = e * q * e⁻¹ := by
  classical
  obtain ⟨M, _, _, _, _, _, b, rfl, bi⟩ := (CurveGroupType.curveModels_holds p).2 g n
  obtain ⟨Γ, a, o, md⟩ := (CurveGroupType.curveModels_holds p).1 M n b
  have : IsGalois ℚ_[p] (Qb p) := inferInstance
  obtain ⟨k, rfl⟩ : ∃ k : IntermediateField ℚ_[p] (Qb p), k.fixingSubgroup = Γ := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨Γ, Γ.isClosed_of_isOpen o⟩⟩
  have fk : FiniteDimensional ℚ_[p] k := (InfiniteGalois.isOpen_iff_finite k).1 o
  have li : CurveGroupType.Lists b (Finset.univ.image b) := ⟨bi, by simp⟩
  obtain ⟨E, _, _, _, _, _, _, π, ρ, Φ, πc, πs, cg, qw⟩ := CurveGroupType.arithmeticGroupExists_holds p _ M n b _ a o li md
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage πc).isCompact
  obtain ⟨α, β, x, ε, pa, -, ep, nu⟩ := CurveGroupType.curveGroup_typeTheorem_holds _ M π.ker n b _ ρ (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p).le li cg
  replace qw := qw x ε ep nu
  obtain ⟨KK, _, _, ac, a1, a2, gt⟩ := PuncturedLineGroup.Cv.curveQuotientField_QA_holds p _ E π _ n x False πc ⟨M, _, _, _, _, _, b, _, ρ, a, ε, Φ, qw, fun _ _ _ _ t _ h γ => h γ ((cg.2.2 _).1 γ.2), False.elim⟩
  obtain ⟨t1, t2, t3, t4, ty, sb⟩ := exists_branchedGaloisCover_of_marked_tower hp h3 pa gt
  let π' : E →* (Qb p ≃ₐ[k] Qb p) := k.fixingSubgroupEquiv.toMonoidHom.comp π
  have ps : Function.Surjective π' := k.fixingSubgroupEquiv.surjective.comp πs
  have pk' : π'.ker = π.ker.subtype.range := π.ker.range_subtype.symm ▸ Subgroup.ext fun e => map_eq_one_iff _ k.fixingSubgroupEquiv.injective
  have pc : Continuous π' := continuous_of_isLocallyConstant_action (af := MulSemiringAction.toRingAut (Qb p ≃ₐ[k] Qb p) (Qb p)) (fun a b h => AlgEquiv.ext fun z => DFunLike.congr_fun h z)
    (fun z => stabilizer_isOpen_of_isIntegral (K := k) z) π' fun z => (SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ z).comp_continuous (continuous_subtype_val.comp πc)
  obtain ⟨Ω, _, _, _, L, C, θ, h, i, mc, -, is, ih, iθ⟩ := curveTower_FN curveTower_F0 p (Qb p) π.ker hp ⟨RingHom.id _⟩ k E π.ker.subtype π' MulAut.conjNormal ⟨k, _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id k⟩⟩
    ⟨continuous_subtype_val, Subtype.val_injective, pc, by rw [MonoidHom.range_eq_top.2 ps]; exact isOpen_univ, pk', fun e q => rfl⟩ ps _ ⟨KK, _, t1, t2, t3, t4⟩ ac ty ⟨a1, a2⟩ rfl
  replace mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ (MarkInertiaGroups x) L C h := sb ▸ mc
  replace ih : ∀ s, (h s).1 = i s.1 := ih
  refine ⟨k, E, _, _, ‹_›, ‹_›, ‹_›, ‹_›, π, α, β, x, fk, πc, πs, pa, CurveGroupType.branchCycleArgument_holds p _ E π M _ n x b _ ρ a ε Φ qw, fun e => ?_, Ω, _, _, ‹_›, L, C, θ, h, mc, ?_⟩
  · rw [mc.2.2.2.2.2]
    rintro _ ⟨_, ⟨V, v, rfl⟩, u, hu, rfl⟩
    obtain ⟨s, rfl⟩ := is e
    have := mc.1.2.2.2.1
    have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
    obtain ⟨_, -, nG, -⟩ := restrictionToConstantsOpenSurjective_holds k Ω L C mc.1
    obtain ⟨W, w, -, z⟩ := klS (C := ∅) (t := u) (u := ⟨_, nG.conj_mem _ u.2 s⟩) s rfl ⟨V, v, id, hu⟩
    exact ⟨_, ⟨W, w, rfl⟩, _, z, Subtype.ext (by simp [ih])⟩
  rintro s σ c a1 ⟨e, a2, a3⟩
  obtain ⟨q, hq : q.1 = _⟩ := pk'.le (show i s * e⁻¹ ∈ π'.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact AlgEquiv.ext fun y => θ.injective (((iθ s y).trans (a1 y).symm).trans (congrArg θ (congrFun a2 y))))
  refine ⟨q, fun u v o => Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, a3, hq, ih, ih, o, map_mul, map_mul, map_inv]
  group
end ProPGrothendieck.MarkedSurfaceGroups
