import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.MarkedLine
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup
theorem image_topologicalClosure_zpowers {E F : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (q : E →* F) (h : Continuous q) (y : E) : q '' (Subgroup.zpowers y).topologicalClosure = (Subgroup.zpowers (q y)).topologicalClosure := by
  rw [Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, ← h.isClosedMap.closure_image_eq_of_continuous h, ← MonoidHom.map_zpowers, Subgroup.coe_map]
theorem openSubgroup_index_eq_prime_pow_of_proP {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] (h : SecondMomentDistributions.ProP p F) (U : OpenSubgroup F) :
    ∃ e, U.toSubgroup.index = p ^ e := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
  obtain ⟨m, hm⟩ := h U.toSubgroup.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.toSubgroup.normalCore_isClosed U.isClosed)) inferInstance
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Fact.out).1 (hm ▸ Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le)
  exact ⟨e, he⟩
theorem isProPPuncturedSphereGroup_of_genus_zero {p g n : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {α β : Fin g → F} {y : Fin n → F} (h : Pre p α β y) (a : g = 0) (b : 3 ≤ n) : IsProPPuncturedSphereGroup p y := by
  subst a
  refine ⟨b, by simpa [CuspedSurfaceGroupWeights.rel] using h.1, fun P _ _ o ξ r => (existsUnique_congr fun t => and_congr_right' ?_).1 (h.2 P o 1 1 ξ (by simpa [CuspedSurfaceGroupWeights.rel] using r))⟩
  exact ⟨fun u => funext u.2.2, fun u => ⟨nofun, nofun, congrFun u⟩⟩
theorem exists_presentation_inertia_eq_closure_zpowers {p : ℕ} [Fact p.Prime] {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (π : ClassGroupPTorsion.GaM M →* F) (S : Finset (Place k M)) (ι : k →+* PadicAlgCl p) (hπ : Grp p S π) {n : ℕ} (b : Fin n → Place k M) (hb : CurveGroupType.Lists b S) :
    ∃ (α β : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → F) (x : Fin n → F), Pre p α β x ∧ ∀ c, ∃ O, Ine (b c) O 1 ∧ π '' {γ | Ine (b c) O γ} = (Subgroup.zpowers (x c)).topologicalClosure := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  have hcard : Cardinal.mk k ≤ Cardinal.continuum := CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective
  obtain ⟨α, β, x, -, hE, hI, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E n b S ρ hcard hb ⟨hc, hs, hk⟩
  obtain ⟨q, hq, hqπ⟩ := as_lift ρ π hc hs hπ.1 fun γ h =>
    (hπ.2.2 γ).2 fun N h1 h2 _ h4 => (hk γ).1 h N h1 h2 h4
  refine ⟨fun i => q (α i), fun i => q (β i), fun c => q (x c), ⟨by rw [← as_rel_map, hE.1, map_one], ?_⟩, fun c => ?_⟩
  swap
  · obtain ⟨O, h1, h2⟩ := hI c
    refine ⟨O, ⟨h1, fun _ => .rfl⟩, ?_⟩
    rw [← image_topologicalClosure_zpowers q hq, ← show ρ '' {γ | Ine (b c) O γ} = (Subgroup.zpowers (x c)).topologicalClosure from Set.ext h2, Set.image_image]
    simp only [hqπ]
  intro P _ _ hP a b ξ hr
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, hu⟩ := hE.2 P a b ξ hr
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have hl : IsLocallyConstant (t.comp ρ) := h1.comp_continuous hc
  obtain ⟨s, hsc, hsπ⟩ := as_lift π (t.comp ρ) hπ.1 hπ.2.1 hl.continuous fun γ h =>
    eq_one_of_kills_inertia_of_mem_unramifiedKernel hP _ hl (fun V O δ hV hδ => by
      rw [MonoidHom.comp_apply, (hk δ).2 fun N _ _ h4 => h4 V O δ hV hδ, map_one]) ((hπ.2.2 γ).1 h)
  have hst : ∀ y, s (q y) = t y := fun y => by
    obtain ⟨γ, rfl⟩ := hs y
    rw [hqπ, hsπ]; rfl
  refine ⟨s, ⟨(IsLocallyConstant.iff_continuous _).2 hsc, fun i => (hst _).trans (h2 i), fun i => (hst _).trans (h3 i),
    fun c => (hst _).trans (h4 c)⟩, ?_⟩
  rintro s' ⟨k1, k2, k3, k4⟩
  have e := hu (s'.comp q) ⟨k1.comp_continuous hq, k2, k3, k4⟩
  ext y
  obtain ⟨γ, rfl⟩ := hπ.2.1 y
  rw [← hqπ, hst, ← e]; rfl
theorem exists_hom_inertia_image_eq_closure_zpowers (hG : MarksGenerate) : ForallMarkedGroups fun p _ Q _ _ _ n x => ∀ {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω],
    Algebra.IsAlgebraic M Ω → Nonempty (k →+* PadicAlgCl p) → IsFunctionFieldOfGenus k M 0 → ∀ (S : Finset (Place k M)) (b : Fin n → Place k M), CurveGroupType.Lists b S →
    ∃ π : (Ω ≃ₐ[M] Ω) →* Q, Grp p S π ∧ ∀ c, ∃ O, Ine (b c) O 1 ∧ π '' {γ | Ine (b c) O γ} = (Subgroup.zpowers (x c)).topologicalClosure := by
  rintro p _ Q _ _ _ _ _ _ n x hx hQ k M Ω _ _ _ _ _ _ _ _ _ ⟨ι⟩ ⟨_, _, _, g0⟩ S b hb
  have : IsAlgClosure M Ω := ⟨‹_›, ‹_›⟩
  obtain ⟨-, ⟨F, _, _, _, _, _, _, π, hπ⟩, hP⟩ := curveGroupExists_holds p _ M (AlgebraicClosure M) S
  have hF := openSubgroup_index_eq_prime_pow_of_proP (hP F π hπ).1
  obtain ⟨α, β, y, h, hI⟩ := exists_presentation_inertia_eq_closure_zpowers π S ι hπ b hb
  have hy := isProPPuncturedSphereGroup_of_genus_zero h g0 hx.1
  obtain ⟨t, ⟨tc, ht⟩, -⟩ := (hG p F n y hy hF).2 Q hQ x hx.2.1
  obtain ⟨s, ⟨sc, hs⟩, -⟩ := (hG p Q n x hx hQ).2 F hF y hy.2.1
  have ts := ((hG p Q n x hx hQ).2 Q hQ x hx.2.1).unique (y₁ := t.comp s) (y₂ := .id Q) ⟨tc.comp sc, by rw [MonoidHom.coe_comp, Function.comp_assoc, hs, ht]⟩ ⟨continuous_id, rfl⟩
  have st := ((hG p F n y hy hF).2 F hF y hy.2.1).unique (y₁ := s.comp t) (y₂ := .id F) ⟨sc.comp tc, by rw [MonoidHom.coe_comp, Function.comp_assoc, ht, hs]⟩ ⟨continuous_id, rfl⟩
  have ti : Function.Injective t := Function.LeftInverse.injective (DFunLike.congr_fun st)
  let e := IsAlgClosure.equiv M Ω (AlgebraicClosure M)
  refine ⟨_, maxProPQuotient_comp_autCongr e (π := t.comp π) ⟨tc.comp hπ.1, (Function.RightInverse.surjective (f := t) (DFunLike.congr_fun ts)).comp hπ.2.1,
    fun γ => (map_eq_one_iff t ti).trans (hπ.2.2 γ)⟩, fun c => ?_⟩
  obtain ⟨O, h1, h2⟩ := hI c
  refine ⟨_, ⟨(ine_autCongr e.symm h1).1, fun _ => .rfl⟩, ?_⟩
  rw [← congrFun ht c, Function.comp_apply, ← image_topologicalClosure_zpowers t tc, ← h2, Set.image_image]
  refine Set.ext fun q => ⟨fun ⟨γ, a, b⟩ => ⟨_, ?_, b⟩, fun ⟨γ, a, b⟩ => ⟨_, ine_autCongr e.symm a, ?_⟩⟩
  · exact ⟨h1.1, fun z => by simpa [ValuationSubring.mem_comap] using (ine_autCongr e a).2 z⟩
  · rw [← b, ← AlgEquiv.autCongr_symm]; exact congrArg (t ∘ π) (e.autCongr.apply_symm_apply γ)
open IntermediateField
theorem existsUnique_place_at_point {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} (n : Transcendental k t) {M : IntermediateField k Ω} (e : M = k⟮t⟯) {u : M} (o : u = t) (c : k) :
    ∃! V : ValuationSubring M, (∀ c, algebraMap k M c ∈ V) ∧ (u - algebraMap k M c)⁻¹ ∉ V := by
  subst e
  refine existsUnique_place_at_zero (fun a => n (o ▸ isAlgebraic_iff.1 (by simpa using a.add (isAlgebraic_algebraMap c)))) (top_unique (.trans (b := k⟮u⟯) (lift_injective _ (by simp [o])).le
    (adjoin_simple_le_iff.2 (by simpa using add_mem (mem_adjoin_simple_self k (u - algebraMap k _ c)) (_root_.algebraMap_mem _ c)))))
theorem markedLineExists_of_actionCharacterization : PW → MarksGenerate → CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine → G1 → MarkedLineActionCharacterization → MarkedLineExists := by
  intro _ hG _ _ _ hL p _ Q _ _ _ _ _ _ n x hx hQ K κ _ _ _ _ _ hS a ha
  suffices h : IsPuncturedLineAction p x (fun (_ : κ ≃ₐ[K] κ) _ => False) a by
    obtain ⟨ζ, T, -⟩ := (hL p Q n x hx hQ K κ _ a).1 h
    exact ⟨ζ, ⟨T⟩⟩
  obtain ⟨Ω, _, _, _, t, nt, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (t : Ω), Transcendental K t ∧ Algebra.IsAlgebraic K⟮t⟯ Ω := by
    refine ⟨AlgebraicClosure (RatFunc K), _, inferInstance, inferInstance, algebraMap (RatFunc K) _ RatFunc.X,
      (transcendental_algebraMap_iff (algebraMap (RatFunc K) _).injective).2 RatFunc.transcendental_X, isAlgebraic_intermediateField_of_algebraMap_mem (A := RatFunc K) _ fun r => ?_⟩
    have := (IntermediateField.mem_map _ (f := IsScalarTower.toAlgHom K (RatFunc K) (AlgebraicClosure (RatFunc K)))).2 ⟨r, RatFunc.adjoin_X.ge trivial, rfl⟩
    rwa [adjoin_map, Set.image_singleton] at this
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  obtain ⟨c1, c2, c3, c4, -⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t nt
  have cv : Cv K⟮t⟯ (⋃ i, {V | (∀ c, algebraMap K _ c ∈ V) ∧ (AdjoinSimple.gen K t - algebraMap K _ (a i))⁻¹ ∉ V}) := ⟨c1, c2, c3, c4, Set.finite_iUnion fun i =>
    Set.Subsingleton.finite fun _ u _ => (existsUnique_place_at_point nt rfl rfl (a i)).unique u⟩
  obtain ⟨-, hA, -, hin, ψ, S, -, hψ, hψe, s, hN⟩ := geometricGroup_comparison p K Ω _ _ cv
  choose V v1 v2 using existsUnique_place_at_point nt.algebraicClosure (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}) (u := CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t)) rfl
  have e : ∀ c, CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t - algebraMap K _ c)⁻¹ = (CurvesBelowTowersStatements.geometricFunctionFieldInclusion K⟮t⟯ (AdjoinSimple.gen K t) - algebraMap (algebraicClosure K Ω) _ (algebraMap K _ c))⁻¹ := fun _ => rfl
  let b : Fin n → Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField K⟮t⟯) := fun i => ⟨V (algebraMap K _ (a i)), (v1 _).1, fun o => (v1 _).2 (o.ge trivial)⟩
  have hb : CurveGroupType.Lists b S := by
    refine ⟨fun i j o => by_contra fun q => ?_, fun W => (s W).trans (Set.mem_iUnion.trans (exists_congr fun i => ⟨fun u => Subtype.ext (v2 _ _ ⟨W.2.1, e _ ▸ u.2⟩).symm,
      fun u => u ▸ ⟨fun z => (v1 _).1 (algebraMap K _ z), (v1 _).2⟩⟩))⟩
    have := (V _).valuation.map_sub_lt ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr ((show V _ = V _ from congrArg Subtype.val o) ▸ (v1 (algebraMap K _ (a j))).2))) ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (v1 (algebraMap K _ (a i))).2))
    rw [sub_sub_sub_cancel_left, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_sub, ← map_inv₀, ← map_sub, map_eq_zero, map_eq_zero, sub_eq_zero] at this
    exact this.elim (fun u => q (ha u)) (· ((v1 _).1 _))
  obtain ⟨π, hπ, hI⟩ := exists_hom_inertia_image_eq_closure_zpowers hG p Q n x hx hQ hA (emb p _ K hS).1 (((gn_holds₂ _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _)
    ((RatFunc.algEquivOfTranscendental t nt.algebraicClosure).trans (equivOfEq (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}).symm)).toRingEquiv (AlgEquiv.commutes _) 0).2 rfl) S b hb
  have nz : ∀ c, AdjoinSimple.gen K t - algebraMap K _ c ≠ 0 := fun c u => nt ((show algebraMap K Ω c = t from congrArg Subtype.val (sub_eq_zero.1 u).symm) ▸ isAlgebraic_algebraMap c)
  refine ⟨ha, Ω, _, _, ‹_›, K⟮t⟯, AdjoinSimple.gen K t, IsAlgClosed.lift, π.comp ψ.symm.toMonoidHom, rfl, fun u => nt (isAlgebraic_iff.1 u), ‹_›, hπ.1.comp hψ,
    hπ.2.1.comp ψ.symm.surjective, .trans (Subgroup.ext (ψ.surjective.forall.2 fun γ => .trans (by simp) ((hπ.2.2 γ).trans (hN γ).symm))) ?_, fun i => ?_, nofun⟩
  · refine congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun W hW => imp_congr_left (not_congr ?_)))))
    exact Set.mem_iUnion.trans (exists_congr fun i => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).trans ((or_iff_right (nz _)).trans (and_iff_right fun c => hW.2 _ (isAlgebraic_algebraMap c)).symm)).symm)
  obtain ⟨O, ⟨o, -⟩, h⟩ := hI i
  have hO : IsPlaceTrivialOnConstants K O := ⟨fun e' => (b i).2.2 (by rw [← o, e']; rfl), fun z hz => o.ge ((b i).2.1 ⟨z, mem_algebraicClosure_iff.2 hz⟩)⟩
  refine ⟨O, hO, (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr fun u => (v1 _).2 (o.le u)), h ▸ Set.ext fun q => ⟨fun ⟨γ, u, w⟩ => ⟨_, ⟨o, fun z => ?_⟩, w⟩,
    fun ⟨γ, u, w⟩ => ⟨ψ γ, (hin O hO _).1 fun z => hψe γ z ▸ u.2 z, by simpa using w⟩⟩⟩
  rw [← hψe]
  simpa using (hin O hO _).2 u z
end ProPGrothendieck.MarkedLine
