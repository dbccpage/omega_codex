import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.FiniteConstants

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.CurvesOfType
open IntermediateField AbsoluteGrothendieck.ResiduesAndForms.C
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)

variable {κ M : Type} [Field κ] [Field M] [Algebra κ M]

theorem exists_equiv_places {κ' M' : Type} [Field κ'] [Field M'] [Algebra κ' M'] (e : M ≃+* M')
    (he : ∀ z, e z ∈ Set.range (algebraMap κ' M') ↔ z ∈ Set.range (algebraMap κ M)) :
    ∃ p : Res.Place κ M ≃ Res.Place κ' M', ∀ V z, e z ∈ (p V).1 ↔ z ∈ V.1 := by
  let q : ValuationSubring M ≃ ValuationSubring M' := ⟨(·.comap e.symm.toRingHom),
    (·.comap e.toRingHom), fun V => by ext; simp, fun V => by ext; simp⟩
  have hq (V z) : e z ∈ q V ↔ z ∈ V := by simp [q]
  refine ⟨q.subtypeEquiv fun V => and_congr ?_ (q.injective.ne_iff (y := ⊤)).symm, fun V => hq V.1⟩
  rw [← Set.forall_mem_range (p := (· ∈ V)), ← Set.forall_mem_range (p := (· ∈ q V)),
    e.surjective.forall]
  simp only [he, hq]

theorem exists_notMem (V : Res.Place κ M) : ∃ z, z ∉ V.1 :=
  not_forall.1 fun h => V.2.2 (top_unique fun z _ => h z)

variable [CharZero κ] [IsAlgClosed κ] {g : ℕ}

theorem exists_finset_separating (h : ProPGrothendieck.IsFunctionFieldOfGenus κ M g) (V : Res.Place κ M) :
    ∃ t : Finset M, ∀ W : Res.Place κ M, (∀ z ∈ t, z ∈ W.1 ↔ z ∈ V.1) → W = V := by
  classical
  obtain ⟨_, _, _, -⟩ := h
  obtain ⟨z, hz⟩ := exists_notMem V
  have (W : Res.Place κ M) : ∃ w, (w ∈ W.1 ↔ w ∈ V.1) → W = V := by
    by_contra! hw
    exact (hw 0).2 (Subtype.ext (SetLike.ext fun w => (hw w).1))
  choose w hw using this
  refine ⟨insert z ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_finite (k := κ) z).toFinset.image w), fun W hW => hw W (hW _ ?_)⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 fun h0 =>
    hz ((hW z (by simp)).1 ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord W z).2 h0.ge))))

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra M Ω] [Algebra κ Ω] [IsScalarTower κ M Ω]

theorem exists_fieldCurve_of_generators {K : Type} [Field K] [CharZero K] [Algebra K Ω]
    (hΩ : Algebra.trdeg K Ω = 1)
    (hκ : ∀ x : Ω, x ∈ algebraicClosure K Ω ↔ x ∈ Set.range (algebraMap κ Ω)) (h : ProPGrothendieck.IsFunctionFieldOfGenus κ M g)
    {s : Finset M} (hs : adjoin κ (s : Set M) = ⊤) {u : M} (hus : u ∈ s)
    (hu : u ∉ Set.range (algebraMap κ M))
    (hK : algebraicClosure K (adjoin K (algebraMap M Ω '' s)) = ⊥) (S : Finset (Res.Place κ M))
    (hS : ∀ V ∈ S, ∀ W : Res.Place κ M, (∀ z ∈ s, z ∈ W.1 ↔ z ∈ V.1) → W = V) :
    ∃ C : FieldCurve K, C.HasGenus g ∧ C.geometricCusps.ncard = S.card := by
  have hconst (z : M) :
      algebraMap M Ω z ∈ algebraicClosure K Ω ↔ z ∈ Set.range (algebraMap κ M) := by
    simp [hκ, IsScalarTower.algebraMap_apply κ M Ω]
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have hg := ProPGrothendieck.gn_adjoin_algebraicClosure hκ hs h
  have hmem := ProPGrothendieck.mem_adjoin_image_iff_mem_range_algebraMap hκ hs
  rw [← ProPGrothendieck.constantExtension_adjoin_eq_adjoin_algebraicClosure] at hg hmem
  have hfg := fg_adjoin_of_finite (F := K) (s.finite_toSet.image (algebraMap M Ω))
  have hsF := subset_adjoin K (algebraMap M Ω '' s)
  generalize adjoin K (algebraMap M Ω '' s) = F at hK hg hmem hfg hsF
  obtain ⟨hF, hFΩ⟩ := ProPGrothendieck.trdeg_eq_one_and_isAlgebraic_of_transcendental_mem hΩ F (hsF ⟨u, hus, rfl⟩) fun ha =>
    hu ((hconst u).1 (mem_algebraicClosure_iff.2 ha))
  let f : M →+* GeometricFunctionField F := (algebraMap M Ω).codRestrict _ fun z => (hmem _).2 ⟨z, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : M ≃+* GeometricFunctionField F, ∀ z, (e z : Ω) = algebraMap M Ω z :=
    ⟨.ofBijective f ⟨f.injective, fun x => ((hmem x).1 x.2).imp fun _ hz => Subtype.ext hz⟩,
      fun _ => rfl⟩
  obtain ⟨p, hp⟩ := exists_equiv_places (κ := κ) (κ' := algebraicClosure K Ω) e fun z => by
    rw [← hconst, ← he]
    exact ⟨fun ⟨c, hc⟩ => hc ▸ c.2, fun hz => ⟨⟨_, hz⟩, rfl⟩⟩
  have hcusps : {P : Res.Place (algebraicClosure K Ω) (GeometricFunctionField F) |
      P.1.comap (geometricFunctionFieldInclusion F) ∈ (fun V => (p V).1.comap (geometricFunctionFieldInclusion F)) '' S} = p '' S := by
    ext P
    obtain ⟨W, rfl⟩ := p.surjective P
    refine ⟨fun ⟨V, hV, hVW⟩ => ⟨V, hV, congrArg p (hS V hV W fun z hz => ?_).symm⟩,
      fun ⟨V, hV, hVW⟩ => ⟨V, hV, by simp only [hVW]⟩⟩
    rw [← hp, ← hp, show e z = geometricFunctionFieldInclusion F ⟨_, hsF ⟨z, hz, rfl⟩⟩ from Subtype.ext (he z),
      ← ValuationSubring.mem_comap, ← hVW, ValuationSubring.mem_comap]
  refine ⟨⟨Ω, F, hfg, hF, hK, hFΩ, (fun V => (p V).1.comap (geometricFunctionFieldInclusion F)) '' S, S.finite_toSet.image _⟩,
    hg, (congrArg Set.ncard hcusps).trans ?_⟩
  rw [Set.ncard_image_of_injective _ p.injective, Set.ncard_coe_finset]

theorem exists_fieldCurve_of_genus (k : Type) [Field k] [NumberField k] [Algebra k κ]
    [Algebra.IsAlgebraic k κ] [Algebra.IsAlgebraic M Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    (h : ProPGrothendieck.IsFunctionFieldOfGenus κ M g) (n : ℕ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (C : FieldCurve K),
      C.HasGenus g ∧ C.geometricCusps.ncard = n := by
  classical
  have : Infinite (Res.Place κ M) := by
    obtain ⟨_, _, _, -⟩ := h
    exact AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.infinite_places
  obtain ⟨S, rfl⟩ := Infinite.exists_subset_card_eq (Res.Place κ M) n
  obtain ⟨V₀⟩ : Nonempty (Res.Place κ M) := inferInstance
  obtain ⟨u, hu⟩ := exists_notMem V₀
  obtain ⟨⟨s₀, hs₀⟩, hM, -⟩ := ProPGrothendieck.fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus h
  choose t ht using exists_finset_separating h
  obtain ⟨s, hs, hus, hts⟩ : ∃ s : Finset M, adjoin κ (s : Set M) = ⊤ ∧ u ∈ s ∧ ∀ V ∈ S, t V ⊆ s :=
    ⟨s₀ ∪ insert u (S.biUnion t),
      top_unique (hs₀ ▸ adjoin.mono _ _ _ (Finset.coe_subset.2 Finset.subset_union_left)),
      by simp, fun V hV z hz => by simp [Finset.subset_biUnion_of_mem t hV hz]⟩
  have hΩ : Algebra.trdeg k Ω = 1 := by
    rw [← trdeg_add_eq k κ (A := Ω), ← trdeg_add_eq κ M (A := Ω), hM, trdeg_eq_zero, trdeg_eq_zero,
      add_zero, zero_add]
  obtain ⟨K, _, hK⟩ := ProPGrothendieck.exists_finiteDimensional_algebraicClosure_adjoin_eq_bot hΩ (s.image (algebraMap M Ω))
  rw [Finset.coe_image] at hK
  rw [← trdeg_add_eq k K (A := Ω), trdeg_eq_zero, zero_add] at hΩ
  refine ⟨K, inferInstance, .of_module_finite k K, exists_fieldCurve_of_generators hΩ (fun x => ?_)
    h hs hus (fun ⟨c, hc⟩ => hu (hc ▸ V₀.2.1 c)) hK S
    fun V hV W hW => ht V W fun z hz => hW z (hts V hV hz)⟩
  rw [mem_algebraicClosure_iff']
  refine ⟨fun hx => ?_, fun ⟨c, hc⟩ =>
    hc ▸ ((Algebra.IsIntegral.isIntegral (R := k) c).algebraMap (B := Ω)).tower_top⟩
  exact minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
    (minpoly.irreducible (isIntegral_trans (R := k) x hx).tower_top))

end Layers.CurvesOfType

theorem FieldCurve.exists_of_type (g n : ℕ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (C : FieldCurve K), C.HasGenus g ∧ C.geometricCusps.ncard = n := by
  obtain ⟨k, _, _⟩ : ∃ (k : Type) (_ : Field k), NumberField k := ⟨ℚ, _, inferInstance⟩
  obtain ⟨M, _, _, h, -⟩ := ProPGrothendieck.exists_function_field_of_genus (AlgebraicClosure k) g
  let : Algebra k (AlgebraicClosure M) :=
    ((algebraMap (AlgebraicClosure k) _).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure M) := .of_algebraMap_eq fun _ => rfl
  exact Layers.CurvesOfType.exists_fieldCurve_of_genus (Ω := AlgebraicClosure M) k h n

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
