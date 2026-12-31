import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting

noncomputable section
namespace ProPGrothendieck
open IntermediateField Polynomial
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (h1 : Algebra.trdeg F Ω = 1) (E : IntermediateField F Ω) {u : Ω} (hu : u ∈ E) (ht : Transcendental F u) :
    Algebra.trdeg F E = 1 ∧ Algebra.IsAlgebraic E Ω := by
  have ha := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero h1 E (trdeg_ne_zero_iff.2 ⟨⟨⟨u, hu⟩, fun h => ht (IntermediateField.isAlgebraic_iff.1 h)⟩⟩)
  refine ⟨?_, ha⟩
  rwa [← trdeg_add_eq F E (A := Ω), trdeg_eq_zero (R := E), add_zero] at h1

theorem algebraicClosure_adjoin_transcendental_eq_bot {u : Ω} (ht : Transcendental F u) : algebraicClosure F F⟮u⟯ = ⊥ := by
  refine bot_unique fun x hx => ?_
  obtain ⟨f, rfl⟩ := (RatFunc.algEquivOfTranscendental u ht).surjective x
  have hf := mem_algebraicClosure_iff.1 ((map_mem_algebraicClosure_iff (RatFunc.algEquivOfTranscendental u ht).toAlgHom).1 hx)
  obtain ⟨c, rfl⟩ : ∃ c, f = RatFunc.C c := by_contra fun h => f.transcendental_of_ne_C h hf
  exact mem_bot.2 ⟨c, ((RatFunc.algEquivOfTranscendental u ht).commutes c).symm⟩

theorem finiteDimensional_adjoin_inf_algebraicClosure [CharZero F] [IsAlgClosed Ω] (h1 : Algebra.trdeg F Ω = 1) (S : Finset Ω) :
    FiniteDimensional F (adjoin F (S : Set Ω) ⊓ algebraicClosure F Ω : IntermediateField F Ω) := by
  obtain ⟨u, ht⟩ := (trdeg_ne_zero_iff.1 (h1 ▸ one_ne_zero : Algebra.trdeg F Ω ≠ 0)).transcendental
  have ha := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 F⟮u⟯ (mem_adjoin_simple_self F u) ht).2
  have : FiniteDimensional F⟮u⟯ (adjoin F⟮u⟯ (S : Set Ω)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨c, hc⟩ := exists_finset_lift_constants_mem_openSubgroup F⟮u⟯ (algebraicClosure_adjoin_transcendental_eq_bot ht) ⟨_, (adjoin F⟮u⟯ (S : Set Ω)).fixingSubgroup_isOpen⟩
  have : FiniteDimensional F (adjoin F (c : Set (algebraicClosure F Ω))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hf : FiniteDimensional F ((adjoin F (c : Set (algebraicClosure F Ω))).map (algebraicClosure F Ω).val) :=
    (equivMap _ _).toLinearEquiv.finiteDimensional
  have hle : adjoin F (S : Set Ω) ⊓ algebraicClosure F Ω ≤ (adjoin F (c : Set (algebraicClosure F Ω))).map (algebraicClosure F Ω).val := by
    rintro x ⟨hx, hx'⟩
    refine ⟨⟨x, hx'⟩, ?_, rfl⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin F (c : Set (algebraicClosure F Ω)))]
    refine (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ => Subtype.ext ?_
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    obtain ⟨s, hs, e⟩ := hc σ fun y hy => hσ y (subset_adjoin _ _ hy)
    have hs' := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs
    rw [← e]
    exact ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv S (s.restrictScalars F).commutes (fun y hy => hs' y (subset_adjoin _ _ hy)) x hx
  exact FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion_injective hle)

theorem exists_finiteDimensional_algebraicClosure_adjoin_eq_bot [CharZero F] [IsAlgClosed Ω] (h1 : Algebra.trdeg F Ω = 1) (S : Finset Ω) :
    ∃ K : IntermediateField F Ω, FiniteDimensional F K ∧ algebraicClosure K (adjoin K (S : Set Ω)) = ⊥ := by
  have hf := finiteDimensional_adjoin_inf_algebraicClosure h1 S
  refine ⟨_, hf, bot_unique fun x hx => ?_⟩
  have h2 : adjoin _ (S : Set Ω) ≤ extendScalars (inf_le_left : adjoin F (S : Set Ω) ⊓ algebraicClosure F Ω ≤ _) :=
    adjoin_le_iff.2 fun y hy => subset_adjoin F (S : Set Ω) hy
  have h3 := (map_mem_algebraicClosure_iff (IntermediateField.val _)).2 hx
  exact mem_bot.2 ⟨⟨x, h2 x.2, isIntegral_trans (x : Ω) (mem_algebraicClosure_iff'.1 h3)⟩, rfl⟩

theorem constantExtension_adjoin_eq_adjoin_algebraicClosure (t : Set Ω) : CurvesBelowTowersStatements.GeometricFunctionField (adjoin F t) = adjoin (algebraicClosure F Ω) t := by
  rw [CurvesBelowTowersStatements.GeometricFunctionField, adjoin_adjoin_right]

theorem relfinrank_adjoin_insert_sqrt_eq_two (t : Set Ω) {y : Ω} (h2 : y ^ 2 ∈ adjoin F t) (h1 : y ∉ adjoin F t) :
    relfinrank (adjoin F t) (adjoin F (insert y t)) = 2 := by
  have hle : adjoin F t ≤ adjoin F (insert y t) := adjoin.mono _ _ _ (Set.subset_insert _ _)
  have e : adjoin (adjoin F t) (insert y t) = (adjoin F t)⟮y⟯ := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (by simp))
    rintro x (rfl | hx)
    · exact mem_adjoin_simple_self _ _
    · exact IntermediateField.algebraMap_mem _ (⟨x, subset_adjoin _ _ hx⟩ : adjoin F t)
  have hm : (X ^ 2 - C (⟨_, h2⟩ : adjoin F t)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h0 : aeval y (X ^ 2 - C (⟨_, h2⟩ : adjoin F t)) = 0 := by simp
  have hi : IsIntegral (adjoin F t) y := ⟨_, hm, h0⟩
  rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin, e, adjoin.finrank hi]
  refine le_antisymm ?_ ((minpoly.two_le_natDegree_iff hi).2 fun ⟨z, hz⟩ => h1 (hz ▸ z.2))
  simpa using natDegree_le_natDegree (minpoly.min _ y hm h0)

end ProPGrothendieck
