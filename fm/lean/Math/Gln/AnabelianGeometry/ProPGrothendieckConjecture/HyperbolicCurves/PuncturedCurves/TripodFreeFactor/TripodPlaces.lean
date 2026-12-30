import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.PlaceBelow
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.ThreeCusps

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.CurvesBelowTowersStatements
theorem pl_of_comap_eq_place {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {P : Place (algebraicClosure K Ω) (GeometricFunctionField L)} {O : ValuationSubring Ω}
    (e : O.comap (algebraMap (GeometricFunctionField L) Ω) = P.1) : IsPlaceTrivialOnConstants K O :=
  ⟨fun o => P.2.2 (by rw [← e, o]; rfl), fun z hz => e.ge (P.2.1 ⟨z, mem_algebraicClosure_iff.2 hz⟩)⟩
theorem exists_freeBasis_first_inertial {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} [Algebra.IsAlgebraic L Ω]
    [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] (d : Algebra.trdeg K L = 1)
    {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosure K →+* PadicAlgCl p) {n m : ℕ} (hn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n) (b : Fin (m + 2) → Place (algebraicClosure K Ω) (GeometricFunctionField L))
    (b1 : Function.Injective b) (b2 : ∀ V (v : IsPlaceTrivialOnConstants K V), (∃ i, b i = placeBelowValuationSubring L v) ↔ V.comap (algebraMap L Ω) ∈ C) {O : ValuationSubring Ω} (o : O.comap (algebraMap _ Ω) = (b 0).1) :
    ∃ z : Fin (2 * n + m + 1) → ProPGrothendieck.Ge L, CurveFamilyReduction.Ine (z 0).1 O ∧ isFreeBasisUnramifiedOutside L C z := by
  classical
  have := isAlgebraic_constant_extension (L := L)
  have : CharZero (GeometricFunctionField L) := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField L) Ω
  have hin : ∀ V, IsPlaceTrivialOnConstants K V → ∀ s : Ge L, (∀ z, z ∈ V ↔ s.1 z ∈ V) ↔ CurveFamilyReduction.Ine s.1 V := fun V v s =>
    mem_iff_map_mem_iff_valuation_sub_lt_one (k := algebraicClosure K Ω) V s.1.toRingEquiv (geometricGroup_fixes_algebraicClosure L s) (isRationalPlace_algebraicClosure L d v).hr
  let ψ := geometricGroupEquiv L
  have hc : Continuous ψ := continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Ge L).subtype.comp ψ.toMonoidHom) fun _ _ => rfl)
  have hc' : Continuous ψ.symm := (hc.homeoOfEquivCompactToT2 (f := ψ.toEquiv)).symm.continuous
  obtain ⟨z, z1, z2⟩ := existsUnique_hom_unramified_outside (ι.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom) hn (Finset.univ.image b) b ⟨b1, by simp⟩ O o
  refine ⟨ψ ∘ z, (hin O (pl_of_comap_eq_place o) _).1 z1, fun T _ _ a => ?_⟩
  obtain ⟨t, ⟨⟨t1, t2⟩, t3⟩, tu⟩ := z2 T a
  refine ⟨t.comp ψ.symm.toMonoidHom, ⟨⟨t1.preimage hc', fun V v c s i => t2 (placeBelowValuationSubring L v) V _ (fun h => c ((b2 V v).1 (by simpa using h))) ⟨rfl, (hin V v s).2 i⟩⟩, t3⟩, fun s ⟨⟨s1, s2⟩, s3⟩ => ?_⟩
  rw [← tu (s.comp ψ.toMonoidHom) ⟨⟨s1.preimage hc, fun P V δ h i => s2 V (pl_of_comap_eq_place i.1) (fun c => h ?_) _ ((hin V (pl_of_comap_eq_place i.1) _).1 i.2)⟩, s3⟩]
  · rfl
  obtain ⟨j, e⟩ := (b2 V (pl_of_comap_eq_place i.1)).2 c
  exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, e.trans (Subtype.ext i.1)⟩
theorem tripodPlaces_b : DJb := by
  classical
  intro p _ K Ω _ _ _ _ _ L _ C ⟨ι⟩ f d c ⟨W, hW⟩ V v m
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨n, hn, fin⟩ := exists_genus_and_finite_places_above L d f
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L)), ∀ P, P ∈ S ↔ P.1.comap (geometricFunctionFieldInclusion L) ∈ C := ⟨_, fun _ => (fin C c).mem_toFinset⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Finset.one_lt_card.2 ⟨_, (hS (placeBelowValuationSubring L (hW 1).1)).2 (hW 1).2.1, _, (hS (placeBelowValuationSubring L (hW 0).1)).2 (hW 0).2.1, fun e => by
    obtain ⟨g, h⟩ := exists_conj_of_placeBelow_eq L _ _ e
    exact zero_ne_one ((hW 0).2.2 1 g.1 g.2 (SetLike.ext h))⟩ : 2 ≤ S.card)
  obtain ⟨q, hq⟩ : ∃ q : Fin (r + 2) ≃ S, q 0 = ⟨placeBelowValuationSubring L v, (hS _).2 m⟩ :=
    ⟨(S.equivFinOfCardEq hr).symm.trans (Equiv.swap ((S.equivFinOfCardEq hr).symm 0) _), Equiv.swap_apply_left ..⟩
  exact ⟨_, exists_freeBasis_first_inertial d ι hn (fun i => q i) (Subtype.val_injective.comp q.injective)
    (fun U u => .trans ⟨fun ⟨i, e⟩ => e ▸ (q i).2, fun h => ⟨q.symm ⟨_, h⟩, by simp⟩⟩ (hS (placeBelowValuationSubring L u))) (by rw [hq]; rfl)⟩
theorem tripodPlaces_t : DJt := by
  intro p _ K Ω _ _ _ _ _ L _ C ⟨ι⟩ f d c t E ⟨n, h⟩
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨d, _⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (klT.symm.trans d) _ (mem_adjoin_simple_self K t) n
  obtain ⟨b, b1, b2⟩ := exists_three_places_of_t_mul_one_sub n.algebraicClosure (constantExtension_adjoin_eq_adjoin_algebraicClosure {t})
  obtain ⟨O, o⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) (b 0).1
  obtain ⟨z, -, hz⟩ := exists_freeBasis_first_inertial (C := E) (m := 1) d ι (((gn_holds₂ _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _)
    ((RatFunc.algEquivOfTranscendental t n.algebraicClosure).trans (equivOfEq (constantExtension_adjoin_eq_adjoin_algebraicClosure {t}).symm)).toRingEquiv (AlgEquiv.commutes _) 0).2 rfl) b b1
    (fun V v => (exists_congr fun _ => Subtype.ext_iff).trans ((b2 V ⟨v.1, fun x a => v.2 x ((isAlgebraic_algebraicClosure_iff_base x).1 a)⟩).trans (not_iff_comm.1 (h V v)))) o
  exact ⟨z, hz⟩
end ProPGrothendieck.HyperbolicCurves
