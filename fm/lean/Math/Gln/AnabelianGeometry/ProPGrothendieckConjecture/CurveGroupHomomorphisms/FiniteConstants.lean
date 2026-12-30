import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

theorem fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] {n : ℕ} (h : IsFunctionFieldOfGenus k M n) :
    (⊤ : IntermediateField k M).FG ∧ Algebra.trdeg k M = 1 ∧ ∃ u : M, ∀ z, z ^ 2 ≠ u := by
  obtain ⟨i, j, l, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have : Algebra.EssFiniteType (Polynomial k) (RatFunc k) := .of_isLocalization _ (nonZeroDivisors (Polynomial k))
    have : Algebra.EssFiniteType k (RatFunc k) := .comp k (Polynomial k) (RatFunc k)
    have : Algebra.EssFiniteType k M := .comp k (RatFunc k) M
    exact fg_top k M
  · have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) := IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))
    rw [← trdeg_add_eq k (RatFunc k) (A := M), ← trdeg_add_eq k (Polynomial k) (A := RatFunc k), Polynomial.trdeg_of_isDomain,
      trdeg_eq_zero, trdeg_eq_zero, add_zero, add_zero]
  · obtain ⟨V⟩ := FunctionFieldAdelesRiemannRoch.exists_place (k := k) (F := M)
    obtain ⟨u, -, hu⟩ := FunctionFieldAdelesRiemannRoch.exists_ord_eq V 1
    refine ⟨u, fun z hz => ?_⟩
    rw [← hz, FunctionFieldAdelesRiemannRoch.ord_pow] at hu
    omega

section
variable {K k M Ω : Type} [Field K] [Field k] [Field M] [Field Ω] [Algebra K Ω] [Algebra k M] [Algebra k Ω] [Algebra M Ω]
  [IsScalarTower k M Ω] (hk : ∀ x : Ω, x ∈ algebraicClosure K Ω ↔ x ∈ Set.range (algebraMap k Ω))
  {s : Set M} (hs : adjoin k s = ⊤)
include hk hs

theorem mem_adjoin_image_iff_mem_range_algebraMap (x : Ω) : x ∈ adjoin (algebraicClosure K Ω) (algebraMap M Ω '' s) ↔ x ∈ Set.range (algebraMap M Ω) := by
  have e : Set.range (algebraMap (algebraicClosure K Ω) Ω) = Set.range (algebraMap k Ω) :=
    Set.ext fun x => (Iff.trans ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩ (hk x))
  have e2 := adjoin_map k s (IsScalarTower.toAlgHom k M Ω)
  rw [hs] at e2
  rw [← mem_toSubfield, adjoin_toSubfield, e, ← adjoin_toSubfield, mem_toSubfield]
  refine Iff.trans (by rw [e2]; rfl) (b := x ∈ (⊤ : IntermediateField k M).map (IsScalarTower.toAlgHom k M Ω)) ?_
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, mem_top, hy⟩⟩

theorem gn_adjoin_algebraicClosure [CharZero k] [IsAlgClosed k] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {n : ℕ}
    (h : IsFunctionFieldOfGenus k M n) : IsFunctionFieldOfGenus (algebraicClosure K Ω) (adjoin (algebraicClosure K Ω) (algebraMap M Ω '' s)) n := by
  let _ : Algebra k (algebraicClosure K Ω) := ((algebraMap k Ω).codRestrict _ fun c => (hk _).2 ⟨c, rfl⟩).toAlgebra
  let f : M →+* adjoin (algebraicClosure K Ω) (algebraMap M Ω '' s) :=
    (algebraMap M Ω).codRestrict _ fun c => (mem_adjoin_image_iff_mem_range_algebraMap hk hs _).2 ⟨c, rfl⟩
  refine genus_transport_of_ringEquiv (k' := algebraicClosure K Ω) (fun x => ((hk x).1 x.2).imp fun c hc => Subtype.ext hc)
    (RingEquiv.ofBijective f ⟨f.injective, fun x => ((mem_adjoin_image_iff_mem_range_algebraMap hk hs x).1 x.2).imp fun c hc => Subtype.ext hc⟩)
    (fun c => Subtype.ext (IsScalarTower.algebraMap_apply k M Ω c).symm) h
end

theorem exists_curve_genus_with_doubleCover (F k M Ω : Type) [Field F] [CharZero F] [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Field Ω] [IsAlgClosed Ω]
    [Algebra F k] [Algebra.IsAlgebraic F k] [Algebra k M] [Algebra M Ω] [Algebra.IsAlgebraic M Ω] [Algebra k Ω] [IsScalarTower k M Ω]
    [Algebra F Ω] [IsScalarTower F k Ω] {g : ℕ} (h : IsFunctionFieldOfGenus k M g) :
    ∃ (K : IntermediateField F Ω) (_ : FiniteDimensional F K) (_ : CharZero (algebraicClosure K Ω))
      (_ : IsAlgClosed (algebraicClosure K Ω)) (A L : IntermediateField K Ω),
      A ≤ L ∧ Cv A ∅ ∧ Cv L ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField A) g ∧ relfinrank (CurvesBelowTowersStatements.GeometricFunctionField A) (CurvesBelowTowersStatements.GeometricFunctionField L) = 2 := by
  classical
  obtain ⟨⟨s0, hs0⟩, ht, u, hu⟩ := fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus h
  have hs : adjoin k (insert u (s0 : Set M)) = ⊤ := top_unique (hs0 ▸ adjoin.mono _ _ _ (Set.subset_insert _ _))
  have h1 : Algebra.trdeg F Ω = 1 := by
    rw [← trdeg_add_eq F k (A := Ω), ← trdeg_add_eq k M (A := Ω), ht, trdeg_eq_zero, trdeg_eq_zero, add_zero, zero_add]
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω u) two_pos
  obtain ⟨K, hK, hb⟩ := exists_finiteDimensional_algebraicClosure_adjoin_eq_bot h1 (insert y ((insert u s0).image (algebraMap M Ω)))
  have hfg := fg_adjoin_finset (F := K) (insert y ((insert u s0).image (algebraMap M Ω)))
  rw [Finset.coe_insert, Finset.coe_image, Finset.coe_insert] at hb hfg
  have h2 : Algebra.trdeg K Ω = 1 := by rwa [← trdeg_add_eq F K (A := Ω), trdeg_eq_zero, zero_add] at h1
  have hk : ∀ x : Ω, x ∈ algebraicClosure K Ω ↔ x ∈ Set.range (algebraMap k Ω) := fun x => by
    refine ⟨fun hx => ?_, fun ⟨c, hc⟩ => ?_⟩
    · have : IsIntegral k x := (isIntegral_trans (R := F) x (mem_algebraicClosure_iff'.1 hx)).tower_top
      exact minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))
    · exact mem_algebraicClosure_iff'.2 (hc ▸ ((Algebra.IsIntegral.isIntegral (R := F) c).algebraMap (B := Ω)).tower_top)
  have hy' : y ∉ Set.range (algebraMap M Ω) := fun ⟨z, hz⟩ => hu z ((algebraMap M Ω).injective (by rw [map_pow, hz, hy]))
  have hut : Transcendental K (algebraMap M Ω u) := fun ha => by
    obtain ⟨c, hc⟩ := (hk y).1 (mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow two_pos (hy ▸ ha)))
    exact hy' ⟨algebraMap k M c, by rw [← IsScalarTower.algebraMap_apply, hc]⟩
  have hle : adjoin K (algebraMap M Ω '' insert u (s0 : Set M)) ≤ adjoin K (insert y (algebraMap M Ω '' insert u (s0 : Set M))) :=
    adjoin.mono _ _ _ (Set.subset_insert _ _)
  have hm : algebraMap M Ω u ∈ adjoin K (algebraMap M Ω '' insert u (s0 : Set M)) :=
    subset_adjoin _ _ (Set.mem_image_of_mem _ (Set.mem_insert _ _))
  have hL : Cv (adjoin K (insert y (algebraMap M Ω '' insert u (s0 : Set M)))) ∅ :=
    ⟨hfg, (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 _ (hle hm) hut).1, hb, (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 _ (hle hm) hut).2, Set.finite_empty⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hc : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨K, hK, this, hc, _, _, hle, Cv_of_le_of_trdeg_eq_one hL hle (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 _ hm hut).1, hL, ?_, ?_⟩
  · rw [constantExtension_adjoin_eq_adjoin_algebraicClosure]
    exact gn_adjoin_algebraicClosure hk hs h
  · rw [constantExtension_adjoin_eq_adjoin_algebraicClosure, constantExtension_adjoin_eq_adjoin_algebraicClosure]
    exact relfinrank_adjoin_insert_sqrt_eq_two _ ((mem_adjoin_image_iff_mem_range_algebraMap hk hs _).2 ⟨u, hy.symm⟩) fun m => hy' ((mem_adjoin_image_iff_mem_range_algebraMap hk hs _).1 m)

theorem curveWithDoubleCoverExists_holds : CurveWithDoubleCoverExists := by
  intro F _ _ g
  obtain ⟨M, _, _, h, -⟩ := exists_function_field_of_genus (AlgebraicClosure F) g
  let _ : Algebra F (AlgebraicClosure M) :=
    ((algebraMap (AlgebraicClosure F) (AlgebraicClosure M)).comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure M) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨K, hK, i, j, A, L, H⟩ := exists_curve_genus_with_doubleCover F (AlgebraicClosure F) M (AlgebraicClosure M) h
  exact ⟨K, AlgebraicClosure M, _, _, hK, _, _, inferInstance, i, j, A, L, H⟩

end ProPGrothendieck
