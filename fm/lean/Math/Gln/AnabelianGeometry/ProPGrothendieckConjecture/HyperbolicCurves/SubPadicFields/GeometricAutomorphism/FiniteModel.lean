import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.CurvesBelowTowersStatements AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {k K Ω : Type} [Field k] [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
theorem fg_fin (f : L.FG) (d : Algebra.trdeg K L = 1) {F : Type} [Field F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (h : ∀ x, algebraMap F Ω x ∈ L) {D : Set (ValuationSubring F)} (c : D.Finite) :
    ∃ T : Set (ValuationSubring L), T.Finite ∧ ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → V.comap (algebraMap F Ω) ∈ D → V.comap (algebraMap L Ω) ∈ T := by
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨A, rfl⟩ := f
  obtain ⟨x, x1, x2, _⟩ := exists_transcendental_over_algebraicClosure _ d
  obtain ⟨n, hn⟩ := exists_genus_of_adjoin_finset x x2 A (GeometricFunctionField (adjoin K (A : Set Ω))) (le_antisymm (adjoin.mono _ _ _ (subset_adjoin K _)) (adjoin_le_iff.2
    (show adjoin K (A : Set Ω) ≤ (adjoin (algebraicClosure K Ω) (A : Set Ω)).restrictScalars K from adjoin_le_iff.2 (subset_adjoin (algebraicClosure K Ω) _)))) (subset_adjoin _ _ x1)
  generalize adjoin K (A : Set Ω) = L at *
  let _ : Algebra F (GeometricFunctionField L) := ((algebraMap F Ω).codRestrict (GeometricFunctionField L) fun x => subset_adjoin _ _ (h x)).toAlgebra
  have : IsScalarTower F (GeometricFunctionField L) Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F (GeometricFunctionField L) := .tower_bot_of_injective (A := Ω) (algebraMap (GeometricFunctionField L) Ω).injective
  refine ⟨_, (finite_places_comap_mem hn D c).image fun W => W.1.comap (geometricFunctionFieldInclusion L), fun V v m => ⟨⟨V.comap (algebraMap (GeometricFunctionField L) Ω), fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2), fun e => v.1
    (valuationSubring_eq_top_of_isAlgebraic (A := F) V fun a => (e.ge trivial : algebraMap F (GeometricFunctionField L) a ∈ V.comap (algebraMap (GeometricFunctionField L) Ω)))⟩, m, rfl⟩⟩
theorem fg_mod [Algebra k K] [Algebra k Ω] [IsScalarTower k K Ω] (f : L.FG) (d : Algebra.trdeg K L = 1) {C : Set (ValuationSubring L)} (c : C.Finite) {t : Ω} (m : t ∈ L)
    [Algebra.IsAlgebraic k⟮t⟯ Ω] : ∃ (M : IntermediateField k Ω) (D : Set (ValuationSubring M)), M.FG ∧ k⟮t⟯ ≤ M ∧ (∀ x ∈ M, x ∈ L) ∧ L ≤ adjoin K M ∧ D.Finite ∧
      (∀ a : Ω ≃ₐ[k] Ω, a t = t → (∀ x ∈ L, a x ∈ L) → ∀ z ∈ M, a z ∈ M) ∧ ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C) := by
  have h : k⟮t⟯ ≤ L.restrictScalars k := adjoin_simple_le_iff.2 m
  obtain ⟨T, t1, t2⟩ := fg_fin f d (F := k⟮t⟯) (fun x => h x.2) (c.image (·.comap ((algebraMap k⟮t⟯ Ω).codRestrict L fun x => h x.2)))
  choose x hx using fun W W' : ValuationSubring L => show ∃ x, (x ∈ W ↔ x ∈ W') → W = W' from (em (W = W')).elim (fun e => ⟨0, fun _ => e⟩) fun e =>
    (not_forall.1 fun o => e (ValuationSubring.ext _ _ o)).imp fun _ o => (absurd · o)
  obtain ⟨A, a⟩ := f
  let A' : Set Ω := insert t A ∪ Set.image2 (fun W W' => (x W W').1) C T
  let S : Set Ω := (⋃ y ∈ A', (minpoly k⟮t⟯ y).rootSet Ω) ∩ L
  have s : ∀ y ∈ A', y ∈ L → y ∈ adjoin k S := fun y o o' => subset_adjoin _ _ ⟨Set.mem_biUnion o (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), minpoly.aeval _ _⟩), o'⟩
  have l : adjoin k S ≤ L.restrictScalars k := adjoin_le_iff.2 Set.inter_subset_right
  have l' : k⟮t⟯ ≤ adjoin k S := adjoin_simple_le_iff.2 (s t (.inl (.inl rfl)) m)
  refine ⟨adjoin k S, (·.comap ((algebraMap (adjoin k S) Ω).codRestrict L fun x => l x.2)) '' C, fg_adjoin_of_finite ((((A.finite_toSet.insert t).union (c.image2 _ t1)).biUnion
    fun _ _ => Polynomial.rootSet_finite _ _).inter_of_left _), l', l, a.ge.trans (adjoin.mono _ _ _ fun y o => s y (.inl (.inr o)) (a.le (subset_adjoin _ _ o))), c.image _,
    fun g g1 g2 => (adjoin_le_iff.2 fun y o => subset_adjoin _ _ ⟨?_, g2 y o.2⟩ : adjoin k S ≤ (adjoin k S).comap g), fun V v => ⟨fun ⟨W, w, e⟩ => ?_, fun o => ⟨_, o, rfl⟩⟩⟩
  · obtain ⟨z, z1, z2⟩ := Set.mem_iUnion₂.1 o.1
    exact Set.mem_biUnion z1 (Polynomial.rootSet_mapsTo (⟨g, fun u => (adjoin_simple_le_iff.2 g1 : k⟮t⟯ ≤ (RingHom.eqLocusField (g : Ω →+* Ω) (.id Ω)).toIntermediateField g.commutes) u.2⟩ :
      Ω →ₐ[k⟮t⟯] Ω) z2)
  · have o := t2 V v ⟨W, w, ValuationSubring.ext _ _ fun y => SetLike.ext_iff.1 e ⟨y, l' y.2⟩⟩
    exact hx W _ (SetLike.ext_iff.1 e ⟨_, s _ (.inr ⟨W, w, _, o, rfl⟩) (x W _).2⟩) ▸ w
end ProPGrothendieck.HyperbolicCurves
