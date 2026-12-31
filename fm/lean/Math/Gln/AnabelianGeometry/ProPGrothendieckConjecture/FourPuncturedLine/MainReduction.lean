import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GaloisKernel.Main

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField IsLocalRing
theorem isAlgebraic_of_isAlgebraic_algebraicClosure₂ (K k : Type) [Field K] [Field k] [Algebra K k] [Algebra.IsAlgebraic (algebraicClosure K k) k] : Algebra.IsAlgebraic K k := .trans K (algebraicClosure K k) k
theorem exists_algClosed_transcendence_degree_one (K : Type) [Field K] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (t : Ω), Transcendental K t ∧ Algebra.IsAlgebraic K⟮t⟯ Ω := by
  let Ω := AlgebraicClosure (RatFunc K)
  let t : Ω := algebraMap (RatFunc K) Ω RatFunc.X
  have n : Transcendental K t := (transcendental_algebraMap_iff (algebraMap (RatFunc K) Ω).injective).2 RatFunc.transcendental_X
  exact ⟨Ω, _, _, inferInstance, t, n, ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc K) x).ringHom_of_comp_eq (RatFunc.algEquivOfTranscendental t n) (RingHom.id Ω) (AlgEquiv.injective _) (RingHom.ext fun y => by
    refine (RatFunc.algEquivOfTranscendental_apply t n y).trans ?_
    simp only [t, Polynomial.aeval_algebraMap_apply, ← map_div₀, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.num_div_denom]
    rfl)⟩⟩
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω}
theorem exists_isPadicPlaceAtPoint (n : Transcendental ℚ t) [a : Algebra.IsAlgebraic ℚ⟮t⟯ Ω] {q : ℚ} (q0 : q ≠ 0) (q1 : q ≠ 1) : ∃ V e, IsPadicPlaceAtPoint (p := p) t V e q := by
  obtain ⟨V, -, h, l⟩ := FinitelyGeneratedFields.exists_valuationSubring_valuation_sub_const_lt_one t n q
  let φ : ℚ →+* ResidueField V := (residue V).comp ((algebraMap ℚ Ω).codRestrict V h)
  have : CharZero (ResidueField V) := (RingHom.charZero_iff φ.injective).1 inferInstance
  have k : ∀ (x : V) (c : ℚ), V.valuation (x - algebraMap ℚ Ω c) < 1 → residue V x = c := fun x c o => by
    rw [← eq_ratCast φ c, ← sub_eq_zero]
    exact (map_sub (residue V) x ⟨_, h c⟩).symm.trans ((DiscVertices.residue_eq_zero_iff_valuation_lt_one₅ V _).2 o)
  have : Algebra.IsAlgebraic ℚ⟮t⟯.toSubfield Ω := a
  have : Algebra.IsAlgebraic (algebraicClosure ℚ (ResidueField V)) (ResidueField V) :=
    DiscVertices.isAlgebraic_residueField_of_residue_mem V ℚ⟮t⟯.toSubfield (algebraicClosure ℚ (ResidueField V)).toSubfield fun x m => by
      obtain ⟨c, o⟩ := HigherDimensionalSources.exists_valuation_sub_algebraMap_lt_one₆ h l n m x.2
      rw [k x c o]
      exact SubfieldClass.ratCast_mem _ c
  have := isAlgebraic_of_isAlgebraic_algebraicClosure₂ ℚ (ResidueField V)
  let g : ResidueField V →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  refine ⟨V, g.toRingHom.comp (residue V), by exact_mod_cast q0, by exact_mod_cast q1, fun y => ?_, HigherDimensionalSources.coordinate_mem_valuationSubring h l, ?_⟩
  · rw [RingHom.comp_apply, map_eq_zero, DiscVertices.residue_eq_zero_iff_valuation_lt_one₅]
  · rw [RingHom.comp_apply, k _ q l, map_ratCast, map_ratCast]
omit [Algebra ℚ Ω] in
theorem inv_mapsTo_valuationSubring_of_mapsTo {K : Type} [Field K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (V : ValuationSubring Ω) {γ : Ω ≃ₐ[K] Ω} (h : ∀ y ∈ V, γ y ∈ V) : ∀ y ∈ V, γ⁻¹ y ∈ V := fun y m => by
  have i := (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  have f : (((minpoly K y).rootSet Ω) ∩ V).Finite := (Polynomial.rootSet_finite _ _).inter_of_left _
  have s := (f.injOn_iff_bijOn_of_mapsTo (f := γ) fun z o => ⟨Polynomial.rootSet_mapsTo γ.toAlgHom o.1, h z o.2⟩).1 γ.injective.injOn
  obtain ⟨z, o, rfl⟩ := s.surjOn ⟨Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, minpoly.aeval K y⟩, m⟩
  rw [show γ⁻¹ (γ z) = z from γ.symm_apply_apply z]
  exact o.2
end
theorem rationalPointsAreMembers_of_rationalPointSection (p : ℕ) [Fact p.Prime] (pt : ProPGrothendieck.FourPuncturedLine.RationalPointSection p) : ProPGrothendieck.FourPuncturedLine.RationalPointsAreMembers p := fun hp q q0 q1 H => by
  obtain ⟨Ω, _, _, _, t, n, a⟩ := exists_algClosed_transcendence_degree_one ℚ
  obtain ⟨V, e, A⟩ := exists_isPadicPlaceAtPoint (p := p) n q0 q1
  let S : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) := ⟨⟨⟨{γ | ∀ y ∈ V, γ y ∈ V}, fun u w y m => u _ (w y m)⟩, fun _ m => m⟩, fun u => inv_mapsTo_valuationSubring_of_mapsTo V u⟩
  refine H Ω t _ V e q hp n a (pt Ω t V e q S hp n a A fun _ => Iff.rfl) A (fun γ ⟨_, u⟩ => Subgroup.mem_sup_left fun y m => (u ⟨y, m⟩).1) ?_ rfl
  have : q ^ 2 - q + 1 ≠ 0 := by nlinarith [sq_nonneg (2 * q - 1)]
  exact_mod_cast this
end ProPGrothendieck.FourPuncturedLine
