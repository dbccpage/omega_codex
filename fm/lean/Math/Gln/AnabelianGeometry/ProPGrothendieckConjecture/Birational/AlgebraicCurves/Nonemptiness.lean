import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.TripodPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ReductionToCurves

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem exists_isAlgClosed_algebraic_over_transcendental (K : Type) [Field K] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (t : Ω), Transcendental K t ∧ Algebra.IsAlgebraic K⟮t⟯ Ω := by
  let Ω := AlgebraicClosure (RatFunc K)
  let t : Ω := algebraMap (RatFunc K) Ω RatFunc.X
  have n : Transcendental K t := (transcendental_algebraMap_iff (algebraMap (RatFunc K) Ω).injective).2 RatFunc.transcendental_X
  exact ⟨Ω, _, _, inferInstance, t, n, ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc K) x).ringHom_of_comp_eq (RatFunc.algEquivOfTranscendental t n) (RingHom.id Ω) (AlgEquiv.injective _) (RingHom.ext fun y => by
    refine (RatFunc.algEquivOfTranscendental_apply t n y).trans ?_
    simp only [t, Polynomial.aeval_algebraMap_apply, ← map_div₀, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.num_div_denom]
    rfl)⟩⟩
theorem nonempty_algebraicClosure_ringHom_of_isAlgClosed (k L M : Type) [Field k] [Field L] [Field M] [Algebra k L] [Algebra.IsAlgebraic k L] [Algebra k M] [IsAlgClosed M] : Nonempty (AlgebraicClosure L →+* M) :=
  let _ : Algebra L M := (IsAlgClosed.lift (R := k) (S := L) (M := M)).toRingHom.toAlgebra
  ⟨(IsAlgClosed.lift (R := L)).toRingHom⟩
theorem exists_commutator_not_mem_nuS_of_isAlgebraic {L Ω : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] {t : Ω} {D} (cv : Cv L⟮t⟯ D) (tp : HyperbolicCurves.IsThreePointSet t D) (p : ℕ) (hp : p.Prime) :
    ∃ x y : Ge L⟮t⟯, x * y * x⁻¹ * y⁻¹ ∉ NuS L⟮t⟯ D {p} := by
  have := Fact.mk hp
  have := cv.2.2.2.1
  obtain ⟨z, hz⟩ := HyperbolicCurves.tripodPlaces_t p L Ω L⟮t⟯ D (nonempty_algebraicClosure_ringHom_of_isAlgClosed ℚ L _) cv.1 cv.2.1 cv.2.2.2.2 t D tp
  obtain ⟨P, _, _, hP, x, y, n⟩ := HigherDimensionalSources.exists_noncommutative_pGroup p
  obtain ⟨f, ⟨⟨f1, f2⟩, f3⟩, -⟩ := hz P ![x, y]
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hP
  refine ⟨z 0, z 1, fun m => n ?_⟩
  have := Subgroup.mem_sInf.1 m f.ker ⟨inferInstance, f1, fun q hq d => (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (n := e) (by
    rw [Subgroup.index_ker] at d
    exact he ▸ d.trans (Subgroup.card_subgroup_dvd_card _))), f2⟩
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, show f (z 0) = x from congrFun f3 0, show f (z 1) = y from congrFun f3 1] at this
  rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
theorem thricePuncturedLineOverAlgebraicFields_holds : ThricePuncturedLineOverAlgebraicFields := fun L _ _ _ ncl => by
  obtain ⟨Ω, _, _, _, t, n, a⟩ := exists_isAlgClosed_algebraic_over_transcendental L
  obtain ⟨D, cv, tp⟩ := HyperbolicCurves.exists_cv_and_tp n
  have m := mem_adjoin_simple_self L t
  exact ⟨⟨⟨L, Ω, L⟮t⟯, cv.1, cv.2.1 ▸ one_ne_zero⟩, D, cv.2.2.2.2, cv.2.1, ‹_›, ncl, exists_commutator_not_mem_nuS_of_isAlgebraic cv tp, t,
    ⟨n, fun s _ => s.1.commutes ⟨t, m⟩, fun V v o => (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 ((tp.2 V v).1 o)).1⟩,
    (HyperbolicCurves.transcendental_inv_and_one_sub n).2.2, fun s _ => s.1.commutes ⟨_, sub_mem (one_mem _) m⟩, fun V v o => (HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 ((tp.2 V v).1 o)).2⟩, ⟨.refl L⟩, t, rfl, tp⟩
end ProPGrothendieck.Birational₂
