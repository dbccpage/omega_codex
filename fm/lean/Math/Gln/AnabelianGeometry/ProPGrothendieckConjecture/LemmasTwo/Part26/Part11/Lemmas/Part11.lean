import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open IntermediateField Function
theorem exists_place_valuation_lt_one_of_transcendental {k F : Type} [Field k] [Field F] [Algebra k F] {w : F} (h : Transcendental k w) : ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants k V ∧ V.valuation w < 1 := by
  have : IsIntegrallyClosedIn (integralClosure k F).toSubring F := inferInstanceAs (IsIntegrallyClosedIn (integralClosure k F) F)
  obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := w⁻¹) (R := (integralClosure k F).toSubring) fun o => h (IsAlgebraic.inv_iff.1 (IsIntegral.isAlgebraic o))
  exact ⟨V, ⟨fun o => b (o ▸ trivial), fun z o => a o.isIntegral⟩, (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V w).2 (.inr b)⟩
theorem exists_superset_not_commutator_le_nu {p : ℕ} [hp : Fact p.Prime] {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F] [IsAlgClosed F] {M : IntermediateField k F} {C₀} (cv : Cv M C₀) (s : ProPGrothendieck.IsSubPadic p k) :
    ∃ C ⊇ C₀, Cv M C ∧ ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M C p := by
  have := cv.2.2.2.1
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (cv.2.1 ▸ one_ne_zero : Algebra.trdeg k M ≠ 0)).transcendental
  choose V v w using fun n : Fin 3 => exists_place_valuation_lt_one_of_transcendental (k := k) (w := t.1 - n) fun a => ht (isAlgebraic_iff.2 (by simpa using a.add (isAlgebraic_natCast n)))
  have f := cv.2.2.2.2.union (Set.finite_range fun n => (V n).comap (algebraMap M F))
  have c : Cv M _ := ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, f⟩
  have i : Injective fun n => (V n).comap (algebraMap M F) := fun a b e => by_contra fun o => by
    have u := (V b).valuation.map_sub_lt ((V b).mem_nonunits_iff (x := t.1 - a).1 ((V b).mem_nonunits_iff_or.2 (((V a).mem_nonunits_iff_or.1 ((V a).mem_nonunits_iff.2 (w a))).imp_right (mt (SetLike.ext_iff.1 e (t - a)⁻¹).2)))) (w b)
    rw [sub_sub_sub_cancel_left, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at u
    exact u.elim (fun u => o (Fin.ext (Nat.cast_injective (sub_eq_zero.1 u)).symm)) fun u => u ((v b).2 _ ((isAlgebraic_natCast _).sub (isAlgebraic_natCast _)).inv)
  obtain ⟨x, y, n⟩ := (threePuncturedLineNonabelianQuotient_holds p k F M _ c).2.2 s ((by simp : 3 = (Set.univ : Set (Fin 3)).ncard).trans_le (Set.ncard_le_ncard_of_injOn (fun n => (V n).comap (algebraMap M F)) (fun n _ => ⟨.inr ⟨n, rfl⟩,
    fun e => (v n).1 (valuationSubring_eq_top_of_isAlgebraic (A := M) _ fun z => e.ge (ValuationSubring.mem_top z)), fun c => (v n).2 _ (isAlgebraic_algebraMap c)⟩) i.injOn (f.subset fun _ => And.left)))
  exact ⟨_, Set.subset_union_left, c, fun o => n (o (Subgroup.commutator_mem_commutator trivial trivial))⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
