import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open Polynomial
variable (k : Type) [Field k] [IsAlgClosed k]

theorem isAlgebraic_adjoin_simple_of_transcendental₂ {K : Type} [Field K] [Algebra k K] (x : K) (h : Algebra.IsAlgebraic k⟮x⟯ K) (z : K)
    (hz : Transcendental k z) : Algebra.IsAlgebraic k⟮z⟯ K := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set K)) K := isAlgebraic_adjoin_iff_top.1 h
  have h1 : Algebra.trdeg k K ≤ Cardinal.mk Unit := by
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set K)
  have h2 : AlgebraicIndependent k (fun _ : Unit => z) := algebraicIndependent_unique_type_iff.2 hz
  have := (h2.isTranscendenceBasis_of_trdeg_le_of_finite h1).isAlgebraic_field
  rwa [Set.range_const] at this

theorem rational_residue_of_isAlgebraic : RationalResidueOfAlgebraic k := by
  intro K _ _ x hx O z hz
  by_contra hn
  push Not at hn
  have hc : ∀ c : k, c ≠ 0 → O.1.valuation (algebraMap k K c) = 1 := fun c hc => by
    refine le_antisymm ((O.1.valuation_le_one_iff _).2 (O.2.1 c)) (not_lt.1 fun h => ?_)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero] at h
    exact h.elim hc fun h => h (O.2.1 _)
  have h1 : ∀ c : k, O.1.valuation (z - algebraMap k K c) = 1 := fun c =>
    le_antisymm ((O.1.valuation_le_one_iff _).2 (sub_mem hz (O.2.1 c))) (hn c)
  have hp : ∀ q : k[X], q ≠ 0 → O.1.valuation (aeval z q) = 1 := by
    intro q hq
    rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, aeval_C, map_mul, hc _ (leadingCoeff_ne_zero.2 hq), one_mul,
      map_multiset_prod, map_multiset_prod]
    refine Multiset.prod_eq_one fun y hy => ?_
    simp only [Multiset.mem_map] at hy
    obtain ⟨_, ⟨_, ⟨c, -, rfl⟩, rfl⟩, rfl⟩ := hy
    simpa using h1 c
  have ht : Transcendental k z := by
    rintro ⟨q, hq, h⟩
    simpa [h] using hp q hq
  haveI := isAlgebraic_adjoin_simple_of_transcendental₂ k x hx z ht
  have hs : ∀ y : k⟮z⟯, (y : K) ∈ O.1 := by
    intro y
    obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff _ _).1 y.2
    rw [e, ← O.1.valuation_le_one_iff, map_div₀]
    by_cases hr : r = 0
    · simp [hr]
    by_cases hs : s = 0
    · simp [hs]
    simp [hp r hr, hp s hs]
  refine O.2.2 (top_unique fun y _ => ?_)
  let φ : k⟮z⟯ →+* O.1 := (algebraMap k⟮z⟯ K).codRestrict O.1 hs
  have hi : IsIntegral O.1 y :=
    (Algebra.IsIntegral.isIntegral (R := k⟮z⟯) y).map_of_comp_eq φ (RingHom.id K) (by ext; rfl)
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact w.2
end ProPGrothendieck
