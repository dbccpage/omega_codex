import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.MarkedLine
theorem n2_of (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (cf : ProPGrothendieck.HyperbolicCurves.TrivialActionPreservesCusps) (ib : ProPGrothendieck.HyperbolicCurves.InfiniteImageOfUnitEquation) (nt : ProPGrothendieck.HyperbolicCurves.HyperbolicInfiniteImageOfTripod) (npn : ProPGrothendieck.HyperbolicCurves.NPn) : ProPGrothendieck.HyperbolicCurves.N2 := (fun (_ : TrivialCentraliserInfiniteImageUp) (_ : TrivialActionPreservesCusps) => by
  intro p _ P K Ω₀ Ω E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j hp pP g hL fg tr fin cj sj kj na cφ op ur ga hP mi
  refine npn p P K Ω₀ Ω E L L' C' A e φ j hp pP g hL fg tr fin cj sj kj na cφ op ur ga ?_
  have t1 := (hs_tr L').symm.trans tr
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (t1.trans_ne one_ne_zero)).1
  have m := mem_adjoin_simple_self K t
  have : Algebra.IsAlgebraic K⟮t⟯ Ω := by
    have := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => t)).2 ht).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [t1]) |>.isAlgebraic_field
    rwa [Set.range_const] at this
  have cv : Cv K⟮t⟯ ∅ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t ht
  let y : K⟮t⟯ := ⟨t * (1 - t), mul_mem m (sub_mem (one_mem _) m)⟩
  have y0 : y.1 ≠ 0 := mul_ne_zero (transcendental_inv_and_one_sub ht).1 (transcendental_inv_and_one_sub (transcendental_inv_and_one_sub ht).2.2).1
  have y1 : y ≠ 0 := fun o => y0 (congrArg Subtype.val o)
  have fD := (rationalPointDecomposition_holds K Ω _ ∅ ⊤ cv).2.2 y y1
  generalize hD : {W : ValuationSubring K⟮t⟯ | _} = D at fD
  have c : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap K⟮t⟯ Ω) ∉ D ↔ V.valuation (t * (1 - t)) = 1) := fun V v => by
    rw [← hD, Set.mem_ofPred_eq, and_iff_right fun c => by exact v.2 _ (isAlgebraic_algebraMap c), not_not, valuation_eq_one_iff_mem_and_inv_mem₁₀ y1, valuation_eq_one_iff_mem_and_inv_mem₁₀ y0]
    rfl
  replace cv : Cv K⟮t⟯ D := ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, fD⟩
  exact nt p P K Ω L' C' t D hp (.inr hP) g fg tr fin na ⟨ht, c⟩ (ib p P K Ω _ D hp pP g cv.1 cv.2.1 fD (exists_commutator_notMem_tripod p ht rfl (gs p K K g).1 cv c) hP
    ⟨t, ⟨ht, fun s _ => s.1.commutes ⟨t, m⟩, fun V v o => (valuation_mul_one_sub_eq_one_iff.1 ((c V v).1 o)).1⟩, (transcendental_inv_and_one_sub ht).2.2, fun s _ => s.1.commutes (1 - ⟨t, m⟩), fun V v o => (valuation_mul_one_sub_eq_one_iff.1 ((c V v).1 o)).2⟩ mi)) sm cf
end ProPGrothendieck.HyperbolicCurves
