import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.PoleProduct
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.DensityPrimes
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Frobenius
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.PrimeSums

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
open NumberField Filter Topology Polynomial Galois.PrimeSums

namespace Pole

theorem not_summable (four : IntegralRep.Main) (K : Type) [Field K] [NumberField K] :
    ¬ Summable fun v : Place K => weight v 1 := by
  intro h
  obtain ⟨s, hlt, hs⟩ := (((Galois.Density.tendsto_series K four).eventually_gt_atTop
    (∑' v : (Set.univ : Set (Place K)), weight v.1 1)).and self_mem_nhdsWithin).exists
  refine hlt.not_ge (Summable.tsum_le_tsum (fun v => ?_) ((summable_weight hs).subtype _) (h.subtype _))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (two_le_absNorm v.1))
    (neg_le_neg (le_of_lt hs))

theorem eval_map_reverse {k : Type} [Field k] (j : k →+* ℂ) {P : k[X]} (hP : P.Monic) {x : ℂ}
    (hx : x ≠ 0) : (P.reverse.map j).eval x = ((P.map j).roots.map fun z => 1 - z * x).prod := by
  have := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reverse_mul_pow j x⁻¹ P
  have hz (z : ℂ) : x⁻¹ - z = (1 - z * x) * x⁻¹ := by field_simp
  have splits := IsAlgClosed.splits (P.map j)
  rw [invOf_eq_inv, inv_inv, ← eval_map, ← eval_map, splits.eval_eq_prod_roots_of_monic (hP.map j),
    funext hz, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    ← splits.natDegree_eq_card_roots, natDegree_map] at h
  exact mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero hx)) h

end Pole

theorem poleOfZetaFactor (four : IntegralRep.Main) : PoleOfZetaFactor := by
  rintro K _ _ ℓ N _ ρ ι ⟨b, hb, hρ⟩ ⟨S, f, ⟨Q, c, hQ, hf⟩, analytic⟩
  choose φ hφ using Galois.exists_isFrobenius (K := K)
  let j := ι.toRingHom.comp (algebraMap ℚ_[ℓ] _)
  replace hQ (v : {v // v ∉ S}) := (hQ v.1 v.2).2 _ (hφ v.1)
  refine Pole.not_analyticOnNhd (q := fun v : {v // v ∉ S} => v.1.asIdeal.absNorm) (N := N) (c := c)
    (P := fun v => (Q v.1).map j) (fun v => mod_cast two_le_absNorm v.1) hb
    (fun t ht => (summable_weight ht).subtype _)
    (mt (S.summable_compl_iff (f := (weight · 1))).1 (Pole.not_summable four K))
    (fun v => ?_) ?_ (fun s hs => ?_) analytic
  · rw [eval_zero_map, ← hQ v, Matrix.eval_charpolyRev, map_one]
  · filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually hρ] with v hv
    obtain ⟨Z, hroots, hZ⟩ := hv _ (hφ v.1)
    rw [matrixOver, Matrix.charpoly_map, Polynomial.map_map] at hroots
    refine ⟨Z, ?_, hZ, fun x hx => ?_⟩
    · exact (Multiset.card_le_card (le_add_self.trans hroots.ge)).trans
        ((card_roots' _).trans (by simp))
    · rw [← hQ v, ← Matrix.reverse_charpoly, Pole.eval_map_reverse j (Matrix.charpoly_monic _) hx,
        hroots]
  · simp only [eval_map]
    exact hf s hs

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
