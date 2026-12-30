import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WildCyclicCovers.Statement

namespace AbsoluteGrothendieck.WildCyclicCovers.Cy
open Polynomial

theorem coeff_zero_pow_eq_of_dvd_X_pow_sub_C {F : Type} [Field F] (g : F[X]) (a : F) (N : ℕ) (hg : g.Monic) (hdvd : g ∣ X ^ N - C a) :
    ((-1) ^ g.natDegree * g.coeff 0) ^ N = a ^ g.natDegree := by
  set L := g.SplittingField
  set gL := g.map (algebraMap F L) with hgL
  have hs : Splits gL := SplittingField.splits g
  have hm : gL.Monic := hg.map _
  have hc := hs.coeff_zero_eq_prod_roots_of_monic hm
  have hdeg : gL.natDegree = g.natDegree := natDegree_map _
  have hroots : ∀ r ∈ gL.roots, r ^ N = algebraMap F L a := by
    intro r hr
    have h1 : gL.IsRoot r := (mem_roots hm.ne_zero).1 hr
    obtain ⟨q, hq⟩ := hdvd
    have h2 := congrArg (fun p : F[X] => (p.map (algebraMap F L)).eval r) hq
    simp only [Polynomial.map_mul, eval_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub,
      eval_pow, eval_X, eval_C] at h2
    rw [← hgL, h1.eq_zero, zero_mul] at h2
    exact sub_eq_zero.1 h2
  have hprod : gL.roots.prod ^ N = algebraMap F L a ^ g.natDegree := by
    rw [← Multiset.map_id' gL.roots, ← Multiset.prod_map_pow, Multiset.map_congr rfl hroots, Multiset.map_const', Multiset.prod_replicate,
      ← hs.natDegree_eq_card_roots, hdeg]
  apply (algebraMap F L).injective
  rw [map_pow, map_pow, ← hprod, map_mul, map_pow, map_neg, map_one, ← coeff_map, ← hgL, hc, hdeg, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end AbsoluteGrothendieck.WildCyclicCovers.Cy
