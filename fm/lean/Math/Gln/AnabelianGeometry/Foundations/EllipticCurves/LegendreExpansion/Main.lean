import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.IntegralModel
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section G0Wg
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

theorem legendrePolarBasis_one (c : R) : LegendrePolarBasis c 1 =
    LegendreXSeries c - algebraMap R (LaurentSeries R) ((LegendreXSeries c).coeff 0) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_polarPart_eq_zero_of_mem_coordinateRing c (sub_mem (legendrePolarBasis_mem c 1) (sub_mem (legendreX_mem_coordinateRing c) (Subalgebra.algebraMap_mem _ _)))
    (fun i hi => ?_) ?_
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, coeff_legendrePolarBasis_polar c 1 i hi, laurent_coeff_algebraMap,
      if_neg (show ¬ (i = 0) by omega)]
    rcases lt_or_eq_of_le hi with h | h
    · rw [if_neg (show ¬ (1 = (-i - 1).toNat) by omega), coeff_legendreX_of_lt_neg_two c (by omega)]; ring
    · subst h; rw [if_pos (show 1 = (-(-2 : ℤ) - 1).toNat by decide), coeff_legendreX_neg_two]; ring
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, coeff_zero_legendrePolarBasis, laurent_coeff_algebraMap, if_pos rfl]; ring

theorem legendrePolarBasis_two (c : R) : LegendrePolarBasis c 2 = -LegendreYSeries c := by
  rw [← sub_eq_zero]
  refine eq_zero_of_polarPart_eq_zero_of_mem_coordinateRing c (sub_mem (legendrePolarBasis_mem c 2) (neg_mem (legendreY_mem_coordinateRing c))) (fun i hi => ?_) ?_
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_neg, coeff_legendrePolarBasis_polar c 2 i hi, coeff_legendreY]
    rcases lt_or_eq_of_le hi with h | h
    · rcases lt_or_eq_of_le (show i ≤ -3 by omega) with h' | h'
      · rw [if_neg (show ¬ (2 = (-i - 1).toNat) by omega), coeff_legendreX_of_lt_neg_two c (by omega)]; ring
      · subst h'
        rw [if_pos (show 2 = (-(-3 : ℤ) - 1).toNat by decide), show (-3 : ℤ) + 1 = -2 by norm_num, coeff_legendreX_neg_two]; ring
    · subst h
      rw [if_neg (show ¬ (2 = (-(-2 : ℤ) - 1).toNat) by decide), show (-2 : ℤ) + 1 = -1 by norm_num,
        coeff_legendreX_of_odd c (by decide)]; ring
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_neg, coeff_zero_legendrePolarBasis, coeff_legendreY, zero_add,
      coeff_legendreX_of_odd c (by decide)]; ring

end G0Wg

section G0W
variable {O : Type} [NormedCommRing O] (a : O)
variable {S K : Type} [NormedCommRing S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K)

def HasUniversalExpansion (U : K) (u : LaurentSeries (Polynomial ℤ)) : Prop :=
  ∀ i, C.co U 0 i = C.ι (IntPolynomialEvalHom a (u.coeff i))

theorem hasUniversalExpansion_mul {U V : K} {u v : LaurentSeries (Polynomial ℤ)} (hU : HasUniversalExpansion a C U u)
    (hV : HasUniversalExpansion a C V v) : HasUniversalExpansion a C (U * V) (u * v) := by
  intro n
  have h := C.mu U V 0 n
  have hfin : (Function.support fun i : ℤ => u.coeff i * v.coeff (n - i)).Finite := by
    simpa using finite_support_weighted_convolution u v n (fun _ => 1)
  have hfin' : (Function.support fun i : ℤ => C.co U 0 i * C.co V 0 (n - i)).Finite := by
    refine hfin.subset fun i hi => ?_
    simp only [Function.mem_support] at hi ⊢
    intro h0; apply hi; rw [hU, hV, ← map_mul, ← map_mul, h0, map_zero, map_zero]
  have h2 : HasSum (fun i : ℤ => C.co U 0 i * C.co V 0 (n - i)) (∑ i ∈ hfin'.toFinset, C.co U 0 i * C.co V 0 (n - i)) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by simpa using hi
  have hm := map_finsum (C.ι.comp (IntPolynomialEvalHom a)) hfin
  simp only [RingHom.coe_comp, Function.comp_apply] at hm
  rw [h.unique h2, ← finsum_eq_sum _ hfin', laurent_coeff_mul_eq_finsum, hm]
  refine finsum_congr fun i => ?_
  rw [hU, hV, map_mul, map_mul]

theorem hasUniversalExpansion_sub {U V : K} {u v : LaurentSeries (Polynomial ℤ)} (hU : HasUniversalExpansion a C U u)
    (hV : HasUniversalExpansion a C V v) : HasUniversalExpansion a C (U - V) (u - v) := fun i => by
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, hU, hV, HahnSeries.coeff_sub, map_sub, map_sub]

theorem hasUniversalExpansion_const (r : Polynomial ℤ) : HasUniversalExpansion a C (C.c (C.ι (IntPolynomialEvalHom a r))) (HahnSeries.C r) := fun i => by
  rw [C.cs, laurent_C_eq_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem eq_of_coeff_eq_one_disc {U V : K} (h : ∀ i, C.co U 0 i = C.co V 0 i) : U = V := by
  have h0 : ‖U - V‖ ≤ 0 := (C.nr (U - V) 0 le_rfl).2 fun j i => by
    rw [fin_zero_add_one_eq_zero j, map_sub, Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end G0W

theorem G0_holds : G0 := by
  intro O _ a hu h1 ha
  refine ⟨LegendrePolarGapData a hu h1 ha, rfl, fun p i => intPolynomialEvalHom_mem_closure a _,
    fun i => IntPolynomialEvalHom a ((LegendreXSeries (Polynomial.X : Polynomial ℤ)).coeff i),
    fun i => norm_le_one_of_mem_closure_singleton a hu h1 ha (intPolynomialEvalHom_mem_closure a _),
    by show IntPolynomialEvalHom a ((LegendreXSeries (Polynomial.X : Polynomial ℤ)).coeff (-2)) = 1; rw [coeff_legendreX_neg_two, map_one],
    fun i hi => by
      show IntPolynomialEvalHom a ((LegendreXSeries (Polynomial.X : Polynomial ℤ)).coeff i) = 0
      rw [coeff_legendreX_of_lt_neg_two _ hi, map_zero], ?_⟩
  intro S K _ _ C X Y hco
  have hX : HasUniversalExpansion a C X (LegendreXSeries Polynomial.X) := fun i => (hco i).1
  have hY : HasUniversalExpansion a C Y (LegendreYSeries Polynomial.X) := fun i => by
    rw [(hco i).2, coeff_legendreY, map_neg, map_neg]
  have hpoX : ∀ m : ℕ, po (C.co X) ((0 : Fin (0 + 1)), m) =
      C.ι (IntPolynomialEvalHom a ((LegendreXSeries (Polynomial.X : Polynomial ℤ)).coeff (-((m : ℤ) + 1)))) := fun m => hX _
  have hpoY : ∀ m : ℕ, po (C.co Y) ((0 : Fin (0 + 1)), m) =
      C.ι (IntPolynomialEvalHom a ((LegendreYSeries (Polynomial.X : Polynomial ℤ)).coeff (-((m : ℤ) + 1)))) := fun m => hY _
  refine ⟨?_, ?_, ?_⟩
  · rw [(C.ft X).1]
    intro j n
    have e : (fun p : PolarIndex 0 => po (C.co X) p * C.ι ((LegendrePolarGapData a hu h1 ha).a p j n)) =
        fun p => if p = ((0 : Fin (0 + 1)), 1) then
          C.ι (IntPolynomialEvalHom a ((LegendrePolarBasis (Polynomial.X : Polynomial ℤ) 1).coeff n)) else 0 := by
      funext p
      obtain ⟨j0, m⟩ := p
      rw [fin_zero_add_one_eq_zero j0]
      change po (C.co X) (0, m) * C.ι (IntPolynomialEvalHom a ((LegendrePolarBasis (Polynomial.X : Polynomial ℤ) m).coeff n)) = _
      rw [hpoX]
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · simp [legendrePolarBasis_zero]
        · rw [if_pos rfl]; norm_num [coeff_legendreX_neg_two]
      · rw [if_neg (fun h => by simp at h; omega), coeff_legendreX_of_lt_neg_two _ (by push_cast; omega)]; simp
    rw [e]
    convert hasSum_ite_eq ((0 : Fin (0 + 1)), 1)
      (C.ι (IntPolynomialEvalHom a ((LegendrePolarBasis (Polynomial.X : Polynomial ℤ) 1).coeff n))) using 1
    rw [legendrePolarBasis_one, HahnSeries.coeff_sub, laurent_coeff_algebraMap, fin_zero_add_one_eq_zero j, hX n, hX 0]
    split_ifs with hn
    · subst hn; simp
    · simp
  · rw [(C.ft Y).1]
    intro j n
    have e : (fun p : PolarIndex 0 => po (C.co Y) p * C.ι ((LegendrePolarGapData a hu h1 ha).a p j n)) =
        fun p => if p = ((0 : Fin (0 + 1)), 2) then
          C.ι (IntPolynomialEvalHom a ((LegendreYSeries (Polynomial.X : Polynomial ℤ)).coeff n)) else 0 := by
      funext p
      obtain ⟨j0, m⟩ := p
      rw [fin_zero_add_one_eq_zero j0]
      change po (C.co Y) (0, m) * C.ι (IntPolynomialEvalHom a ((LegendrePolarBasis (Polynomial.X : Polynomial ℤ) m).coeff n)) = _
      rw [hpoY]
      rcases Nat.lt_or_ge m 3 with h2 | h2
      · interval_cases m
        · simp [legendrePolarBasis_zero]
        · rw [if_neg (by decide), coeff_legendreY]
          norm_num [coeff_legendreX_of_odd _ (show Odd (-1 : ℤ) by decide)]
        · rw [if_pos rfl, legendrePolarBasis_two, HahnSeries.coeff_neg, coeff_legendreY]
          norm_num [coeff_legendreX_neg_two]
      · rw [if_neg (fun h => by simp at h; omega), coeff_legendreY, coeff_legendreX_of_lt_neg_two _ (by push_cast; omega)]; simp
    rw [e]
    convert hasSum_ite_eq ((0 : Fin (0 + 1)), 2)
      (C.ι (IntPolynomialEvalHom a ((LegendreYSeries (Polynomial.X : Polynomial ℤ)).coeff n))) using 1
    rw [fin_zero_add_one_eq_zero j, hY n, hY 0, coeff_legendreY _ 0, show (0 : ℤ) + 1 = 1 by norm_num,
      coeff_legendreX_of_odd _ (show Odd (1 : ℤ) by decide)]
    split_ifs <;> simp
  · apply eq_of_coeff_eq_one_disc C
    have hc : C.c (C.ι a) = C.c (C.ι (IntPolynomialEvalHom a Polynomial.X)) := by rw [intPolynomialEvalHom_X]
    have hone : HasUniversalExpansion a C (1 : K) (1 : LaurentSeries (Polynomial ℤ)) := by
      have := hasUniversalExpansion_const a C 1
      rwa [map_one, map_one, map_one, HahnSeries.C_one] at this
    have hL := hasUniversalExpansion_mul a C hY hY
    have hR := hasUniversalExpansion_mul a C (hasUniversalExpansion_mul a C hX (hasUniversalExpansion_sub a C hX hone))
      (hasUniversalExpansion_sub a C hX (hasUniversalExpansion_const a C Polynomial.X))
    intro i
    rw [pow_two, hL i, hc, hR i, ← pow_two, legendreSeries_equation]

end PadicSections.G.LocalCurveModels
