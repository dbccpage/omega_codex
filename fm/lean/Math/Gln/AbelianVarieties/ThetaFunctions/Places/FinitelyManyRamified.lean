import Gln.AbelianVarieties.ThetaFunctions.Places.Basic

namespace ThetaGeometricPoints.FinitelyManyRamified₂

open NumberField Five
variable {K : Fld} [NumberField K]

theorem finite_small {c : Qb} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : FinitePrime₄ K | ∃ E : Emb w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 Qb, (x : Qb) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := exists_over (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.placeDivides_iff_dvd, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff, ← ArithmeticLemmas.norm_int,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 Qb) Qb), ← eq_intCast (algebraMap ℤ (𝓞 Qb)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE (ArithmeticLemmas.int_le E.e d)

theorem finite_moved (z : Qb) : {w : FinitePrime₄ K | ∃ g, Inert w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : Qb | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite Qb).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    finite_small (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : Qb →+* Qb).toIntAlgHom, ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (ArithmeticLemmas.le_one_of_integral (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : Qb →+* Qb).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem finite_ramified {N : Subgroup (Gal K)} (ho : IsOpenIn N) :
    {w : FinitePrime₄ K | ∃ g, Inert w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => finite_moved (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end ThetaGeometricPoints.FinitelyManyRamified₂
