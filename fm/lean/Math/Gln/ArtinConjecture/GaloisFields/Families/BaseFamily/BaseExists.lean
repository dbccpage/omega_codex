import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Cardinal
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EulerPolynomialBaseChange
open DworkFamily.St (Fld Ql)

theorem mk_padic_le (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ continuum := by
  refine le_trans Cardinal.mk_quotient_le (le_trans (Cardinal.mk_subtype_le _) ?_)
  rw [← Cardinal.power_def, Cardinal.mk_eq_aleph0 ℕ, Cardinal.mk_eq_aleph0 ℚ, Cardinal.aleph0_power_aleph0]

theorem nonempty_padicClosure_ringEquiv_complex (p : ℕ) [Fact p.Prime] : Nonempty (Ql p ≃+* ℂ) := by
  have lo : continuum ≤ #(Ql p) := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
    (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (Ql p)).injective)
  have hi : #(Ql p) ≤ continuum := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (Ql p)).trans
    (max_le (mk_padic_le p) Cardinal.aleph0_le_continuum)
  refine IsAlgClosed.ringEquiv_of_equiv_of_char_eq 0 (Cardinal.aleph0_lt_continuum.trans_le lo) (Cardinal.eq.1 ?_)
  rw [le_antisymm hi lo, Cardinal.mk_complex]

theorem nonempty_algebraicNumbers_ringHom_padicClosure (p : ℕ) [Fact p.Prime] : Nonempty (ArtinSoluble.Qb →+* Ql p) :=
  ⟨(IsAlgClosed.lift : ArtinSoluble.Qb →ₐ[ℚ] Ql p).toRingHom⟩

theorem isTotallyComplex_of_mul_self_eq_neg_three {E : Fld} (s : E) (h : s * s = -3) : IsTotallyComplex E := by
  constructor
  intro w
  by_contra hw
  rw [← InfinitePlace.not_isReal_iff_isComplex, not_not] at hw
  have e := congrArg (InfinitePlace.embedding_of_isReal hw) h
  simp only [map_mul, map_neg, map_ofNat] at e
  nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hw s)]

theorem not_int {x : ArtinSoluble.Qb} (h : ArtinSoluble.Qb.conj x + x = 4 / 7) : ¬ IsIntegral ℤ x := fun hx => by
  have hy : IsIntegral ℤ (ArtinSoluble.Qb.conj x) := hx.map (ArtinSoluble.Qb.conj.toAlgHom.restrictScalars ℤ)
  have h1 := hy.add hx
  rw [h, show (4 / 7 : ArtinSoluble.Qb) = algebraMap ℚ ArtinSoluble.Qb (4 / 7) by simp,
    CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ ArtinSoluble.Qb).injective] at h1
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  rw [algebraMap_int_eq, eq_intCast] at hm
  have h2 : (7 * m : ℤ) = 4 := by
    have : ((7 * m : ℤ) : ℚ) = ((4 : ℤ) : ℚ) := by push_cast; rw [hm]; norm_num
    exact_mod_cast this
  omega

theorem base_ex : Nonempty ArtinGalois.Fam.Base := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨iC⟩ := nonempty_padicClosure_ringEquiv_complex 7
  obtain ⟨jp⟩ := nonempty_algebraicNumbers_ringHom_padicClosure 7
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 : ArtinSoluble.Qb)
  have hconj : ArtinSoluble.Qb.conj s = -s := by
    apply ArtinSoluble.Qb.toC.injective
    rw [ArtinSoluble.Qb.toComplex_conj, map_neg]
    have e : ArtinSoluble.Qb.toC s * ArtinSoluble.Qb.toC s = -3 := by rw [← map_mul, ← hs, map_neg, map_ofNat]
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [Complex.mul_re, Complex.mul_im] at e1 e2
    apply Complex.ext
    · rw [Complex.conj_re, Complex.neg_re]
      rcases mul_eq_zero.1 (show (ArtinSoluble.Qb.toC s).re * (ArtinSoluble.Qb.toC s).im = 0 by linarith) with h | h
      · rw [h, neg_zero]
      · rw [h] at e1; nlinarith [mul_self_nonneg (ArtinSoluble.Qb.toC s).re]
    · simp
  have hint : IsIntegral ℚ s := Algebra.IsIntegral.isIntegral s
  let E : Fld := IntermediateField.adjoin ℚ {s}
  haveI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hint
  haveI : NumberField E := {}
  let t : E := ⟨s, IntermediateField.mem_adjoin_simple_self ℚ s⟩
  have ht : t * t = -3 := Subtype.ext (by simp [t, ← hs]; norm_cast)
  haveI : IsTotallyComplex E := isTotallyComplex_of_mul_self_eq_neg_three t ht
  have htI : IsIntegral ℤ t := ⟨Polynomial.X ^ 2 + Polynomial.C 3, Polynomial.monic_X_pow_add_C 3 (by norm_num), by
    simp [pow_two, ht]⟩
  let T : 𝓞 E := ⟨t, htI⟩
  have hT : T * T = -3 := RingOfIntegers.ext (by
    exact ht)
  have key : ∀ u : E, u = t ∨ u = -t → ∀ U : 𝓞 E, (U : E) = u → ∃ v : RamanujanSelberg.Pl E, (2 + U) ∈ v.asIdeal := by
    intro u hu U hU
    have nu : ¬ IsUnit (2 + U) := by
      rintro ⟨z, hz⟩
      have hz' : ((2 + U : 𝓞 E) : E) * ((z⁻¹ : (𝓞 E)ˣ) : 𝓞 E) = 1 := by
        rw [← hz, ← map_mul]; simp
      have hzE : (2 + (u : ArtinSoluble.Qb)) * (((z⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E).1 = 1 := by
        have := congrArg Subtype.val hz'
        have h2 : ((2 : E) : ArtinSoluble.Qb) = 2 := map_ofNat E.val 2
        simpa [hU, map_add, map_ofNat, h2] using this
      have hu2 : (u : ArtinSoluble.Qb) * u = -3 := by
        rcases hu with rfl | rfl <;> simp [t, ← hs]
      have hcu : ArtinSoluble.Qb.conj (u : ArtinSoluble.Qb) = -(u : ArtinSoluble.Qb) := by
        rcases hu with rfl | rfl <;> simp [t, hconj]
      set y := (((z⁻¹ : (𝓞 E)ˣ) : 𝓞 E) : E).1 with hy
      have ey : y = (2 - (u : ArtinSoluble.Qb)) / 7 := by
        field_simp
        linear_combination (2 - (u : ArtinSoluble.Qb)) * hzE + y * hu2
      refine not_int (x := y) ?_ ((RingOfIntegers.isIntegral_coe _).map (E.val.restrictScalars ℤ))
      rw [ey, map_div₀, map_sub, map_ofNat, map_ofNat, hcu]; ring
    obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits nu
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩, hm⟩
  obtain ⟨v, hv⟩ := key t (Or.inl rfl) T rfl
  obtain ⟨v', hv'⟩ := key (-t) (Or.inr rfl) (-T) rfl
  have h7 : (7 : 𝓞 E) = (2 + T) * (2 + -T) := by linear_combination (1 : 𝓞 E) * hT
  refine ⟨{ b := 3, p := 7, hp := rfl, h7 := le_rfl, κ := 2, hκ := le_rfl, iC := iC, jp := jp, E := E, dE := ?_,
            spl := ⟨v, v', ?_, ?_, ?_⟩ }⟩
  · rw [IntermediateField.adjoin.finrank hint]
    refine le_antisymm ?_ ((minpoly.two_le_natDegree_iff hint).2 fun hr => ?_)
    · have hm : (Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)).Monic := Polynomial.monic_X_pow_add_C 3 (by norm_num)
      refine (Polynomial.natDegree_le_natDegree (minpoly.min ℚ s hm (by simp [pow_two, ← hs]))).trans ?_
      simp
    · obtain ⟨r, hr⟩ := hr
      have : r * r = (-3 : ℚ) := (algebraMap ℚ ArtinSoluble.Qb).injective (by rw [map_mul, hr, ← hs]; simp)
      nlinarith [mul_self_nonneg r]
  · rintro rfl
    refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have a := Ideal.add_mem _ hv hv'
    have b := v.asIdeal.mul_mem_right (2 + -T) hv
    rw [← h7] at b
    have := Ideal.sub_mem _ (Ideal.mul_mem_left _ 2 a) b
    convert this using 1; ring
  · simpa [← h7] using v.asIdeal.mul_mem_right (2 + -T) hv
  · simpa [← h7] using v'.asIdeal.mul_mem_left (2 + T) hv'

end ArtinGaloisProofs.EulerPolynomialBaseChange
