import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CountingPlaces.Unramified
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CountingPlaces.PlacesAboveP
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicLocalResidues
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount.Count

set_option maxHeartbeats 2000000 in
theorem placesY : PlacesY := by
  classical
  intro p _ C k _ _ hk _ _
  obtain ⟨s, hs⟩ := exists_moves C.B
  set g₁ : ArtinSoluble.𝔾 p := C.B.dec 1 s with hg₁
  have ne : g₁ ∉ C.B.E₀ := fun h => by
    rw [C.B.mem_E₀] at h
    have e := congrArg C.B.j h
    rw [hg₁, toAbsoluteGalois_decomposition, map_one] at e
    have e' := C.B.toZ.emb_loc 1 s C.B.root
    rw [show (1 : ArtinSoluble.GQ) = ArtinSoluble.toAbsoluteGalois p 1 from (map_one _).symm, ← j_eq, ← j_eq, map_one] at e'
    have h2 : rt C.B = -rt C.B := (e.symm.trans e').trans hs
    have h3 : (2 : PadicAlgCl p) * rt C.B = 0 := by linear_combination h2
    have := congrArg norm h3
    rw [norm_mul, norm_two C.B, norm_sqrtNeg_eq_one, norm_zero] at this
    norm_num at this
  have hEL : g₁ ∈ C.B.LimitFieldOfE := C.B.auxElement_mem_limitFieldOfE
  have hsgn : C.sgn g₁ = 1 := C.sgn_dec 1 s
  obtain ⟨Q⟩ := nonempty_completionAtGaloisElement hk g₁
  let W : Set (AdelicSymplecticBasics.Pl k) := {v | ∃ g ∈ C.B.LimitFieldOfE, C.sgn g ≠ 1 ∧ IsPlaceInducedBy C k g v}
  have pne : ((p : ℕ) : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have Wp : ∀ v ∈ W, ((p : ℕ) : 𝓞 k) ∈ v.asIdeal := by
    rintro v ⟨g, -, -, h⟩
    rw [isPlaceOf_iff_eq_place.1 h]
    exact prime_mem_place_asIdeal g
  have Wfin : W.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {((p : ℕ) : 𝓞 k)}) (by simpa using pne)).subset fun v hv => ?_
    show v.asIdeal ∣ _
    rw [Ideal.dvd_span_singleton]
    exact Wp v hv
  obtain ⟨x, hx⟩ := (placeUnder₉ C k g₁).valuation_exists_uniformizer k
  refine ⟨⟨unr hk.base.1, SimpleTraceFormula.soft k (2 * C.b + 1), g₁, placeUnder₉ C k g₁, Wfin.toFinset⟩,
    { g₁ := ⟨hEL, hsgn, iff_of_true hEL ne⟩
      w₁ := isPlaceOf_iff_eq_place.2 rfl
      W₀ := fun v => Wfin.mem_toFinset
      pw := fun v hv => ?_
      unit := ?_
      pw₁ := prime_mem_place_asIdeal g₁
      w₁W := ⟨fun h => ?_, fun h => ?_⟩
      W₀p := fun v hv => ⟨Wp v (Wfin.mem_toFinset.1 hv), fun h => ?_⟩
      tors := ?_ }⟩
  · obtain ⟨g, rfl⟩ := exists_eq_place_of_prime_mem (C := C) hv
    refine ⟨fun e => ?_, residueCard_place_eq_prime_sq hk g, ?_⟩
    · rw [conjugate_place_eq_place_conj_mul] at e
      have h1 := ((same hk e).1.symm.trans (complexConjugation_mul_mem_EL_iff (C := C) g))
      exact iff_not_self h1
    · obtain ⟨R⟩ := nonempty_completionAtGaloisElement hk g
      exact R.exists_zeta
  · obtain ⟨a, j, ha⟩ := hk.unit
    have ha' : (a : k) * IsCMField.complexConj k a = (p : k) ^ (2 * j + 1) := by
      exact_mod_cast ha
    have pk : (p : k) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    refine ⟨(a : k) / (p : k) ^ j, ?_, fun v hv => ?_⟩
    · rw [map_div₀, map_pow, map_natCast, div_mul_div_comm, ha', div_eq_iff (mul_ne_zero (pow_ne_zero _ pk) (pow_ne_zero _ pk))]
      ring
    · rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      have hp1 : v.valuation k (algebraMap (𝓞 k) k ((p : ℕ) : 𝓞 k)) = 1 := (v.valuation_eq_one_iff_notMem (K := k)).2 hv
      have ha1 : v.valuation k (algebraMap (𝓞 k) k a) = 1 := (v.valuation_eq_one_iff_notMem (K := k)).2 fun hm => by
        have := v.asIdeal.mul_mem_right (IsCMField.ringOfIntegersComplexConj k a) hm
        have e : a * IsCMField.ringOfIntegersComplexConj k a = ((p : ℕ) : 𝓞 k) ^ (2 * j + 1) := by
          apply RingOfIntegers.ext; simpa using ha'
        rw [e] at this
        exact hv (v.isPrime.mem_of_pow_mem _ this)
      rw [map_natCast] at hp1
      rw [map_div₀, map_pow, hp1, ha1, one_pow, div_one]
  · obtain ⟨g, -, hg, hP⟩ := Wfin.mem_toFinset.1 h
    exact hg ((same hk (isPlaceOf_iff_eq_place.1 hP)).2.symm.trans hsgn)
  · obtain ⟨g, -, hg, hP⟩ := Wfin.mem_toFinset.1 h
    have e := isPlaceOf_iff_eq_place.1 hP
    rw [conjugate_place_eq_place_conj_mul] at e
    exact hg ((same hk e).2.symm.trans ((sgn_conj hk g₁).trans hsgn))
  · obtain ⟨g, hgE, -, hP⟩ := Wfin.mem_toFinset.1 hv
    obtain ⟨g', hgE', -, hP'⟩ := Wfin.mem_toFinset.1 h
    have e := isPlaceOf_iff_eq_place.1 hP'
    rw [isPlaceOf_iff_eq_place.1 hP, conjugate_place_eq_place_conj_mul] at e
    exact (complexConjugation_mul_mem_EL_iff (C := C) g).1 ((same hk e).1.2 hgE') hgE
  · intro g hg hfin
    have hxn : ‖(x : AdelicSymplecticBasics.Fv k (placeUnder₉ C k g₁))‖ = (SymplecticTransfer.qv (placeUnder₉ C k g₁))⁻¹ := by
      rw [FinitePlace.norm_def, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hx,
        WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      unfold SymplecticTransfer.qv
      simp [WithZero.exp]
      exact zpow_neg_one _
    refine tors (p := p) (x := (x : AdelicSymplecticBasics.Fv k _)) Q.p_ne Q.p_lt hxn ?_ (fun y => Q.val) g hg hfin
    rw [hxn, residueCard_place_eq_prime_sq hk g₁]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) two_ne_zero)

end ArtinAllFieldsProofs.CyclotomicLocalResidues
