import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.DistinctPlaces
set_option autoImplicit false
open scoped Classical NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.UnitaryDescentSetup

theorem half_int {F : Fld} (q c : ℕ) (hc : q + 1 = 4 * c) (s : F) (hs : (s : Qb) ^ 2 = -(q : Qb)) :
    IsIntegral ℤ ((1 + s) / 2 : F) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c : ℤ), by monicity!, ?_⟩
  apply Subtype.ext
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C]
  have hc' : (q : Qb) + 1 = 4 * c := by exact_mod_cast hc
  push_cast
  have h2 : ((2 : F) : Qb) = 2 := by
    first | rfl | exact map_ofNat (IntermediateField.val F) 2 | simp | exact_mod_cast rfl
  rw [h2]
  linear_combination (1 / 4 : Qb) * hs - (1 / 4 : Qb) * hc'

theorem sq_int {F : Fld} (q : ℕ) (s : F) (hs : (s : Qb) ^ 2 = -(q : Qb)) : IsIntegral ℤ s := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (q : ℤ), Polynomial.monic_X_pow_add_C _ two_ne_zero, ?_⟩
  apply Subtype.ext
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  push_cast
  rw [hs]; simp

theorem sq_sq' (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = (a : Qb) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem unr_at {k : Fld} [NumberField k] [IsCMField k] (u : RamanujanSelberg.Pl k) (q c4 : ℕ) (hq : 0 < q) (hc : q + 1 = 4 * c4)
    (s : k) (hs : (s : Qb) = ArtinGalois.Data.sq (-(q : ℚ))) (hs2 : (s : Qb) ^ 2 = -(q : Qb))
    (hnot : (⟨s, sq_int q s hs2⟩ : 𝓞 k) ∉ u.asIdeal) :
    ∃ b : 𝓞 k, u.valuation k (star (b : k) - b) = 1 := by
  refine ⟨⟨(1 + s) / 2, half_int q c4 hc s hs2⟩, ?_⟩
  obtain ⟨c, hc'⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
  have hneg : -(q : ℚ) < 0 := by have : (0 : ℚ) < q := by exact_mod_cast hq
                                 linarith
  have hconj : IsCMField.complexConj k s = -s := by
    apply Subtype.ext
    rw [ArtinGaloisProofs.B3low.cc_coe hc' s, hs, ArtinGaloisProofs.InducedHodgeTateWeightStep.cc_neg hc' hneg]
    push_cast; rw [hs]
  have e : star (((⟨(1 + s) / 2, half_int q c4 hc s hs2⟩ : 𝓞 k)) : k) - ((⟨(1 + s) / 2, half_int q c4 hc s hs2⟩ : 𝓞 k) : k) =
      -algebraMap (𝓞 k) k ⟨s, sq_int q s hs2⟩ := by
    show IsCMField.complexConj k ((1 + s) / 2) - (1 + s) / 2 = -s
    rw [map_div₀, map_add, map_one, hconj, map_ofNat]; ring
  refine (congrArg (u.valuation k) e).trans ?_
  rw [Valuation.map_neg]
  exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := k) (v := u)).2 hnot

theorem eight_dvd {q : ℕ} {S : Finset ℕ} (h : ((q : ZMod (8 * S.prod id))) = -1) : 8 ∣ q + 1 := by
  have h0 : (((q + 1 : ℕ)) : ZMod (8 * S.prod id)) = 0 := by push_cast; rw [h]; ring
  have := (CharP.cast_eq_zero_iff (ZMod (8 * S.prod id)) (8 * S.prod id) (q + 1)).1 h0
  exact dvd_trans (dvd_mul_right 8 _) this

theorem unr_k {d1 : I1} (d2 : I2 d1) [IsCMField d2.k] : UnitaryLift.Unr d2.k := by
  intro u _
  have hq1 : 0 < d2.q1 := d2.prime.1.pos
  have hq2 : 0 < d2.q2 := d2.prime.2.1.pos
  obtain ⟨t1, ht1⟩ := eight_dvd d2.cong.1
  obtain ⟨t2, ht2⟩ := eight_dvd d2.cong.2.1
  let s1 : d2.k := ⟨ArtinGalois.Data.sq (-(d2.q1 : ℚ)), ArtinGaloisProofs.B3low.mem_k_q1 d2⟩
  let s2 : d2.k := ⟨ArtinGalois.Data.sq (-(d2.q2 : ℚ)), ArtinGaloisProofs.B3low.mem_k_q2 d2⟩
  have e1 : (s1 : Qb) ^ 2 = -(d2.q1 : Qb) := by
    show ArtinGalois.Data.sq _ ^ 2 = _; rw [sq_sq']; push_cast; ring
  have e2 : (s2 : Qb) ^ 2 = -(d2.q2 : Qb) := by
    show ArtinGalois.Data.sq _ ^ 2 = _; rw [sq_sq']; push_cast; ring
  by_cases h1 : (⟨s1, sq_int d2.q1 s1 e1⟩ : 𝓞 d2.k) ∈ u.asIdeal
  · refine unr_at u d2.q2 (2 * t2) hq2 (by omega) s2 rfl e2 fun h2 => ?_
    have hsq : ∀ (q : ℕ) (s : d2.k) (hs : (s : Qb) ^ 2 = -(q : Qb)), (⟨s, sq_int q s hs⟩ : 𝓞 d2.k) ∈ u.asIdeal →
        (q : 𝓞 d2.k) ∈ u.asIdeal := by
      intro q s hs hm
      have e : (q : 𝓞 d2.k) = -((⟨s, sq_int q s hs⟩ : 𝓞 d2.k) * (⟨s, sq_int q s hs⟩ : 𝓞 d2.k)) := by
        apply RingOfIntegers.ext
        simp only [map_natCast]
        show (q : d2.k) = -(s * s)
        apply Subtype.ext
        have : ((s : Qb)) * s = -(q : Qb) := by rw [← hs]; ring
        push_cast
        rw [this]; ring
      rw [e]; exact u.asIdeal.neg_mem (u.asIdeal.mul_mem_left _ hm)
    have m1 := hsq _ _ e1 h1
    have m2 := hsq _ _ e2 h2
    have hne : d2.q1 ≠ d2.q2 := by
      have := d2.distinct
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at this
      exact fun h => this.1 (Or.inl h)
    have hcop : Nat.Coprime d2.q1 d2.q2 := (Nat.coprime_primes d2.prime.1 d2.prime.2.1).2 hne
    have hg := Nat.gcd_eq_gcd_ab d2.q1 d2.q2
    rw [hcop.gcd_eq_one] at hg
    have h1' : (1 : 𝓞 d2.k) = (d2.q1 : 𝓞 d2.k) * (Nat.gcdA d2.q1 d2.q2 : 𝓞 d2.k) +
        (d2.q2 : 𝓞 d2.k) * (Nat.gcdB d2.q1 d2.q2 : 𝓞 d2.k) := by
      have := congrArg (Int.cast : ℤ → 𝓞 d2.k) hg
      push_cast at this
      exact this
    apply u.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, h1']
    exact u.asIdeal.add_mem (u.asIdeal.mul_mem_right _ m1) (u.asIdeal.mul_mem_right _ m2)
  · exact unr_at u d2.q1 (2 * t1) hq1 (by omega) s1 rfl e1 h1

end ArtinGaloisProofs.UnitaryDescentSetup
