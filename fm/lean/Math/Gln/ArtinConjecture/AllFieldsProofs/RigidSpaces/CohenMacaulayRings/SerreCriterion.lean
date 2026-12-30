import Mathlib
import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CohenMacaulayRings.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RCm2
open IsLocalRing RingTheory.Sequence

theorem regular_dim_le_one (R : Type) [CommRing R] [IsRegularLocalRing R]
    (h : ringKrullDim R ≤ 1) : IsDomain R ∧ IsIntegrallyClosed R := by
  have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
  have hs : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  obtain ⟨d, hd⟩ := exists_dim R
  rw [hd] at hs h
  have hsd : (maximalIdeal R).spanFinrank = d := by exact_mod_cast hs
  have hd1 : d ≤ 1 := by exact_mod_cast h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd1 with rfl | rfl
  · have hbot : maximalIdeal R = ⊥ := (Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).1 hsd
    have hF : IsField R := IsLocalRing.isField_iff_maximalIdeal_eq.2 hbot
    let := hF.toField
    exact ⟨inferInstance, inferInstance⟩
  · obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hfg
    rw [hsd, Nat.cast_one, Set.encard_eq_one] at hcard
    obtain ⟨t, rfl⟩ := hcard
    have hmax : maximalIdeal R = Ideal.span {t} := hspan.symm
    have ht : ∀ n : ℕ, t ^ n ≠ 0 := fun n hn => by
      have hall : ∀ P : Ideal R, P.IsPrime → P.IsMaximal := fun P hP => by
        have : maximalIdeal R ≤ P := by
          rw [hmax, Ideal.span_singleton_le_iff_mem]
          exact hP.mem_of_pow_mem n (hn ▸ P.zero_mem)
        rw [← le_antisymm this (IsLocalRing.le_maximalIdeal hP.ne_top)]
        exact maximalIdeal.isMaximal R
      have := Ring.KrullDimLE.mk₀ hall
      have h0 : ringKrullDim R ≤ (0 : ℕ) := Ring.krullDimLE_iff.1 this
      rw [hd] at h0
      norm_cast at h0
    have hfac : ∀ x : R, x ≠ 0 → ∃ (n : ℕ) (u : R), IsUnit u ∧ x = t ^ n * u := by
      classical
      intro x hx
      have hex : ∃ n, x ∉ maximalIdeal R ^ n := by
        by_contra hne
        push Not at hne
        exact hx (by
          simpa [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top']
            using (Submodule.mem_iInf _).2 hne)
      obtain ⟨n, hn, hmin⟩ : ∃ n, x ∉ maximalIdeal R ^ n ∧ ∀ k < n, x ∈ maximalIdeal R ^ k :=
        ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
      cases n with
      | zero => simp at hn
      | succ n =>
        have hxn := hmin n n.lt_succ_self
        rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxn hn
        obtain ⟨u, rfl⟩ := hxn
        refine ⟨n, u, ?_, rfl⟩
        by_contra hu
        obtain ⟨v, rfl⟩ : t ∣ u := by
          rw [← Ideal.mem_span_singleton, ← hmax]
          exact hu
        exact hn ⟨v, by rw [pow_succ, mul_assoc]⟩
    have : NoZeroDivisors R := ⟨fun {a b} hab => by
      by_contra hne
      rw [not_or] at hne
      obtain ⟨n, u, hu, rfl⟩ := hfac a hne.1
      obtain ⟨k, v, hv, rfl⟩ := hfac b hne.2
      apply ht (n + k)
      rw [← (hu.mul hv).mul_left_eq_zero, pow_add, ← hab]
      ring⟩
    have hD : IsDomain R := NoZeroDivisors.to_isDomain R
    have hP : Submodule.IsPrincipal (maximalIdeal R) := ⟨⟨t, hmax⟩⟩
    have hiff : (IsIntegrallyClosed R ∧
        ∀ (P : Ideal R), P ≠ ⊥ → P.IsPrime → P = maximalIdeal R) ↔
        Submodule.IsPrincipal (maximalIdeal R) :=
      (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 4 5
    exact ⟨hD, (hiff.2 hP).1⟩

theorem normal {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [ArtinAllFields.IsCM R]
    (hq : ∀ l : List R, IsWeaklyRegular R l → ArtinAllFields.IsCM (R ⧸ Ideal.ofList l))
    (h : ∀ (P : Ideal R) [P.IsPrime], P.height ≤ 1 → IsRegularLocalRing (Localization.AtPrime P)) :
    IsDomain R ∧ IsIntegrallyClosed R := by
  classical
  have hloc : ∀ (P : Ideal R) [P.IsPrime], P.height ≤ 1 →
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) := by
    intro P _ hP
    have := h P hP
    refine regular_dim_le_one _ ?_
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
    exact WithBot.coe_le_coe.2 hP
  have key : ∀ a b : R, b ∈ nonZeroDivisors R →
      (∀ (Q : Ideal R) [Q.IsPrime], Q.height ≤ 1 → ∃ s ∉ Q, b ∣ s * a) → b ∣ a := by
    intro a b hb hab
    have hreg : IsWeaklyRegular R [b] := by
      refine (isWeaklyRegular_cons_iff R b []).2 ⟨fun x y hxy => ?_, IsWeaklyRegular.nil _ _⟩
      exact (mul_cancel_left_mem_nonZeroDivisors hb).1 hxy
    have := hq [b] hreg
    rw [← Ideal.mem_span_singleton, ← Ideal.ofList_singleton]
    refine mem_of_minimalPrimes _ fun P hP => ?_
    have : P.IsPrime := hP.1.1
    obtain ⟨s, hs, hd⟩ := hab P ((height_le_length hP).trans (by simp))
    exact ⟨s, hs, by rwa [Ideal.ofList_singleton, Ideal.mem_span_singleton]⟩
  have hred : ∀ a : R, IsNilpotent a → a = 0 := by
    rintro a ⟨n, hn⟩
    by_contra ha
    obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R a ha
    have hP' : P ∈ minimalPrimes R := associatedPrimes_eq_minimalPrimes R ▸ hP
    have : P.IsPrime := hP'.1.1
    have h0 : P.height = 0 := Ideal.height_eq_zero_iff.2 hP'
    have := (hloc P (by rw [h0]; exact zero_le_one)).1
    have h1 : algebraMap R (Localization.AtPrime P) a = 0 :=
      (IsNilpotent.map ⟨n, hn⟩ (algebraMap R (Localization.AtPrime P))).eq_zero
    obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ a).1 h1
    refine hs (hle ?_)
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
    exact hsa
  have hsplit : ∀ j p : R, j * p = 0 → j + p ∈ nonZeroDivisors R → j = 0 ∨ p = 0 := by
    intro j p hjp hb
    obtain ⟨e, he⟩ : j + p ∣ j := by
      refine key j (j + p) hb fun Q _ hQ => ?_
      have := (hloc Q hQ).1
      have h0 : algebraMap R (Localization.AtPrime Q) j * algebraMap R (Localization.AtPrime Q) p
          = 0 := by rw [← map_mul, hjp, map_zero]
      rcases mul_eq_zero.1 h0 with h1 | h1 <;>
        obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).1 h1 <;>
        refine ⟨s, hs, ?_⟩ <;> change s * _ = 0 at hsa
      · rw [hsa]; exact dvd_zero _
      · exact ⟨s, by rw [add_mul, mul_comm p s, hsa, add_zero, mul_comm]⟩
    have hee : e * e = e := by
      have h1 : (j + p) * j = j * j := by rw [add_mul, mul_comm p j, hjp, add_zero]
      have h2 : ((j + p) * (j + p)) * (e * e - e) = 0 := by
        linear_combination (-1 : R) * h1 + (-(j + p) * e - j + (j + p)) * he
      have hbb : (j + p) * (j + p) ∈ nonZeroDivisors R := mul_mem hb hb
      exact sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff hbb).1
        (by rw [mul_comm]; exact h2))
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
    · have : e = 1 := by
        rw [← hu.mul_left_inj, hee, one_mul]
      exact Or.inr (by rw [this, mul_one] at he; exact left_eq_add.1 he)
    · have : e = 0 := by
        rw [← hu.mul_left_eq_zero, mul_sub, mul_one, hee, sub_self]
      exact Or.inl (by rw [he, this, mul_zero])
  have hfin := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := maximalIdeal R))
  have : P.IsPrime := hP.1.1
  have hzero : ∀ x : R, (∀ Q ∈ minimalPrimes R, x ∈ Q) → x = 0 := by
    intro x hx
    refine hred x ?_
    have : x ∈ sInf (⊥ : Ideal R).minimalPrimes := Submodule.mem_sInf.2 hx
    rw [Ideal.sInf_minimalPrimes] at this
    exact this
  have hdom : IsDomain R := by
    let t : Finset (Ideal R) := hfin.toFinset.erase P
    have ht : ∀ Q ∈ t, Q ∈ minimalPrimes R ∧ Q ≠ P := fun Q hQ =>
      ⟨hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hQ), Finset.ne_of_mem_erase hQ⟩
    obtain ⟨p, hpP, hp⟩ : ∃ p ∈ P, ∀ Q ∈ t, p ∉ Q := by
      by_contra hne
      push Not at hne
      obtain ⟨Q, hQ, hPQ⟩ := (Ideal.subset_union_prime (⊥ : Ideal R) ⊥ (s := t) (f := id)
        (fun Q hQ _ _ => (ht Q hQ).1.1.1)).1 fun x hx => by
          obtain ⟨Q, hQ, hxQ⟩ := hne x hx
          simp only [Set.mem_iUnion]
          exact ⟨Q, hQ, hxQ⟩
      exact (ht Q hQ).2 (le_antisymm ((ht Q hQ).1.2 hP.1 hPQ) hPQ)
    obtain ⟨j, hjt, hjP⟩ : ∃ j ∈ t.inf id, j ∉ P := by
      by_contra hne
      push Not at hne
      obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.inf_le' inferInstance).1 (fun x hx => hne x hx)
      exact (ht Q hQ).2 (le_antisymm hQP (hP.2 (ht Q hQ).1.1 hQP))
    have hjQ : ∀ Q ∈ t, j ∈ Q := fun Q hQ => (Finset.inf_le (f := id) hQ) hjt
    have hcase : ∀ Q ∈ minimalPrimes R, Q = P ∨ Q ∈ t := fun Q hQ =>
      (em (Q = P)).imp id fun hne => Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hQ⟩
    have hjp : j * p = 0 := hzero _ fun Q hQ => by
      rcases hcase Q hQ with rfl | hQt
      · exact Ideal.mul_mem_left _ _ hpP
      · exact Ideal.mul_mem_right _ _ (hjQ Q hQt)
    have hnzd : j + p ∈ nonZeroDivisors R := mem_nonZeroDivisors fun Q hQ hm => by
      rcases hcase Q hQ with rfl | hQt
      · exact hjP ((Ideal.add_mem_iff_left _ hpP).1 hm)
      · exact hp Q hQt ((Ideal.add_mem_iff_right _ (hjQ Q hQt)).1 hm)
    rcases hsplit j p hjp hnzd with h0 | h0
    · exact absurd (h0 ▸ P.zero_mem) hjP
    · have : t = ∅ := Finset.eq_empty_of_forall_notMem fun Q hQ => hp Q hQ (h0 ▸ Q.zero_mem)
      have hbot : P = ⊥ := eq_bot_iff.2 fun x hx => hzero x fun Q hQ => by
        rcases hcase Q hQ with rfl | hQt
        · exact hx
        · simp [this] at hQt
      subst hbot
      exact IsDomain.of_bot_isPrime R
  refine ⟨hdom, (isIntegrallyClosed_iff (FractionRing R)).2 fun {x} hx => ?_⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) x
  obtain ⟨c, hc⟩ : b ∣ a := by
    refine key a b hb fun Q _ hQ => ?_
    have := (hloc Q hQ).1
    have := (hloc Q hQ).2
    let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime Q) (FractionRing R)
      Q.primeCompl (nonZeroDivisors R) Q.primeCompl_le_nonZeroDivisors
    have : IsScalarTower R (Localization.AtPrime Q) (FractionRing R) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le _ _ Q.primeCompl
        (nonZeroDivisors R) Q.primeCompl_le_nonZeroDivisors
    have : IsFractionRing (Localization.AtPrime Q) (FractionRing R) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q.primeCompl _ _
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing R)).1 inferInstance
      (hx.tower_top (A := Localization.AtPrime Q))
    obtain ⟨⟨c, s, hs⟩, hcs⟩ := IsLocalization.surj Q.primeCompl y
    refine ⟨s, hs, c, ?_⟩
    apply IsFractionRing.injective R (FractionRing R)
    have h1 := congrArg (algebraMap (Localization.AtPrime Q) (FractionRing R)) hcs
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← hab] at h1
    have hb0 : algebraMap R (FractionRing R) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [map_mul, map_mul, ← h1]
    field_simp
  refine ⟨c, ?_⟩
  have hb0 : algebraMap R (FractionRing R) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  rw [← hab, hc, map_mul, mul_div_cancel_left₀ _ hb0]

end ArtinAllFieldsProofs.RCm2
