import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes

open IsLocalRing

namespace AssociatedPrimeDVR

section Local

variable {B : Type*} [CommRing B]

theorem exists_maximalIdeal_eq_colon_of_eq_radical_colon [IsNoetherianRing B] [IsLocalRing B]
    {I : Ideal B} {y : B} (h : maximalIdeal B = (I.colon {y}).radical) :
    ∃ y' : B, maximalIdeal B = I.colon {y'} := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, maximalIdeal B ^ n ≤ I.colon {y} :=
    Ideal.exists_pow_le_of_le_radical_of_fg h.le (IsNoetherian.noetherian _)
  have hex : ∃ k : ℕ, maximalIdeal B ^ k ≤ I.colon {y} := ⟨n, hn⟩
  set k := Nat.find hex with hk_def
  have hk : maximalIdeal B ^ k ≤ I.colon {y} := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero, Ideal.one_eq_top, top_le_iff] at hk

    rw [hk, Ideal.radical_top] at h
    exact (maximalIdeal.isMaximal B).ne_top h
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hlt : ¬ maximalIdeal B ^ j ≤ I.colon {y} := Nat.find_min hex (by omega)
  obtain ⟨s, hs, hsy⟩ : ∃ s ∈ maximalIdeal B ^ j, s ∉ I.colon {y} := SetLike.not_le_iff_exists.mp hlt
  refine ⟨s * y, le_antisymm ?_ ?_⟩
  · intro m hm
    rw [Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc]
    have : m * s ∈ maximalIdeal B ^ k := by
      rw [hj, pow_succ']
      exact Ideal.mul_mem_mul hm hs
    simpa [Submodule.mem_colon_singleton] using hk this
  · refine IsLocalRing.le_maximalIdeal fun htop => hsy ?_
    have h1 : (1 : B) ∈ I.colon {s * y} := by rw [htop]; trivial
    simpa [Submodule.mem_colon_singleton] using h1

theorem colon_bot_quotient_mk_eq (I : Ideal B) (y : B) :
    (⊥ : Submodule B (B ⧸ I)).colon {Ideal.Quotient.mk I y} = I.colon {y} := by
  ext r
  have hr : r • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (r * y) := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot, hr,
    Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]

variable [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing B]

theorem isDiscreteValuationRing_of_maximalIdeal_eq_colon
    {x y : B} (hx : x ≠ 0) (h : maximalIdeal B = (Ideal.span {x}).colon {y}) :
    IsDiscreteValuationRing B := by
  classical
  have h' : ∀ b : B, b ∈ maximalIdeal B ↔ b * y ∈ Ideal.span {x} := fun b => by
    rw [h, Submodule.mem_colon_singleton, smul_eq_mul]
  have h1 : (1 : B) ∉ maximalIdeal B := fun h1 =>
    (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hy : y ∉ Ideal.span {x} := fun hy => h1 ((h' 1).mpr (by simpa using hy))
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (Ideal.zero_mem _)

  have key : ∀ m : B, m ∈ maximalIdeal B → ∃ b : B, m * y = x * b := fun m hm => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((h' m).mp hm)
    exact ⟨b, by rw [← hb, mul_comm]⟩
  choose! b hb using key

  have hnf : ¬ IsField B := by
    intro hF
    apply hy
    obtain ⟨xi, hxi⟩ := hF.mul_inv_cancel hx
    exact Ideal.mem_span_singleton'.mpr ⟨y * xi, by rw [mul_assoc, mul_comm xi x, hxi, mul_one]⟩
  by_cases hcase : ∃ m ∈ maximalIdeal B, b m ∉ maximalIdeal B
  ·
    obtain ⟨m, hm, hbm⟩ := hcase
    have hu : IsUnit (b m) := by
      by_contra hu; exact hbm ((IsLocalRing.mem_maximalIdeal _).mpr hu)
    obtain ⟨u, hu'⟩ := hu
    set n : B := m * ↑u⁻¹ with harderNarasimhan_def
    have hxn : x = y * n := by
      have e := hb m hm
      rw [← hu'] at e
      calc x = x * ↑u * ↑u⁻¹ := by simp
        _ = m * y * ↑u⁻¹ := by rw [e]
        _ = y * n := by ring
    have hn : n ∈ maximalIdeal B := Ideal.mul_mem_right _ _ hm
    have hprinc : (maximalIdeal B).IsPrincipal := by
      refine ⟨⟨n, le_antisymm ?_ ?_⟩⟩
      · intro m' hm'
        have e := hb m' hm'
        rw [hxn] at e
        have : m' = n * b m' := by
          have e' : y * m' = y * (n * b m') := by rw [mul_comm y m', e]; ring
          exact mul_left_cancel₀ hy0 e'
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self n)
      · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
        exact hn
    exact ((IsDiscreteValuationRing.TFAE B hnf).out 1 5).mpr hprinc
  ·
    push Not at hcase
    exfalso
    let K := FractionRing B
    have hinj : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
    have hxK : algebraMap B K x ≠ 0 := fun e => hx (hinj (by rw [e, map_zero]))
    let z : K := algebraMap B K y / algebraMap B K x
    let N : Submodule B K := IsLocalization.coeSubmodule K (maximalIdeal B)
    have hNfg : N.FG := Submodule.FG.map _ (IsNoetherian.noetherian _)
    have hNne : N ≠ ⊥ := by
      intro hN
      have : maximalIdeal B = ⊥ := by
        refine (Submodule.eq_bot_iff _).mpr fun m hm => ?_
        have hmN : algebraMap B K m ∈ N := ⟨m, hm, rfl⟩
        rw [hN, Submodule.mem_bot] at hmN
        exact hinj (by rw [hmN, map_zero])
      exact hnf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr this)
    have hz : ∀ v ∈ N, z • v ∈ N := by
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨b m, hcase m hm, ?_⟩
      have e := hb m hm
      change algebraMap B K (b m) = z • algebraMap B K m
      rw [smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hxK, ← map_mul, ← map_mul]
      congr 1
      rw [mul_comm (b m) x, ← e, mul_comm]
    have hzint : IsIntegral B z := isIntegral_of_smul_mem_submodule N hNne hNfg z hz
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzint
    apply hy
    refine Ideal.mem_span_singleton'.mpr ⟨c, hinj ?_⟩
    rw [map_mul, hc, div_mul_cancel₀ _ hxK]

theorem isDiscreteValuationRing_of_maximalIdeal_eq_radical_colon
    {x y : B} (hx : x ≠ 0) (h : maximalIdeal B = ((Ideal.span {x}).colon {y}).radical) :
    IsDiscreteValuationRing B := by
  obtain ⟨y', hy'⟩ := exists_maximalIdeal_eq_colon_of_eq_radical_colon h
  exact isDiscreteValuationRing_of_maximalIdeal_eq_colon hx hy'

theorem isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
    {x : B} (hx : x ≠ 0) (h : maximalIdeal B ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing B := by
  have h' : IsAssociatedPrime (maximalIdeal B) (B ⧸ Ideal.span {x}) := h
  obtain ⟨z, hz⟩ := h'.eq_radical_colon
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine isDiscreteValuationRing_of_maximalIdeal_eq_radical_colon hx (y := y) ?_
  rw [hz, colon_bot_quotient_mk_eq]

end Local

end AssociatedPrimeDVR

theorem solution
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing B]
    {x : B} (hx : x ≠ 0)
    (h : IsLocalRing.maximalIdeal B ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing B :=
  AssociatedPrimeDVR.isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes hx h
end S_IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
end FermatProofs
end
section

theorem IsIntegrallyClosed.isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing B]
    {x : B} (hx : x ≠ 0)
    (h : IsLocalRing.maximalIdeal B ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing B := by p2m_exact_reverting @_root_.FermatProofs.S_IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes.solution
end
section
namespace FermatProofs.S_IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes

open IsLocalRing

namespace AssociatedPrimeDVR

theorem colon_bot_quotient_mk_eq {B : Type*} [CommRing B] (I : Ideal B) (y : B) :
    (⊥ : Submodule B (B ⧸ I)).colon {Ideal.Quotient.mk I y} = I.colon {y} := by
  ext r
  have hr : r • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (r * y) := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot, hr,
    Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]

section Global

variable {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]

theorem isDiscreteValuationRing_localization_of_mem_associatedPrimes
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  classical
  set Bp := Localization.AtPrime P
  have hle := P.primeCompl_le_nonZeroDivisors
  haveI : IsIntegrallyClosed Bp := isIntegrallyClosed_of_isLocalization Bp P.primeCompl hle
  have hinj : Function.Injective (algebraMap B Bp) := IsLocalization.injective Bp hle

  have hP' : IsAssociatedPrime P (B ⧸ Ideal.span {x}) := hP
  obtain ⟨z, hz⟩ := hP'.eq_radical_colon
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hPJ : P = ((Ideal.span {x}).colon {y}).radical := by
    rw [hz, colon_bot_quotient_mk_eq]
  have hmemP : ∀ m : B, m ∈ P ↔ ∃ k : ℕ, m ^ k * y ∈ Ideal.span {x} := fun m => by
    rw [hPJ]
    simp only [Ideal.mem_radical_iff, Submodule.mem_colon_singleton, smul_eq_mul]

  have hx' : algebraMap B Bp x ≠ 0 := fun e => hx (hinj (by rw [e, map_zero]))
  suffices heq : maximalIdeal Bp =
      ((Ideal.span {algebraMap B Bp x}).colon {algebraMap B Bp y}).radical by
    refine IsIntegrallyClosed.isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes hx' ?_
    show (⊥ : Submodule Bp (Bp ⧸ Ideal.span {algebraMap B Bp x})).IsAssociatedPrime (maximalIdeal Bp)
    exact ⟨inferInstance, Ideal.Quotient.mk _ (algebraMap B Bp y),
      by rw [colon_bot_quotient_mk_eq]; exact heq⟩
  apply le_antisymm
  ·
    intro q hq
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl q
    dsimp only at hq ⊢
    have hm : m ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff Bp P m s).mp hq
    obtain ⟨k, hk⟩ := (hmemP m).mp hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
    rw [Ideal.mem_radical_iff]
    refine ⟨k, ?_⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton']
    refine ⟨IsLocalization.mk' Bp c (s ^ k), ?_⟩
    rw [← IsLocalization.mk'_one (M := P.primeCompl) Bp x,
      ← IsLocalization.mk'_one (M := P.primeCompl) Bp y, ← IsLocalization.mk'_pow,
      ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul, hc]
  ·
    refine (Ideal.IsPrime.radical_le_iff inferInstance).mpr (IsLocalRing.le_maximalIdeal ?_)
    intro htop
    have h1 : (1 : Bp) ∈ (Ideal.span {algebraMap B Bp x}).colon {algebraMap B Bp y} := by
      rw [htop]; trivial
    rw [Submodule.mem_colon_singleton, one_smul, Ideal.mem_span_singleton'] at h1
    obtain ⟨q, hq⟩ := h1
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl q
    dsimp only at hq

    have e : algebraMap B Bp (c * x) = algebraMap B Bp (s * y) := by
      rw [map_mul, map_mul, ← hq, ← IsLocalization.mk'_spec Bp c s]
      ring
    have e' : c * x = ↑s * y := hinj e
    have hsP : (s : B) ∈ P := (hmemP s).mpr ⟨1, by rw [pow_one, ← e']; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)⟩
    exact s.2 hsP

end Global

end AssociatedPrimeDVR

theorem solution
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing (Localization.AtPrime P) :=
  AssociatedPrimeDVR.isDiscreteValuationRing_localization_of_mem_associatedPrimes hx P hP
end S_IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes
end FermatProofs
end
section

theorem IsIntegrallyClosed.isDiscreteValuationRing_localization_of_mem_associatedPrimes
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by p2m_exact_reverting @_root_.FermatProofs.S_IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes.solution
end
section
namespace FermatProofs.S_Ideal_height_eq_one_of_isDiscreteValuationRing_localization_atPrime

set_option autoImplicit false

theorem solution {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime]
    (h : IsDiscreteValuationRing (Localization.AtPrime p)) : p.height = 1 := by
  haveI := h
  have hnf : ¬ IsField (Localization.AtPrime p) := fun hF =>
    IsDiscreteValuationRing.not_a_field (R := Localization.AtPrime p)
      ((IsLocalRing.isField_iff_maximalIdeal_eq).mp hF)
  have hd1 : ringKrullDim (Localization.AtPrime p) = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one (Localization.AtPrime p) hnf
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)] at hd1
  exact_mod_cast hd1
end S_Ideal_height_eq_one_of_isDiscreteValuationRing_localization_atPrime
end FermatProofs
end
section

theorem Ideal.height_eq_one_of_isDiscreteValuationRing_localization_atPrime
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime]
    (h : IsDiscreteValuationRing (Localization.AtPrime p)) : p.height = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_height_eq_one_of_isDiscreteValuationRing_localization_atPrime.solution
end
section
namespace FermatProofs.S_IsIntegrallyClosed_height_eq_one_of_mem_associatedPrimes

theorem solution
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) : P.height = 1 :=
  Ideal.height_eq_one_of_isDiscreteValuationRing_localization_atPrime P
    (IsIntegrallyClosed.isDiscreteValuationRing_localization_of_mem_associatedPrimes hx P hP)
end S_IsIntegrallyClosed_height_eq_one_of_mem_associatedPrimes
end FermatProofs
end
section

theorem IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) : P.height = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_IsIntegrallyClosed_height_eq_one_of_mem_associatedPrimes.solution
end
section
namespace FermatProofs.S_IsIntegrallyClosed_exists_algebraMap_eq_of_forall_height_eq_one

theorem solution
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (x : K)
    (hx : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      ∃ r s : R, s ∉ p ∧ x * algebraMap R K s = algebraMap R K r) :
    ∃ r : R, algebraMap R K r = x := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  by_cases hab : b ∣ a
  · obtain ⟨d, rfl⟩ := hab
    exact ⟨d, by rw [map_mul, mul_div_cancel_left₀ _ hbK]⟩
  exfalso

  have ha : Ideal.Quotient.mk (Ideal.span {b}) a ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨p, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ ha
  haveI := hp.isPrime

  have h1 : p.height = 1 := IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes hb0 p hp
  obtain ⟨r, s, hs, hrs⟩ := hx p h1

  have hsa : s * a = b * r := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, ← hrs]
    field_simp

  refine hs (hle ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact ⟨r, hsa⟩
end S_IsIntegrallyClosed_exists_algebraMap_eq_of_forall_height_eq_one
end FermatProofs
end
section

theorem IsIntegrallyClosed.exists_algebraMap_eq_of_forall_height_eq_one
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (x : K)
    (hx : ∀ (p : Ideal R) [p.IsPrime], p.height = 1 →
      ∃ r s : R, s ∉ p ∧ x * algebraMap R K s = algebraMap R K r) :
    ∃ r : R, algebraMap R K r = x := by p2m_exact_reverting @_root_.FermatProofs.S_IsIntegrallyClosed_exists_algebraMap_eq_of_forall_height_eq_one.solution
end
