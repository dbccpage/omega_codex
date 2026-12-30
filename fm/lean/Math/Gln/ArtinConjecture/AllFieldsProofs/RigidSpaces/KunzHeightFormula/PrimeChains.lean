import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.KunzHeightFormula.DimensionOne

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RTangent1

open IsLocalRing

def derivMap {K L : Type} [Field K] [Field L] (e : K ≃+* L) (D : Derivation ℤ K K) :
    Derivation ℤ L L where
  toFun y := e (D (e.symm y))
  map_add' x y := by simp
  map_smul' n y := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    show e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem derivMap_apply {K L : Type} [Field K] [Field L] (e : K ≃+* L) (D : Derivation ℤ K K)
    (y : L) : derivMap e D y = e (D (e.symm y)) := rfl

theorem tanDim_congr {K L : Type} [Field K] [Field L] (e : K ≃+* L) :
    ArtinAllFields.tanDim (RingHom.id K) = ArtinAllFields.tanDim (RingHom.id L) := by
  rw [tanDim_id, tanDim_id]
  let j : Derivation ℤ K K ≃+ Derivation ℤ L L :=
    { toFun := derivMap e
      invFun := derivMap e.symm
      left_inv := fun D => by ext y; simp [derivMap_apply]
      right_inv := fun D => by ext y; simp [derivMap_apply]
      map_add' := fun D D' => by ext y; simp [derivMap_apply] }
  have h := rank_eq_of_equiv_equiv (e : K → L) j e.bijective (fun r D => by
    ext y
    change e ((r • D) (e.symm y)) = e r * e (D (e.symm y))
    rw [Derivation.smul_apply, smul_eq_mul, map_mul])
  unfold Module.finrank
  rw [h]

variable {p : ℕ} [hp : Fact p.Prime]

theorem kunz_pdim_eq_succ_of_covBy {A : Type} [CommRing A] [IsNoetherianRing A] [ArtinAllFields.FFinite p A]
    {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (hp' : (p : A) ∈ P) (hlt : P < Q)
    (hcov : ∀ J : Ideal A, J.IsPrime → P < J → J < Q → False) :
    ArtinAllFields.primeClosureDim P = ArtinAllFields.primeClosureDim Q + 1 := by
  classical
  set B := A ⧸ P
  have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ Q := by rw [Ideal.mk_ker]; exact hlt.le
  have hQ' : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  set Q' := Q.map (Ideal.Quotient.mk P) with hQ'def
  set R := Localization.AtPrime Q'
  have hpB : (p : B) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact hp'
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap B R), hpB, map_zero])
  have hcm : ∀ I : Ideal A, P ≤ I → (I.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = I := by
    intro I hI
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.mpr hI]
  have hbelow : ∀ q : Ideal B, q.IsPrime → q < Q' → q = ⊥ := by
    intro q hq hqQ
    set J := q.comap (Ideal.Quotient.mk P)
    have hPJ : P ≤ J := by
      intro x hx
      change Ideal.Quotient.mk P x ∈ q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact q.zero_mem
    have hJQ : J < Q := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [← hcm Q hlt.le]; exact Ideal.comap_mono hqQ.le
      · intro hJ
        apply hqQ.ne
        rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q]
        exact congrArg (Ideal.map (Ideal.Quotient.mk P)) hJ
    have hJP : J = P := by
      by_contra hne
      exact hcov J (Ideal.comap_isPrime _ q) (lt_of_le_of_ne hPJ (Ne.symm hne)) hJQ
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q]
    change J.map (Ideal.Quotient.mk P) = ⊥
    rw [hJP, Ideal.map_quotient_self]
  have : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height Q' R]
    have : Q'.height ≤ ((1 : ℕ) : ℕ∞) := by
      rw [Ideal.height_le_iff]
      intro q hq hqQ
      rw [hbelow q hq hqQ, Ideal.height_bot]
      exact zero_lt_one
    exact_mod_cast this
  obtain ⟨q, hqQ, hqP⟩ := Set.exists_of_ssubset hlt
  have hm : maximalIdeal R ≠ ⊥ := by
    intro hbot
    have h1 : algebraMap B R (Ideal.Quotient.mk P q) ∈ maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R Q' _).mpr (Ideal.mem_map_of_mem _ hqQ)
    rw [hbot, Ideal.mem_bot] at h1
    have h2 := IsLocalization.injective R (M := Q'.primeCompl)
      (le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 Q'.zero_mem))
      (h1.trans (map_zero _).symm)
    exact hqP (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  set K := P.ResidueField
  have hunit : ∀ y : Q'.primeCompl, IsUnit (algebraMap B K y) := by
    intro y
    apply IsUnit.mk0
    intro h0
    apply y.2
    rw [(IsFractionRing.injective B K) (h0.trans (map_zero _).symm)]
    exact Q'.zero_mem
  letI : Algebra R K := (IsLocalization.lift hunit).toAlgebra
  have : IsScalarTower B R K :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq hunit x).symm)
  have : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization Q'.primeCompl R K
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap B K), hpB, map_zero])
  have hmain := ring_main (p := p) (R := R) (K := K) hm
  have e : Q'.ResidueField ≃+* Q.ResidueField :=
    IsFractionRing.ringEquivOfRingEquiv (DoubleQuot.quotQuotEquivQuotOfLE hlt.le)
  change ArtinAllFields.tanDim (RingHom.id K) = ArtinAllFields.tanDim (RingHom.id Q.ResidueField) + 1
  rw [hmain]
  congr 1
  exact tanDim_congr e

theorem primeClosureDim_eq_main {A : Type} [CommRing A] [IsNoetherianRing A] [ArtinAllFields.FFinite p A]
    {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (hp' : (p : A) ∈ P) (h : P ≤ Q) :
    (ArtinAllFields.primeClosureDim P : ℕ∞) = ArtinAllFields.primeClosureDim Q + (Q.map (Ideal.Quotient.mk P)).height := by
  classical
  have hcm : ∀ I : Ideal A, P ≤ I →
      (I.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = I := by
    intro I hI
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hI]
  have hprime : ∀ I : Ideal A, I.IsPrime → P ≤ I → (I.map (Ideal.Quotient.mk P)).IsPrime :=
    fun I hI hPI => Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hPI)
  have key : ∀ n : ℕ, ∀ (Q : Ideal A) [Q.IsPrime], P ≤ Q →
      (Q.map (Ideal.Quotient.mk P)).height = n → ArtinAllFields.primeClosureDim P = ArtinAllFields.primeClosureDim Q + n := by
    intro n
    induction n with
    | zero =>
      intro Q _ hPQ h0
      have hbot : Q.map (Ideal.Quotient.mk P) = ⊥ :=
        Ideal.height_eq_zero_iff_eq_bot.mp (by exact_mod_cast h0)
      have hQP : Q ≤ P := by
        intro x hx
        have hmem : Ideal.Quotient.mk P x ∈ Q.map (Ideal.Quotient.mk P) := Ideal.mem_map_of_mem _ hx
        rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
        exact hmem
      obtain rfl : Q = P := le_antisymm hQP hPQ
      simp
    | succ n ih =>
      intro Q _ hPQ hn
      have hQ' := hprime Q ‹_› hPQ
      let x : PrimeSpectrum (A ⧸ P) := ⟨Q.map (Ideal.Quotient.mk P), hQ'⟩
      have hx : Order.height x = ((n + 1 : ℕ) : ℕ∞) := by
        rw [← PrimeSpectrum.height_eq_orderHeight]; exact hn
      obtain ⟨_, hex, hall⟩ := Order.height_eq_coe_iff.mp hx
      obtain ⟨y, hyx, hy⟩ : ∃ y < x, Order.height y = n := by
        rcases hex with h0 | ⟨y, hyx, hy⟩
        · omega
        · refine ⟨y, hyx, ?_⟩
          rw [hy, ← ENat.natCast_one, ← ENat.natCast_sub]
          simp
      have hJprime : (y.asIdeal.comap (Ideal.Quotient.mk P)).IsPrime := Ideal.comap_isPrime _ _
      have hPJ : P ≤ y.asIdeal.comap (Ideal.Quotient.mk P) := fun a ha => by
        change Ideal.Quotient.mk P a ∈ y.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact y.asIdeal.zero_mem
      have hJmap : (y.asIdeal.comap (Ideal.Quotient.mk P)).map (Ideal.Quotient.mk P) = y.asIdeal :=
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
      have hyx' : y.asIdeal < Q.map (Ideal.Quotient.mk P) := hyx
      have hJQ : y.asIdeal.comap (Ideal.Quotient.mk P) < Q := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [← hcm Q hPQ]; exact Ideal.comap_mono hyx'.le
        · intro hJQ; apply hyx'.ne; rw [← hJmap, hJQ]
      have hJn : ((y.asIdeal.comap (Ideal.Quotient.mk P)).map (Ideal.Quotient.mk P)).height = n := by
        rw [hJmap, PrimeSpectrum.height_eq_orderHeight]; exact hy
      have h1 := ih (y.asIdeal.comap (Ideal.Quotient.mk P)) hPJ hJn
      have hcov : ∀ I : Ideal A, I.IsPrime → y.asIdeal.comap (Ideal.Quotient.mk P) < I →
          I < Q → False := by
        intro I hI hJI hIQ
        have hPI : P ≤ I := hPJ.trans hJI.le
        let z : PrimeSpectrum (A ⧸ P) := ⟨I.map (Ideal.Quotient.mk P), hprime I hI hPI⟩
        have hyz : y < z := by
          show y.asIdeal < I.map (Ideal.Quotient.mk P)
          rw [← hJmap]
          refine lt_of_le_of_ne (Ideal.map_mono hJI.le) ?_
          intro he; apply hJI.ne; rw [← hcm _ hPJ, he, hcm I hPI]
        have hzx : z < x := by
          show I.map (Ideal.Quotient.mk P) < Q.map (Ideal.Quotient.mk P)
          refine lt_of_le_of_ne (Ideal.map_mono hIQ.le) ?_
          intro he; apply hIQ.ne; rw [← hcm I hPI, he, hcm Q hPQ]
        have h2 := hall z hzx
        have h3 := Order.height_strictMono hyz (by rw [hy]; exact ENat.natCast_lt_top n)
        rw [hy] at h3
        have h4 := Order.add_one_le_of_lt h3
        push_cast at h2
        exact absurd h2 (not_lt.mpr h4)
      have h2 := kunz_pdim_eq_succ_of_covBy (p := p) (hPJ hp') hJQ hcov
      rw [h1, h2]
      ring
  have hQ' := hprime Q ‹_› h
  have hfin : (Q.map (Ideal.Quotient.mk P)).height ≠ ⊤ := Ideal.height_ne_top hQ'.ne_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn, key n Q h hn.symm]
  push_cast
  rfl

end ArtinAllFieldsProofs.RTangent1
