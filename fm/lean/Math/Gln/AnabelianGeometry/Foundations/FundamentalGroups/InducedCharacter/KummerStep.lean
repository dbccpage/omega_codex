import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.SumStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.ClearingDenominators
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.FiniteFieldCharacter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.KummerElements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupStabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.IntegralPolynomial
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.BivariatePolynomial
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Exponent
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.KummerValues
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.FrobeniusQuotient
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.PrimeFieldConstants

open Polynomial

noncomputable section

namespace PadicSections
namespace G
namespace KummerStepAtLevel
open HE

theorem sepConst {p : ℕ} [Fact p.Prime] (x : RatFuncZModClosure p) (hx : x ∈ kSet (K := RatFunc (ZMod p)) p) :
    IsSeparable (RatFunc (ZMod p)) x := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hsep : ((X : Polynomial (RatFunc (ZMod p))) ^ (p ^ n) - X).Separable :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  apply hsep.of_dvd
  apply minpoly.dvd
  simp [hxn]

theorem additive_on_subgroup_map_pow₃ {G : Type} [Group G] {r : ℕ} (N : Subgroup G) (be : G → ZMod r)
    (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) (z : G) (hz : z ∈ N) :
    ∀ n : ℕ, be (z ^ n) = (n : ZMod r) * be z := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have := hbe 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    have h2 : be 1 + be 1 - be 1 = be 1 - be 1 := by rw [← this]
    simpa using h2
  | succ n ih =>
    rw [pow_succ, hbe _ (N.pow_mem hz n) _ hz, ih]
    push_cast; ring

theorem main : KummerInducedCharacterAtLevel := by
  classical
  intro hR1 hR2 p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb r hr hrl
    hrQ N _ hNo hcard be hbe ζ hζ
  have hp0 : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
  haveI : CharP D.Om p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Fact.out hp0)
  have hQ2 := two_le_card_rootsField hKo b hb
  haveI := finite_rootsField_of_two_le_card D b hQ2
  set q := Qb l D b - 1 with hq
  have hq1 : 1 ≤ q := by omega
  have hcardU : r ∣ Nat.card (rootsField D.Om l b)ˣ := by
    rw [Nat.card_units]; exact hrQ
  obtain ⟨om, u0, hom, hu0⟩ := FiniteFieldInjectiveCharacter.exists_injective_character_eq_rootOfUnity r hcardU ζ hζ
  have hu0k : ((u0 : rootsField D.Om l b) : D.Om) ∈ algebraicConstants p D := rootsField_mem_algebraicConstants D b hp0 hQ2 _
  have hu0L : ((u0 : rootsField D.Om l b) : D.Om) ∈ LevelConstants p l D m' b :=
    ⟨(le_sup_right : rootsField D.Om l b ≤ LevelCompositumField l D m' b) (u0 : rootsField D.Om l b).2, hu0k⟩
  set ζ' : RatFuncZModClosure p := e1 ((u0 : rootsField D.Om l b) : D.Om) with hζ'
  have hζ'p : IsPrimitiveRoot ζ' r := by
    have h1 : IsPrimitiveRoot (om u0) r := IsPrimitiveRoot.coe_units_iff.1 (by rw [hu0]; exact hζ)
    have h2 : IsPrimitiveRoot u0 r := h1.of_map_of_injective hom
    have h3 : IsPrimitiveRoot (u0 : rootsField D.Om l b) r := IsPrimitiveRoot.coe_units_iff.2 h2
    have h3' : IsPrimitiveRoot ((u0 : rootsField D.Om l b) : D.Om) r :=
      h3.map_of_injective (f := (rootsField D.Om l b).subtype) Subtype.val_injective
    have h4 : IsPrimitiveRoot (⟨_, hu0k⟩ : LevelConstantsFiniteness.constantsSubfield p D) r :=
      (show IsPrimitiveRoot ((LevelConstantsFiniteness.constantsSubfield p D).subtype ⟨_, hu0k⟩) r from h3').of_map_of_injective
        Subtype.val_injective
    have hinj : Function.Injective (ConstantEmbeddingCoefficients.e1R e1 he1) :=
      fun a b h => Subtype.ext (he1.1 a.2 b.2 h)
    exact h4.map_of_injective hinj
  set E := IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' LevelConstants p l D m' b) with hEdef
  have hE : E ≤ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, hc, rfl⟩
    exact mem_separableClosure_iff.2 (sepConst _ (he1.2.1 hc.2))
  have hζE : ζ' ∈ E := IntermediateField.subset_adjoin _ _ ⟨_, hu0L, rfl⟩
  obtain ⟨β, hβs, hβC⟩ := exists_separable_stabilizer_eq N hNo
  obtain ⟨Q, β', hQm, hQs, hQβ, hQst, hQr⟩ :=
    exists_integral_polynomial_same_stabilizer (R := Polynomial (ZMod p)) (F := RatFunc (ZMod p)) (A := RatFuncZModClosure p) β hβs
  obtain ⟨P₀, hP₀m, hP₀c, hcb⟩ := exists_monic_bivariate_enc D e1 he1 Q hQm
  have hf0 : bivariateTransport e1 P₀ ≠ 0 := by rw [hcb]; exact (hQm.map _).ne_zero
  set S := (bivariateTransport e1 P₀).roots.toFinset with hS
  have hmemS : ∀ α, α ∈ S ↔ (bivariateTransport e1 P₀).eval α = 0 := by
    intro α; rw [hS, Multiset.mem_toFinset, mem_roots hf0, IsRoot.def]
  have hβst : ∀ σ : RatFuncZModGaloisGroup p, σ β' = β' ↔ σ ∈ N := fun σ => by rw [hQst, hβC]
  have hS1 : ∀ α ∈ S, ∃ σ : RatFuncZModGaloisGroup p, σ β' = α := by
    intro α hα; rw [hmemS, hcb] at hα; exact hQr α hα
  have hS2 : ∀ σ : RatFuncZModGaloisGroup p, σ β' ∈ S := by
    intro σ
    rw [hmemS, hcb]
    have hfix : (Q.map (algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p))).map (σ : RatFuncZModClosure p →+* RatFuncZModClosure p) =
        Q.map (algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p)) := by
      rw [Polynomial.map_map]
      congr 1
      refine RingHom.ext fun c => ?_
      show σ (algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) c) = _
      rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p), σ.commutes]
    have h := Polynomial.eval₂_at_apply (p := Q.map (algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p)))
      (σ : RatFuncZModClosure p →+* RatFuncZModClosure p) β'
    rw [← eval_map, hfix, hQβ, map_zero] at h
    exact h
  have hβ's : IsSeparable (RatFunc (ZMod p)) β' := by
    have hs2 : (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable := by
      rw [← Polynomial.separable_map (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)), Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq]
      exact hQs
    apply hs2.of_dvd
    apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_def, ← eval_map]
    exact hQβ
  obtain ⟨y, hy0, ⟨B, hBE, hBev⟩, hyx⟩ := KummerConjugateOpen.core N β' hβst hβ's S hS1 hS2 E hE r q
    hr.one_lt.le hrQ ζ' hζE hζ'p be hbe.1 hbe.2
  obtain ⟨Bp, d, hd0, hBpc, hcB⟩ := ClearDenominatorEnc.encPoly_clear_denominator (l := l) e1 he1 m' b B hBE q hq1
  set dA := algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) d with hdA
  have hdA0 : dA ≠ 0 := by
    rw [hdA, IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p)]
    exact (_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero hd0)
  have hBpev : ∀ α ∈ S, (bivariateTransport e1 Bp).eval α = (dA * y α) ^ q := by
    intro α hα
    rw [hcB, eval_mul, eval_C, hBev α hα, mul_pow]
  have hP₀L : ∀ n i, (P₀.coeff n).coeff i ∈ LevelConstants p l D m' b :=
    fun n i => PrimeConstantsFixed.primeField_subset_levelConstants l D hp0 m' b (hP₀c n i)
  have hsep : (bivariateTransport e1 P₀).Separable := by rw [hcb]; exact hQs
  have hBnz : ∀ α, (bivariateTransport e1 P₀).eval α = 0 → (bivariateTransport e1 Bp).eval α ≠ 0 := by
    intro α hα
    have hαS := (hmemS α).2 hα
    rw [hBpev α hαS]
    exact pow_ne_zero _ (mul_ne_zero hdA0 (hy0 α hαS))
  obtain ⟨N₀, hN₀, Th, hTh, hform⟩ := hR2 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b
    hm hb P₀ Bp hP₀m (fun n i => ⟨hP₀L n i, hBpc n i⟩) hsep hBnz om
  refine ⟨N₀, hN₀, Th, hTh, fun g x hgx hxN => ?_⟩
  obtain ⟨-, hxU⟩ := LevelConstantsFixedEval.mem_GLa_and_mem_CGUp_of_mem_partnerPairLimitSet p l D e1 t m' b g x hgx
  obtain ⟨e, he⟩ := kummerExponentExists_holds p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 b hb P₀.natDegree
  have her : ((e : ℕ) : ZMod r) = 1 := by
    obtain ⟨-, hpe, hmod⟩ := he
    set v := padicValNat p P₀.natDegree.factorial
    have hpv : p ^ v ∣ P₀.natDegree.factorial := pow_padicValNat_dvd
    have hM : P₀.natDegree.factorial * (Qb l D b - 1) / p ^ v =
        P₀.natDegree.factorial / p ^ v * (Qb l D b - 1) := (Nat.div_mul_right_comm hpv _).symm
    have hrM : r ∣ P₀.natDegree.factorial * (Qb l D b - 1) / p ^ v := by
      rw [hM]; exact Dvd.dvd.mul_left hrQ _
    have h1 : e ≡ 1 [MOD P₀.natDegree.factorial * (Qb l D b - 1) / p ^ v] := hmod
    have h2 : e ≡ 1 [MOD r] := Nat.ModEq.of_dvd hrM h1
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact h2
  have hfixN : ∀ z ∈ N, ∀ α ∈ S, z α = α := by
    intro z hz α hα
    obtain ⟨σ, rfl⟩ := hS1 α hα
    have hc : σ⁻¹ * z * σ ∈ N := by
      have := (inferInstance : N.Normal).conj_mem z hz σ⁻¹
      rwa [inv_inv] at this
    have h1 := (hβst _).2 hc
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
    have h2 := congrArg σ h1
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2
  have hKwd : ∀ τ τ' : RatFuncZModGaloisGroup p, τ β' = τ' β' → be (τ⁻¹ * x * τ) = be (τ'⁻¹ * x * τ') := by
    intro τ τ' hττ
    have hm : τ⁻¹ * τ' ∈ N := by
      apply (hβst _).1
      rw [AlgEquiv.mul_apply, ← hττ, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have hc : τ⁻¹ * x * τ ∈ N := by
      have := (inferInstance : N.Normal).conj_mem x hxN τ⁻¹
      rwa [inv_inv] at this
    have he : τ'⁻¹ * x * τ' = (τ⁻¹ * τ')⁻¹ * (τ⁻¹ * x * τ) * (τ⁻¹ * τ') := by group
    rw [he, KummerConjugateOpen.map_inv_mul_mul_eq_of_additive_on_subgroup N be hbe.1 _ _ hm hc]
  let kf : RatFuncZModClosure p → ℕ := fun α =>
    if h : ∃ σ : RatFuncZModGaloisGroup p, σ β' = α then (be ((Classical.choose h)⁻¹ * x * Classical.choose h)).val else 0
  have hkf : ∀ α (σ : RatFuncZModGaloisGroup p), σ β' = α → kf α = (be (σ⁻¹ * x * σ)).val := by
    intro α σ hσ
    have h : ∃ σ : RatFuncZModGaloisGroup p, σ β' = α := ⟨σ, hσ⟩
    show (if h : ∃ σ : RatFuncZModGaloisGroup p, σ β' = α then (be ((Classical.choose h)⁻¹ * x * Classical.choose h)).val
      else 0) = _
    rw [dif_pos h, hKwd _ σ ((Classical.choose_spec h).trans hσ.symm)]
  let zf : RatFuncZModClosure p → (rootsField D.Om l b)ˣ := fun α => u0 ^ kf α
  let w : RatFuncZModClosure p → RatFuncZModClosure p := fun α => dA * y α
  have hw : ∀ α, (bivariateTransport e1 P₀).eval α = 0 → w α ^ (Qb l D b - 1) = (bivariateTransport e1 Bp).eval α :=
    fun α hα => (hBpev α ((hmemS α).2 hα)).symm
  have hxeN : x ^ e ∈ N := N.pow_mem hxN e
  have hxeU : x ^ e ∈ E.fixingSubgroup := (E.fixingSubgroup).pow_mem hxU e
  have hzf : ∀ α, (bivariateTransport e1 P₀).eval α = 0 → (x ^ e) α = α →
      e1 ((zf α : rootsField D.Om l b) : D.Om) = (x ^ e) (w α) / w α := by
    intro α hα _
    have hαS := (hmemS α).2 hα
    obtain ⟨σ, hσ⟩ := hS1 α hαS
    have hc : σ⁻¹ * x * σ ∈ N := by
      have := (inferInstance : N.Normal).conj_mem x hxN σ⁻¹
      rwa [inv_inv] at this
    have hpw : σ⁻¹ * x ^ e * σ = (σ⁻¹ * x * σ) ^ e := by
      have := conj_pow (a := σ⁻¹) (b := x) (i := e)
      rw [inv_inv] at this; exact this.symm
    have hbee : be (σ⁻¹ * x ^ e * σ) = be (σ⁻¹ * x * σ) := by
      rw [hpw, additive_on_subgroup_map_pow₃ N be hbe.1 _ hc e, her, one_mul]
    have hdfix : (x ^ e) dA = dA := by
      rw [hdA, IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p)]
      exact (x ^ e).commutes _
    have hyxe := hyx (x ^ e) hxeN hxeU α hαS σ hσ
    rw [hbee] at hyxe
    show e1 (((u0 ^ kf α : (rootsField D.Om l b)ˣ) : rootsField D.Om l b) : D.Om) = (x ^ e) (dA * y α) / (dA * y α)
    rw [map_mul, hdfix, hyxe, hkf α σ hσ]
    have hcoe : (((u0 ^ (be (σ⁻¹ * x * σ)).val : (rootsField D.Om l b)ˣ) : rootsField D.Om l b) : D.Om) =
        ((u0 : rootsField D.Om l b) : D.Om) ^ (be (σ⁻¹ * x * σ)).val := by
      push_cast; rfl
    rw [hcoe, (constantsEmbedding_pow e1 he1 _ hu0k _).2]
    field_simp [hy0 α hαS]
    rfl
  rw [hform g x hgx e he w hw zf hzf]
  have hset : {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (x ^ e) α = α} = {α | (bivariateTransport e1 P₀).eval α = 0} := by
    ext α
    simp only [Set.mem_setOf_eq]
    exact ⟨And.left, fun h => ⟨h, hfixN _ hxeN α ((hmemS α).2 h)⟩⟩
  rw [hset]
  have hval : ∀ α, ((om (zf α) : ℂˣ) : ℂ) = ζ ^ kf α := by
    intro α
    show ((om (u0 ^ kf α) : ℂˣ) : ℂ) = _
    rw [map_pow, Units.val_pow_eq_pow_val, hu0]
  rw [← finsum_mem_univ (fun ga : RatFuncZModGaloisGroup p ⧸ N => ζ ^ (be (ga.out * x * ga.out⁻¹)).val)]
  symm
  refine finsum_mem_eq_of_bijOn (fun ga : RatFuncZModGaloisGroup p ⧸ N => ga.out⁻¹ β') ⟨?_, ?_, ?_⟩ ?_
  · intro ga _
    exact (hmemS _).1 (hS2 _)
  · intro ga _ gb _ h
    simp only at h
    have hn : gb.out * ga.out⁻¹ ∈ N := by
      apply (hβst _).1
      rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    have hn' : ga.out⁻¹ * gb.out ∈ N := by
      have := (inferInstance : N.Normal).conj_mem _ hn ga.out⁻¹
      rw [show ga.out⁻¹ * (gb.out * ga.out⁻¹) * ga.out⁻¹⁻¹ = ga.out⁻¹ * gb.out by group] at this
      exact this
    rw [← QuotientGroup.out_eq' ga, ← QuotientGroup.out_eq' gb]
    exact QuotientGroup.eq.2 hn'
  · intro α hα
    obtain ⟨σ, hσ⟩ := hS1 α ((hmemS α).2 hα)
    refine ⟨(QuotientGroup.mk σ⁻¹ : RatFuncZModGaloisGroup p ⧸ N), Set.mem_univ _, ?_⟩
    have hn : (QuotientGroup.mk σ⁻¹ : RatFuncZModGaloisGroup p ⧸ N).out⁻¹ * σ⁻¹ ∈ N :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have hn' : σ⁻¹ * (QuotientGroup.mk σ⁻¹ : RatFuncZModGaloisGroup p ⧸ N).out⁻¹ ∈ N := by
      have := (inferInstance : N.Normal).conj_mem _ hn σ⁻¹
      rw [show σ⁻¹ * ((QuotientGroup.mk σ⁻¹ : RatFuncZModGaloisGroup p ⧸ N).out⁻¹ * σ⁻¹) * σ⁻¹⁻¹ =
        σ⁻¹ * (QuotientGroup.mk σ⁻¹ : RatFuncZModGaloisGroup p ⧸ N).out⁻¹ by group] at this
      exact this
    have h1 := (hβst _).2 hn'
    rw [AlgEquiv.mul_apply] at h1
    have h2 := congrArg σ h1
    rw [← AlgEquiv.mul_apply σ σ⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at h2
    show (QuotientGroup.mk σ⁻¹ : RatFuncZModGaloisGroup p ⧸ N).out⁻¹ β' = α
    rw [h2, hσ]
  · intro ga _
    rw [hval, hkf _ ga.out⁻¹ rfl, inv_inv]

end KummerStepAtLevel
end G
end PadicSections

end
