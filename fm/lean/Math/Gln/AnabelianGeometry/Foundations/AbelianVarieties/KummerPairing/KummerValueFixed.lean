import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.KummerPairing.PrincipalTrivialPairing
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.KummerFunctionNumerator
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.ReductionToDegree
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.AdditivityInPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.TrivialDivisorMain

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def KummerValueFixed : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (m : ℕ) (P : C.CurvePlace₂) (x a : T.M), 2 ≤ m → ¬ p ∣ m → C.IsGenericPointOver (k0 K k Ω) P →
    π P = ZarhinThetaJacobians.cl T (m • x) → a ∈ T.TorsionPreimageSubgroup m → T.IsFixedOverSubfield (k0 K k Ω) a → HasThetaPullbackDatum C T π a 0 →
    ∃ b : T.M, T.IsFixedOverSubfield (k0 K k Ω) b ∧ KummerFunctionDenominator T m b x ≠ 0 ∧ KummerFunctionNumerator T m a b x ≠ 0 ∧
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) →
        σ (KummerFunctionNumerator T m a b x / KummerFunctionDenominator T m b x) = KummerFunctionNumerator T m a b x / KummerFunctionDenominator T m b x

def TrivialDivisorOfFixedKummer : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (m : ℕ) (P : C.CurvePlace₂) (x a : T.M) (D : C.Dv), 2 ≤ m → ¬ p ∣ m → C.IsGenericPointOver (k0 K k Ω) P →
    π P = ZarhinThetaJacobians.cl T (m • x) → a ∈ T.TorsionPreimageSubgroup m → T.IsFixedOverSubfield (k0 K k Ω) a → HasThetaPullbackDatum C T π a D →
    (∀ b : T.M, T.IsFixedOverSubfield (k0 K k Ω) b → KummerFunctionDenominator T m b x ≠ 0 →
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) →
        σ (KummerFunctionNumerator T m a b x / KummerFunctionDenominator T m b x) = KummerFunctionNumerator T m a b x / KummerFunctionDenominator T m b x) →
    HasThetaPullbackDatum C T π a 0

theorem le_pointField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) : L ≤ C.ptF L P :=
  fun _ hc => IntermediateField.subset_adjoin K _ (Or.inl hc)

theorem smul_sub_mem_torsion_of_fixes_pointField₂ {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω} {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {m : ℕ} {P : C.CurvePlace₂} {x : T.M}
    (hP : π P = ZarhinThetaJacobians.cl T (m • x)) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) :
    σ • x - x ∈ T.TorsionPreimageSubgroup m := by
  have h1 := (hπ P (m • x) hP).1
  have h2 := hT.o5e (m • x) σ (fun a ha => hσ a (h1 ha))
  change m • (σ • x - x) ∈ T.Λ
  rw [smul_sub, ← smul_comm σ m x]
  exact h2

theorem galois_kummerFunction_div_smul_eq_map {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (m : ℕ) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) (a b : T.M)
    (ha : T.IsFixedOverSubfield (k0 K k Ω) a) (hb : T.IsFixedOverSubfield (k0 K k Ω) b) (hma : m • a ∈ T.Λ) (X : T.M)
    (hX : KummerFunctionDenominator T m b X ≠ 0) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) :
    KummerFunctionNumerator T m a b (σ • X) / KummerFunctionDenominator T m b (σ • X) =
      σ (KummerFunctionNumerator T m a b X / KummerFunctionDenominator T m b X) := by
  obtain ⟨hf, hg⟩ := kummerFunction_numerator_denominator_mem_sections hp hU hT Products₂.s0c m hm hpm a b ha hb hma
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hR := (Products₂.s0b p K k Ω hp hU h T hT _ hk0 (m ^ 2) (m • b) _ (by nlinarith)
    (fx_nsmul_of_fx m hb) hf).2.2.2 _ hg
  exact (hR.1 X hX).2.2 σ hσ

theorem kc_add_of_mem_lattice {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a y : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T π a D) (hy : y ∈ T.Λ) : HasThetaPullbackDatum C T π (a + y) D := by
  have hKtc : Ktc := thetaPullback_add_of_finite_of_ratio
    (thetaZeroPlacesFinite_of_hypotheses (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L)
    (thetaRatioIsValue_of_hypotheses₂ (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L)
  obtain ⟨e, c, hc⟩ := hK
  obtain ⟨e', c', hc'⟩ := thetaPullback_const p K k Ω hp hU C hC h T hT π hπ y (Or.inl hy)
  obtain ⟨e'', h''⟩ := hKtc p K k Ω hp hU C hC h T hT π hπ a y D 0 e e' c c' hc hc'
  rw [add_zero] at h''
  exact ⟨e'', c * c', h''⟩

theorem mem_prin_of_hasThetaPullbackDatum_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T π a D) (hK0 : HasThetaPullbackDatum C T π a 0) : D ∈ B.Prin Ω C.F := by
  have := sub_mem_prin_of_hasThetaPullbackDatum
    (thetaZeroPlacesFinite_of_hypotheses (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L)
    p K k Ω hp hU C hC h T hT π hπ a D 0 hK hK0
  rwa [sub_zero] at this

theorem hasThetaPullbackDatum_zero_of_mem_prin {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {T : ThetaVarietyData K Ω} {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {a : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T π a D) (hD : D ∈ B.Prin Ω C.F) : HasThetaPullbackDatum C T π a 0 :=
  hasThetaPullbackDatum_of_sub_mem_prin p K k Ω hp hU C hC T π a D 0 hK (by rwa [sub_zero])

theorem exists_rational_torsion_rep_pairing_eq {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {m : ℕ} (hpm : ¬ p ∣ m) {a : T.M} (ha : a ∈ T.TorsionPreimageSubgroup m) :
    ∃ y ∈ T.Λ, T.IsFixedOverSubfield (k0 K k Ω) (a + y) ∧ a + y ∈ T.TorsionPreimageSubgroup m ∧
      ∀ t ∈ T.TorsionPreimageSubgroup m, T.ee m t (a + y) = T.ee m t a := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hfl := (Products₂.dv p K k Ω hp hU h T hT m hpm).2.2 a ha
  obtain ⟨y, hy, hF⟩ := hT.o6b _ hk0 a hfl
  have hyT : y ∈ T.TorsionPreimageSubgroup m := T.Λ.nsmul_mem hy m
  refine ⟨y, hy, hF, (T.TorsionPreimageSubgroup m).add_mem ha hyT, fun t ht => ?_⟩
  obtain ⟨hbil, hlam, -⟩ := Products₂.s2 p K k Ω hp hU h T hT m hpm
  rw [(hbil a y t ha hyT ht).2, (hlam t y ht hy).1, mul_one]

theorem eq_one_or_two_le_of_not_dvd {m : ℕ} {p : ℕ} (hpm : ¬ p ∣ m) : m = 1 ∨ 2 ≤ m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · left
    interval_cases m
    · exact absurd (dvd_zero p) hpm
    · rfl
  · exact Or.inr h

theorem trivialPairingOfPrincipal_of_kummerValueFixed (hA : KummerValueFixed) : TrivialKummerPairingOfPrincipal := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ m P x a D hm hP hx ha hK hD σ hσ
  have ht := smul_sub_mem_torsion_of_fixes_pointField₂ hT hπ hx σ hσ
  obtain ⟨-, hlam, -⟩ := Products₂.s2 p K k Ω hp hU h T hT m hm
  rcases eq_one_or_two_le_of_not_dvd hm with rfl | hm2
  · have haL : a ∈ T.Λ := by
      have : 1 • a ∈ T.Λ := ha
      rwa [one_smul] at this
    exact (hlam _ a ht haL).1
  · obtain ⟨y, hy, hFa, ha', hee⟩ := exists_rational_torsion_rep_pairing_eq hp hU hT hm ha
    rw [← hee _ ht]
    have hK0 : HasThetaPullbackDatum C T π (a + y) 0 := kc_add_of_mem_lattice hp hU hC hT hπ (hasThetaPullbackDatum_zero_of_mem_prin hp hU hC hK hD) hy
    obtain ⟨b, hb, hg, hf, hfix⟩ := hA p K k Ω hp hU C hC h T hT π hπ m P x (a + y) hm2 hm hP hx ha'
      hFa hK0
    have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (le_pointField C _ P hc)
    have e1 := galois_kummerFunction_div_smul_eq_map hp hU hT m hm2 hm (a + y) b hFa hb ha' x hg σ hσk
    have e2 := kummerFunction_quotient_add hT m (a + y) b (σ • x - x) x ha' ht
    have ex : x + (σ • x - x) = σ • x := by abel
    rw [ex, e1, hfix σ hσ] at e2
    have hne : KummerFunctionNumerator T m (a + y) b x / KummerFunctionDenominator T m b x ≠ 0 := div_ne_zero hf hg
    have := mul_right_cancel₀ hne (e2.symm.trans (one_mul _).symm)
    exact this

theorem principalOfTrivialPairing_of_trivialDivisor (hB : TrivialDivisorOfFixedKummer) : PrincipalOfTrivialKummerPairing := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ m P x a D hm hP hx ha hK hall
  rcases eq_one_or_two_le_of_not_dvd hm with rfl | hm2
  · have haL : a ∈ T.Λ := by
      have : 1 • a ∈ T.Λ := ha
      rwa [one_smul] at this
    exact mem_prin_of_hasThetaPullbackDatum_zero hp hU hC hT hπ hK (thetaPullback_const p K k Ω hp hU C hC h T hT π hπ a (Or.inl haL))
  · obtain ⟨y, hy, hFa, ha', hee⟩ := exists_rational_torsion_rep_pairing_eq hp hU hT hm ha
    have hKy : HasThetaPullbackDatum C T π (a + y) D := kc_add_of_mem_lattice hp hU hC hT hπ hK hy
    have hK0' := hB p K k Ω hp hU C hC h T hT π hπ m P x (a + y) D hm2 hm hP hx ha' hFa hKy
      (fun b hb hg σ hσ => by
        have ht := smul_sub_mem_torsion_of_fixes_pointField₂ hT hπ hx σ hσ
        have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (le_pointField C _ P hc)
        have e1 := galois_kummerFunction_div_smul_eq_map hp hU hT m hm2 hm (a + y) b hFa hb ha' x hg σ hσk
        have e2 := kummerFunction_quotient_add hT m (a + y) b (σ • x - x) x ha' ht
        have ex : x + (σ • x - x) = σ • x := by abel
        rw [ex, e1, hee _ ht, hall σ hσ, one_mul] at e2
        exact e2)
    have hK0 : HasThetaPullbackDatum C T π (a + y + -y) 0 := kc_add_of_mem_lattice hp hU hC hT hπ hK0' (T.Λ.neg_mem hy)
    rw [add_neg_cancel_right] at hK0
    exact mem_prin_of_hasThetaPullbackDatum_zero hp hU hC hT hπ hK hK0

theorem km_of_kummerValueFixed_trivialDivisor (hA : KummerValueFixed) (hB : TrivialDivisorOfFixedKummer) : CurvePairFourthProperty :=
  curvePairFourthProperty_of_trivialPairing (trivialPairingOfPrincipal_of_kummerValueFixed hA) (principalOfTrivialPairing_of_trivialDivisor hB)

end PadicSections.G.Mv
