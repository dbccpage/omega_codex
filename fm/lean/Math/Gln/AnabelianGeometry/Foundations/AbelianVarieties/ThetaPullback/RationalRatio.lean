import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Defs
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.GaloisAction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisConjugation.ActionHomomorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaQuotientsDefs

section U

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem chiv_add_eq_mul (T : ThetaVarietyData K Ω) (y : T.Λ) (X a : T.M) :
    T.χv y (X + a) = T.χv y X * T.χv y a := by
  simp [ThetaVarietyData.χv, map_add, toMul_add, Units.val_mul]

theorem chiv_ne_zero (T : ThetaVarietyData K Ω) (y : T.Λ) (X : T.M) : T.χv y X ≠ 0 :=
  Units.ne_zero _

theorem chix_ne_zero (T : ThetaVarietyData K Ω) (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx
  split_ifs
  · exact chiv_ne_zero T _ X
  · exact one_ne_zero

theorem intLinearCombination_four (T : ThetaVarietyData K Ω) (x0 x1 x2 x3 : ℤ) (X b b' a : T.M) :
    T.intLinearCombination ![x0, x1, x2, x3] (Fin.cons X ![b, b', a]) = x0 • X + x1 • b + x2 • b' + x3 • a := by
  simp [ThetaVarietyData.intLinearCombination, Fin.sum_univ_succ]
  abel

theorem gf_thetaRatioExponent_eq (T : ThetaVarietyData K Ω) (m : ℕ) (hm : 2 ≤ m) (X b b' a : T.M) :
    gf T (ThetaRatioExponent m) ![b, b', a] X =
      T.ϑ (m • X + b) * T.ϑ (X + m • b' + a) * (T.ϑ (m • X + b'))⁻¹ * (T.ϑ (X + m • b + a))⁻¹ := by
  unfold gf
  rw [thetaRatioExponent_prod m hm]
  simp only [ThetaRatioVectorOne, ThetaRatioVectorTwo, ThetaRatioVectorThree, ThetaRatioVectorFour, intLinearCombination_four]
  simp [natCast_zsmul]

end U

section V

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem normalizedThetaTranslate_eq_div {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) {b : T.M}
    (hb : b ∈ T.TorsionPreimageSubgroup m) (X a : T.M) (ha : T.ϑ (X + a) ≠ 0) :
    T.ϑ (X + m • b + a) ≠ 0 ∧
    NormalizedThetaTranslate T m b X = T.ϑ (m • X + b) *
      (T.c ⟨m • b, hb⟩ * T.χv ⟨m • b, hb⟩ a * T.ϑ (X + a)) / T.ϑ (X + m • b + a) := by
  have e1 := hT.o1 (X + a) ⟨m • b, hb⟩
  rw [chiv_add_eq_mul] at e1
  have e2 : X + m • b + a = X + a + m • b := by abel
  have hne : T.ϑ (X + m • b + a) ≠ 0 := by
    rw [e2]
    show T.ϑ (X + a + ((⟨m • b, hb⟩ : T.Λ) : T.M)) ≠ 0
    rw [e1]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (mul_ne_zero (chiv_ne_zero T _ _)
      (chiv_ne_zero T _ _))) ha
  refine ⟨hne, ?_⟩
  unfold NormalizedThetaTranslate
  have hx : T.χx (m • b) X = T.χv ⟨m • b, hb⟩ X := by
    unfold ThetaVarietyData.χx; rw [dif_pos (show m • b ∈ T.Λ from hb)]
  rw [hx, e2]
  have e3 : T.ϑ (X + a + m • b) = T.c ⟨m • b, hb⟩ * T.χv ⟨m • b, hb⟩ X * T.χv ⟨m • b, hb⟩ a *
      T.ϑ (X + a) := by
    rw [show X + a + m • b = X + a + ((⟨m • b, hb⟩ : T.Λ) : T.M) from rfl, e1]; ring
  rw [e3]
  have h1 := chiv_ne_zero T ⟨m • b, hb⟩ X
  have h2 := chiv_ne_zero T ⟨m • b, hb⟩ a
  have h3 := (T.c ⟨m • b, hb⟩).ne_zero
  field_simp

def ThetaRatioExtraConstant (T : ThetaVarietyData K Ω) (m : ℕ) {b b' : T.M} (hb : b ∈ T.TorsionPreimageSubgroup m) (hb' : b' ∈ T.TorsionPreimageSubgroup m)
    (a : T.M) : Ω :=
  (T.c ⟨m • b, hb⟩ * T.χv ⟨m • b, hb⟩ a) / (T.c ⟨m • b', hb'⟩ * T.χv ⟨m • b', hb'⟩ a)

theorem thetaRatioExtraConstant_ne (T : ThetaVarietyData K Ω) (m : ℕ) {b b' : T.M} (hb : b ∈ T.TorsionPreimageSubgroup m) (hb' : b' ∈ T.TorsionPreimageSubgroup m)
    (a : T.M) : ThetaRatioExtraConstant T m hb hb' a ≠ 0 := by
  unfold ThetaRatioExtraConstant
  exact div_ne_zero (mul_ne_zero (Units.ne_zero _) (chiv_ne_zero T _ _))
    (mul_ne_zero (Units.ne_zero _) (chiv_ne_zero T _ _))

theorem normalizedThetaTranslate_div_eq {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (hm : 2 ≤ m) {b b' : T.M}
    (hb : b ∈ T.TorsionPreimageSubgroup m) (hb' : b' ∈ T.TorsionPreimageSubgroup m) (X a : T.M) (ha : T.ϑ (X + a) ≠ 0)
    (hX : NormalizedThetaTranslate T m b' X ≠ 0) :
    NormalizedThetaTranslate T m b X / NormalizedThetaTranslate T m b' X =
      ThetaRatioExtraConstant T m hb hb' a * gf T (ThetaRatioExponent m) ![b, b', a] X := by
  obtain ⟨hn1, e1⟩ := normalizedThetaTranslate_eq_div hT m hb X a ha
  obtain ⟨hn2, e2⟩ := normalizedThetaTranslate_eq_div hT m hb' X a ha
  have hϑ' : T.ϑ (m • X + b') ≠ 0 := by
    intro h0; apply hX; unfold NormalizedThetaTranslate; rw [h0, zero_div]
  rw [e1, e2, gf_thetaRatioExponent_eq T m hm]
  unfold ThetaRatioExtraConstant
  have h1 := chiv_ne_zero T ⟨m • b, hb⟩ a
  have h2 := chiv_ne_zero T ⟨m • b', hb'⟩ a
  have h3 := (T.c ⟨m • b, hb⟩).ne_zero
  have h4 := (T.c ⟨m • b', hb'⟩).ne_zero
  field_simp

theorem smul_psi {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) (m : ℕ)
    (b X : T.M) : NormalizedThetaTranslate T m (σ • b) (σ • X) ≠ 0 ↔ NormalizedThetaTranslate T m b X ≠ 0 := by
  obtain ⟨_, _, Qσ, _, hϑσ⟩ := hT.o4 σ
  unfold NormalizedThetaTranslate
  have e : m • (σ • X) + σ • b = σ • (m • X + b) := by
    rw [smul_add]
    congr 1
    have := map_nsmul (DistribSMul.toAddMonoidHom T.M σ) m X
    simpa using this.symm
  rw [e, hϑσ]
  constructor
  · intro h0 h1
    apply h0
    rw [div_eq_zero_iff] at h1 ⊢
    rcases h1 with h1 | h1
    · left; rw [h1, map_zero, mul_zero]
    · exact absurd h1 (chix_ne_zero T _ _)
  · intro h0 h1
    apply h0
    rw [div_eq_zero_iff] at h1 ⊢
    rcases h1 with h1 | h1
    · left
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (Units.ne_zero _)
      · exact (map_eq_zero_iff σ σ.injective).1 h2
    · exact absurd h1 (chix_ne_zero T _ _)

theorem normalizedThetaTranslate_div_mem (hS0b : S0b) (hC0 : C0) {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (hm2 : 2 ≤ m) {b b' : T.M}
    (hsb : NormalizedThetaTranslate T m b ∈ T.Sec (k0 K k Ω) (m ^ 2) 0)
    (hsb' : NormalizedThetaTranslate T m b' ∈ T.Sec (k0 K k Ω) (m ^ 2) 0) {X₀ : T.M}
    (hX₀ : T.IsFixedOverSubfield (k0 K k Ω) X₀) (hne : NormalizedThetaTranslate T m b' X₀ ≠ 0) :
    NormalizedThetaTranslate T m b X₀ / NormalizedThetaTranslate T m b' X₀ ∈ k0 K k Ω := by
  obtain ⟨hk0, -, -, -⟩ := hC0 p K k Ω hp hU
  obtain ⟨-, hCL, -, -⟩ := hC0 p K k Ω hp hU
  have hn2 : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow two_ne_zero m)
  have hFx0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun τ _ => smul_zero τ
  have hRg := ((hS0b p K k Ω hp hU h T hT (k0 K k Ω) hk0 (m ^ 2) 0 _ hn2 hFx0 hsb).2.2.2 _ hsb').1
    X₀ hne
  have hfl : T.fl X₀ ≤ k0 K k Ω :=
    PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T (k0 K k Ω) (hCL (k0 K k Ω) hk0).2 hT.o5f hX₀
  have := hRg.1
  rw [sup_eq_left.2 hfl] at this
  simpa [Pi.div_apply] using this

end V

end PadicSections.G.Mv
