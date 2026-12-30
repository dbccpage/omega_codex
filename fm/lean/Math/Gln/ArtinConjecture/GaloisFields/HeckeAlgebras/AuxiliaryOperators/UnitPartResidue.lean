import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.BlockDeterminant
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.ConvolutionOperator
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPlaceOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D : Datum B}

def integerInclusion (y : 𝓞 D.F) : 𝓞 D.K := RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom y

theorem toCompletion_eq (w : RamanujanSelberg.Pl D.K) (y : 𝓞 D.F) :
    baseToCompletion (D := D) w (y : D.F) = algebraMap D.K (w.adicCompletion D.K) (algebraMap (𝓞 D.K) D.K (integerInclusion y)) := rfl

theorem valuation_toKw_le (w : RamanujanSelberg.Pl D.K) (y : 𝓞 D.F) : Valued.v (baseToCompletion (D := D) w (y : D.F)) ≤ 1 := by
  rw [toCompletion_eq, HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact HeightOneSpectrum.valuation_le_one _ _

theorem valuation_toKw_lt {w : RamanujanSelberg.Pl D.K} {j : Fin D.r} {n : ℕ} (hw : PlaceLiesAbove w (D.q j n)) (y : 𝓞 D.F) :
    Valued.v (baseToCompletion (D := D) w (y : D.F)) < 1 ↔ y ∈ (D.q j n).asIdeal := by
  rw [toCompletion_eq, HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_lt_one_iff_mem]
  obtain ⟨P, -, hPK, hPF⟩ := hw
  have hy : algebraMap (𝓞 D.K) Zb (integerInclusion y) = algebraMap (𝓞 D.F) Zb y := RingOfIntegers.ext rfl
  rw [← hPK, ← hPF]
  simp only [Ideal.under, Ideal.mem_comap, hy]

theorem toKw_map_sub (w : RamanujanSelberg.Pl D.K) (y y' : 𝓞 D.F) :
    baseToCompletion (D := D) w ((y - y' : 𝓞 D.F) : D.F) = baseToCompletion (D := D) w (y : D.F) - baseToCompletion (D := D) w (y' : D.F) := by
  unfold baseToCompletion; push_cast; rw [map_sub, map_sub]

theorem toCompletion_mul₂ (w : RamanujanSelberg.Pl D.K) (y y' : 𝓞 D.F) :
    baseToCompletion (D := D) w ((y * y' : 𝓞 D.F) : D.F) = baseToCompletion (D := D) w (y : D.F) * baseToCompletion (D := D) w (y' : D.F) := by
  unfold baseToCompletion; push_cast; rw [map_mul, map_mul]

theorem toKw_map_one (w : RamanujanSelberg.Pl D.K) : baseToCompletion (D := D) w ((1 : 𝓞 D.F) : D.F) = 1 := by
  unfold baseToCompletion; push_cast; rw [map_one, map_one]

theorem resU {w : RamanujanSelberg.Pl D.K} {j : Fin D.r} {n : ℕ} (hw : PlaceLiesAbove w (D.q j n)) {y y' : 𝓞 D.F}
    (h : Valued.v (baseToCompletion (D := D) w (y : D.F) - baseToCompletion (D := D) w (y' : D.F)) < 1) :
    Ideal.Quotient.mk (D.q j n).asIdeal y = Ideal.Quotient.mk (D.q j n).asIdeal y' := by
  rw [Ideal.Quotient.eq, ← valuation_toKw_lt hw, toKw_map_sub]; exact h

theorem v_sub_lt {L : Type} [Field L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {a b c : L}
    (h1 : v (a - b) < 1) (h2 : v (b - c) < 1) : v (a - c) < 1 := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem v_eq_of_sub_lt {L : Type} [Field L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {a b : L}
    (hb : v b = 1) (h : v (a - b) < 1) : v a = 1 := by
  have e : a = b + (a - b) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left v (by rw [hb]; exact h), hb]

theorem unit_of_v {w : RamanujanSelberg.Pl D.K} {j : Fin D.r} {n : ℕ} (hw : PlaceLiesAbove w (D.q j n)) {y : 𝓞 D.F}
    (hy : Valued.v (baseToCompletion (D := D) w (y : D.F)) = 1) :
    ∃ r : (𝓞 D.F ⧸ (D.q j n).asIdeal)ˣ, (r : 𝓞 D.F ⧸ (D.q j n).asIdeal) = Ideal.Quotient.mk _ y := by
  have : (D.q j n).asIdeal.IsMaximal := (D.q j n).isMaximal
  letI := Ideal.Quotient.field (D.q j n).asIdeal
  have hne : Ideal.Quotient.mk (D.q j n).asIdeal y ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← valuation_toKw_lt hw, hy]; exact lt_irrefl _
  exact ⟨(isUnit_iff_ne_zero.2 hne).unit, rfl⟩

theorem residueChoice_logD_eq {w : RamanujanSelberg.Pl D.K} {j : Fin D.r} {n : ℕ} (hw : PlaceLiesAbove w (D.q j n)) {X : w.adicCompletion D.K}
    (hX : Valued.v X = 1) {y : 𝓞 D.F} (hy : Valued.v (X - baseToCompletion (D := D) w (y : D.F)) < 1) :
    ((Classical.epsilon fun r : (𝓞 D.F ⧸ (D.q j n).asIdeal)ˣ => ∃ y' : 𝓞 D.F,
        Ideal.Quotient.mk _ y' = (r : 𝓞 D.F ⧸ (D.q j n).asIdeal) ∧ Valued.v (X - baseToCompletion (D := D) w (y' : D.F)) < 1 :
        (𝓞 D.F ⧸ (D.q j n).asIdeal)ˣ) : 𝓞 D.F ⧸ (D.q j n).asIdeal) = Ideal.Quotient.mk _ y := by
  have hv : Valued.v (baseToCompletion (D := D) w (y : D.F)) = 1 := by
    have := v_eq_of_sub_lt Valued.v (a := baseToCompletion (D := D) w (y : D.F)) hX (by
      rw [← Valuation.map_neg, neg_sub]; exact hy)
    exact this
  obtain ⟨r0, hr0⟩ := unit_of_v hw hv
  have ex : ∃ r : (𝓞 D.F ⧸ (D.q j n).asIdeal)ˣ, ∃ y' : 𝓞 D.F,
      Ideal.Quotient.mk _ y' = (r : 𝓞 D.F ⧸ (D.q j n).asIdeal) ∧ Valued.v (X - baseToCompletion (D := D) w (y' : D.F)) < 1 :=
    ⟨r0, y, hr0.symm, hy⟩
  obtain ⟨y', h1, h2⟩ := Classical.epsilon_spec ex
  rw [← h1]
  refine resU hw (v_sub_lt Valued.v (b := X) ?_ hy)
  rw [← Valuation.map_neg, neg_sub]; exact h2

theorem v_pow_lt {L : Type} [Field L] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ϖ : L}
    (hϖ : v ϖ < 1) {z : ℤ} (hz : 0 < z) : v (ϖ ^ z) < 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
  rw [zpow_natCast, map_pow]
  have hk : k ≠ 0 := by rintro rfl; exact lt_irrefl _ hz
  exact pow_lt_one₀ zero_le hϖ hk

theorem residueChoice_logU2_eq {w : RamanujanSelberg.Pl D.K} {j : Fin D.r} {n : ℕ} (hw : PlaceLiesAbove w (D.q j n))
    (hE : ∀ e e' : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K,
      (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) →
      (∀ x : D.F, e' (algebraMap D.F _ x) = baseToCompletion (D := D) w x) →
      Valued.v (e (D.unif j n)) < 1 ∧ e (D.unif j n) = e' (D.unif j n))
    (e0 : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K) (he0 : ∀ x : D.F, e0 (algebraMap D.F _ x) = baseToCompletion (D := D) w x)
    {X E : w.adicCompletion D.K} (m : ℕ) (hX : X = e0 (D.unif j n) ^ m * E) (hE1 : Valued.v E = 1)
    {y : 𝓞 D.F} (hy : Valued.v (E - baseToCompletion (D := D) w (y : D.F)) < 1) :
    ((Classical.epsilon fun r : (𝓞 D.F ⧸ (D.q j n).asIdeal)ˣ =>
        ∃ (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K) (a : ℤ) (y' : 𝓞 D.F),
        (∀ z : D.F, e (algebraMap D.F _ z) = baseToCompletion (D := D) w z) ∧
        Ideal.Quotient.mk _ y' = (r : 𝓞 D.F ⧸ (D.q j n).asIdeal) ∧
        Valued.v (X * (e (D.unif j n)) ^ (-a) - baseToCompletion (D := D) w (y' : D.F)) < 1 :
        (𝓞 D.F ⧸ (D.q j n).asIdeal)ˣ) : 𝓞 D.F ⧸ (D.q j n).asIdeal) = Ideal.Quotient.mk _ y := by
  set ϖ := e0 (D.unif j n) with hϖdef
  have hϖ1 : Valued.v ϖ < 1 := (hE e0 e0 he0 he0).1
  have hϖ0 : ϖ ≠ 0 := by
    rw [hϖdef, Ne, map_eq_zero_iff e0 e0.injective]
    intro h0; have := D.hunif j n; rw [h0, Valuation.map_zero] at this; exact WithZero.zero_ne_coe this
  have hv : Valued.v (baseToCompletion (D := D) w (y : D.F)) = 1 :=
    v_eq_of_sub_lt Valued.v hE1 (by rw [← Valuation.map_neg, neg_sub]; exact hy)
  obtain ⟨r0, hr0⟩ := unit_of_v hw hv
  have hXE : ∀ a : ℤ, X * ϖ ^ (-a) = E * ϖ ^ ((m : ℤ) - a) := fun a => by
    rw [hX, sub_eq_add_neg, zpow_add₀ hϖ0, zpow_natCast]; ring
  have ex : ∃ r : (𝓞 D.F ⧸ (D.q j n).asIdeal)ˣ,
      ∃ (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K) (a : ℤ) (y' : 𝓞 D.F),
        (∀ z : D.F, e (algebraMap D.F _ z) = baseToCompletion (D := D) w z) ∧
        Ideal.Quotient.mk _ y' = (r : 𝓞 D.F ⧸ (D.q j n).asIdeal) ∧
        Valued.v (X * (e (D.unif j n)) ^ (-a) - baseToCompletion (D := D) w (y' : D.F)) < 1 :=
    ⟨r0, e0, m, y, he0, hr0.symm, by rw [← hϖdef, hXE, sub_self, zpow_zero, mul_one]; exact hy⟩
  obtain ⟨e', a', y', he', h1, h2⟩ := Classical.epsilon_spec ex
  rw [← (hE e0 e' he0 he').2, ← hϖdef, hXE] at h2
  have hy'1 : Valued.v (baseToCompletion (D := D) w (y' : D.F)) ≤ 1 := valuation_toKw_le w y'
  have hz : (m : ℤ) - a' = 0 := by
    rcases lt_trichotomy ((m : ℤ) - a') 0 with hz | hz | hz
    · exfalso
      have hle : Valued.v (E * ϖ ^ ((m : ℤ) - a')) ≤ 1 := by
        have e : E * ϖ ^ ((m : ℤ) - a') = (E * ϖ ^ ((m : ℤ) - a') - baseToCompletion (D := D) w (y' : D.F)) + baseToCompletion (D := D) w (y' : D.F) := by ring
        rw [e]; exact le_trans (Valuation.map_add _ _ _) (max_le h2.le hy'1)
      have e2 : E = E * ϖ ^ ((m : ℤ) - a') * ϖ ^ (-((m : ℤ) - a')) := by
        rw [mul_assoc, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, mul_one]
      have : Valued.v E < 1 := by
        rw [e2]; exact v_mul_lt' Valued.v hle (v_pow_lt Valued.v hϖ1 (by omega))
      rw [hE1] at this; exact lt_irrefl _ this
    · exact hz
    · exfalso
      have hs : Valued.v (E * ϖ ^ ((m : ℤ) - a')) < 1 := v_mul_lt' Valued.v hE1.le (v_pow_lt Valued.v hϖ1 hz)
      have : Valued.v (baseToCompletion (D := D) w (y' : D.F)) < 1 := by
        have e : baseToCompletion (D := D) w (y' : D.F) = E * ϖ ^ ((m : ℤ) - a') - (E * ϖ ^ ((m : ℤ) - a') - baseToCompletion (D := D) w (y' : D.F)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs h2)
      rw [valuation_toKw_lt hw, ← Ideal.Quotient.eq_zero_iff_mem, h1] at this
      exact Units.ne_zero _ this
  rw [hz, zpow_zero, mul_one] at h2
  rw [← h1]
  refine resU hw (v_sub_lt Valued.v (b := E) ?_ hy)
  rw [← Valuation.map_neg, neg_sub]; exact h2

end ArtinGaloisProofs.AuxiliaryPlaceOperator
