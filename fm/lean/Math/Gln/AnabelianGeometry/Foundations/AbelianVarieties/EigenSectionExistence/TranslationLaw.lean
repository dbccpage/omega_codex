import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.Statements

noncomputable section

open Classical

namespace PadicSections.G.BicharacterTranslation

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.CharacterUnitNsmul PadicSections.G.CharacterMembership PadicSections.G.EigenSymmetricSections

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem χx_add_left (T : ThetaVarietyData K Ω) {y y' : T.M} (hy : y ∈ T.Λ) (hy' : y' ∈ T.Λ) (X : T.M) :
    T.χx (y + y') X = T.χx y X * T.χx y' X := by
  rw [χx_mem T (T.Λ.add_mem hy hy'), χx_mem T hy, χx_mem T hy']
  have e : (⟨y + y', T.Λ.add_mem hy hy'⟩ : T.Λ) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
  simp only [chU]; rw [e, map_add, AddMonoidHom.add_apply, toMul_add, Units.val_mul]

theorem χx_nsmul_left (T : ThetaVarietyData K Ω) {y : T.M} (hy : y ∈ T.Λ) (n : ℕ) (X : T.M) :
    T.χx (n • y) X = T.χx y X ^ n := by
  rw [χx_mem T (T.Λ.nsmul_mem hy n), χx_mem T hy]
  have e : (⟨n • y, T.Λ.nsmul_mem hy n⟩ : T.Λ) = n • ⟨y, hy⟩ := rfl
  rw [e, characterUnit_nsmul_left, Units.val_pow_eq_pow_val]

theorem χx_nsmul_right (T : ThetaVarietyData K Ω) {y : T.M} (hy : y ∈ T.Λ) (n : ℕ) (X : T.M) :
    T.χx y (n • X) = T.χx y X ^ n := by
  rw [χx_mem T hy, χx_mem T hy, characterUnit_nsmul_right, Units.val_pow_eq_pow_val]

theorem thetaMultiplier_ne_zero₂ (T : ThetaVarietyData K Ω) (y : T.M) : T.cx y ≠ 0 := by
  unfold ThetaVarietyData.cx; split_ifs <;> simp

section
variable {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
variable {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
include hT

theorem χx_symm {y y' : T.M} (hy : y ∈ T.Λ) (hy' : y' ∈ T.Λ) : T.χx y y' = T.χx y' y := by
  rw [χx_mem T hy, χx_mem T hy']
  simp only [chU]
  have := (hT.o2 ⟨y, hy⟩ ⟨y', hy'⟩).1
  simp only at this
  rw [this]

theorem thetaMultiplier_sq {y : T.M} (hy : y ∈ T.Λ) : T.cx y ^ 2 = T.χx y y := by
  rw [thetaMultiplier_of_mem_lattice T hy, χx_mem T hy, ← Units.val_pow_eq_pow_val, c_sq hT]

end

def SatisfiesTranslationLaw (T : ThetaVarietyData K Ω) (ν : ℕ) (f : T.M → Ω) : Prop :=
  ∀ X, ∀ y ∈ T.Λ, f (X + y) = T.cx y ^ ν * T.χx y (ν • X) * f X

def NormalisedTranslation (T : ThetaVarietyData K Ω) (ν : ℕ) (w : T.M) (qw : Ω) : Module.End Ω (T.M → Ω) where
  toFun f X := f (X + w) / (T.χx (ν • w) X * qw ^ ν)
  map_add' f g := by funext X; simp [add_div]
  map_smul' a f := by funext X; simp [mul_div_assoc]

theorem Tw_apply (T : ThetaVarietyData K Ω) (ν : ℕ) (w : T.M) (qw : Ω) (f : T.M → Ω) (X : T.M) :
    NormalisedTranslation T ν w qw f X = f (X + w) / (T.χx (ν • w) X * qw ^ ν) := rfl

theorem Tw_comm (T : ThetaVarietyData K Ω) (ν : ℕ) {A B : T.M} (hA : ν • A ∈ T.Λ) (hB : ν • B ∈ T.Λ)
    (hee : T.χx (ν • A) B = T.χx (ν • B) A) (qA qB : Ω) (f : T.M → Ω) :
    NormalisedTranslation T ν A qA (NormalisedTranslation T ν B qB f) = NormalisedTranslation T ν B qB (NormalisedTranslation T ν A qA f) := by
  funext X
  simp only [Tw_apply]
  rw [χx_add_right T hB, χx_add_right T hA, hee, add_right_comm X A B, div_div, div_div]
  ring_nf

section
variable {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
variable {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
include hT

theorem satisfiesTranslationLaw_normalisedTranslation (ν : ℕ) {w : T.M} (hw : ν • w ∈ T.Λ) (qw : Ω) {f : T.M → Ω} (hf : SatisfiesTranslationLaw T ν f) :
    SatisfiesTranslationLaw T ν (NormalisedTranslation T ν w qw f) := by
  intro X y hy
  simp only [Tw_apply]
  rw [add_right_comm, hf (X + w) y hy, χx_add_right T hw, smul_add, χx_add_right T hy,
    χx_symm hT hy hw]
  have h1 := χx_ne T (ν • w) y
  field_simp

end

def kp (χ : Ω) : ℕ → Ω
  | 0 => 1
  | j + 1 => kp χ j * χ ^ j

theorem kp_sq_mul_pow (χ : Ω) (j : ℕ) : kp χ j ^ 2 * χ ^ j = χ ^ (j ^ 2) := by
  induction j with
  | zero => simp [kp]
  | succ j ih =>
    simp only [kp]
    calc (kp χ j * χ ^ j) ^ 2 * χ ^ (j + 1) = (kp χ j ^ 2 * χ ^ j) * χ ^ (2 * j + 1) := by ring
      _ = χ ^ ((j + 1) ^ 2) := by rw [ih, ← pow_add]; congr 1; ring

theorem Tw_pow (T : ThetaVarietyData K Ω) (ν : ℕ) {w : T.M} (hw : ν • w ∈ T.Λ) (qw : Ω) (f : T.M → Ω)
    (j : ℕ) (X : T.M) :
    (NormalisedTranslation T ν w qw ^ j) f X =
      f (X + j • w) / (T.χx (ν • w) X ^ j * kp (T.χx (ν • w) w) j * qw ^ (ν * j)) := by
  induction j generalizing X with
  | zero => simp [kp]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, Tw_apply, ih (X + w), χx_add_right T hw, succ_nsmul,
      ← add_assoc, add_right_comm X w, kp]
    rw [div_div]
    congr 1
    ring

end PadicSections.G.BicharacterTranslation
