import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.CharacterUnit
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section

open Classical

namespace PadicSections.G.CharacterMembership

open PadicSections.G.ThetaVarieties PadicSections.G.CharacterUnitNsmul

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem thetaMultiplier_of_mem_lattice (T : ThetaVarietyData K Ω) {y : T.M} (hy : y ∈ T.Λ) : T.cx y = ((T.c ⟨y, hy⟩ : Ωˣ) : Ω) := by
  unfold ThetaVarietyData.cx; rw [dif_pos hy]

theorem χx_mem (T : ThetaVarietyData K Ω) {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    T.χx y X = ((chU T ⟨y, hy⟩ X : Ωˣ) : Ω) := by
  unfold ThetaVarietyData.χx; rw [dif_pos hy]; rfl

section
variable {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
include hT

theorem cx_nsmul_eq_pow_sq (a : ℕ) (y : T.M) (hy : y ∈ T.Λ) : T.cx (a • y) = T.cx y ^ (a ^ 2) := by
  rw [thetaMultiplier_of_mem_lattice T (T.Λ.nsmul_mem hy a), thetaMultiplier_of_mem_lattice T hy]
  have e : T.c ⟨a • y, T.Λ.nsmul_mem hy a⟩ = T.c (a • ⟨y, hy⟩) := rfl
  rw [e, c_nsmul hT, Units.val_pow_eq_pow_val]

theorem isNormalisingRoot_smul_add (hp : p.Prime) (a : ℕ) (X b : T.M) (q q' : Ω) (hX : ZarhinThetaJacobians.IsNormalisingRoot p T X q)
    (hb : ZarhinThetaJacobians.IsNormalisingRoot p T b q') (hab : a • b ∈ T.Λ) :
    ZarhinThetaJacobians.IsNormalisingRoot p T (a • X + b) (q ^ (a ^ 2) * q' * T.χx (a • b) X) := by
  obtain ⟨n, hpn, hnX, hq⟩ := hX
  obtain ⟨n', hpn', hnb, hq'⟩ := hb
  let Y1 : T.Λ := ⟨n • X, hnX⟩
  let Y2 : T.Λ := ⟨n' • b, hnb⟩
  let Z : T.Λ := ⟨a • b, hab⟩
  have e : (n * n') • (a • X + b) = (((a * n') • Y1 + n • Y2 : T.Λ) : T.M) := by
    show _ = (a * n') • (n • X) + n • (n' • b)
    rw [smul_add, smul_smul, smul_smul, smul_smul, show n * n' * a = a * n' * n by ring]
  have hmem : (n * n') • (a • X + b) ∈ T.Λ := e ▸ ((a * n') • Y1 + n • Y2 : T.Λ).2
  refine ⟨n * n', fun hd => (hp.dvd_mul.mp hd).elim hpn hpn', hmem, ?_⟩
  rw [thetaMultiplier_of_mem_lattice T hmem]
  have eS : (⟨(n * n') • (a • X + b), hmem⟩ : T.Λ) = (a * n') • Y1 + n • Y2 := Subtype.ext e
  rw [eS, (hT.o2 _ _).2, c_nsmul hT, c_nsmul hT]
  have e4 : Additive.toMul (T.χ ((a * n') • Y1) (((n • Y2 : T.Λ)) : T.M)) = chU T Y1 Y2 ^ (a * n' * n) := by
    show chU T ((a * n') • Y1) (n • (Y2 : T.M)) = _
    rw [characterUnit_nsmul_left, characterUnit_nsmul_right, ← pow_mul]
    congr 1; ring
  rw [e4]
  rw [thetaMultiplier_of_mem_lattice T hnX] at hq
  rw [thetaMultiplier_of_mem_lattice T hnb] at hq'
  have hch : chU T Z X ^ ((n * n') ^ 2) = chU T Y1 Y2 ^ (a * n' * n) := by
    rw [← characterUnit_nsmul_right]
    have e2 : ((n * n') ^ 2) • X = (n * n' ^ 2) • (Y1 : T.M) := by
      show _ = (n * n' ^ 2) • (n • X)
      rw [smul_smul]; congr 1; ring
    rw [e2, characterUnit_nsmul_right]
    have hs : chU T Z (Y1 : T.M) = chU T Y1 (Z : T.M) := by
      simp only [chU]; rw [(hT.o2 Z Y1).1]
    rw [hs, ← characterUnit_nsmul_right]
    have e3 : (n * n' ^ 2) • (Z : T.M) = (a * n * n') • (Y2 : T.M) := by
      show (n * n' ^ 2) • (a • b) = (a * n * n') • (n' • b)
      rw [smul_smul, smul_smul]; congr 1; ring
    rw [e3, characterUnit_nsmul_right]
    congr 1; ring
  rw [χx_mem T hab]
  have hch' := congrArg (fun u : Ωˣ => (u : Ω)) hch
  simp only [Units.val_pow_eq_pow_val] at hch'
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  rw [mul_pow, mul_pow, hch']
  have h1 : (q ^ (a ^ 2)) ^ ((n * n') ^ 2) = ((T.c Y1 : Ωˣ) : Ω) ^ ((a * n') ^ 2) := by
    rw [← pow_mul, show a ^ 2 * (n * n') ^ 2 = n ^ 2 * (a * n') ^ 2 by ring, pow_mul, hq]
  have h2 : q' ^ ((n * n') ^ 2) = ((T.c Y2 : Ωˣ) : Ω) ^ (n ^ 2) := by
    rw [show (n * n') ^ 2 = n' ^ 2 * n ^ 2 by ring, pow_mul, hq']
  rw [h1, h2]

end

end PadicSections.G.CharacterMembership
