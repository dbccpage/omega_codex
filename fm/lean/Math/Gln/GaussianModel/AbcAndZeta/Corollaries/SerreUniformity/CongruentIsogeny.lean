import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Hyperplanes
import Gln.GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Conjugates
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Modular Real
open scoped Matrix.Module MatrixGroups

namespace SerreUniformityTheory

theorem _root_.Modular.IsIsogeny.modularLambda_eq {Y : MatInt} {P R : ℍ} {N : ℕ}
    (hY : IsIsogeny Y P R)
    (cyclic : ∀ l > 1, reduce l Y ≠ 0) (dvd : 4 * Y.det.natAbs ∣ N)
    (self_dual : reduce N Y = reduce N Y.adjugate) : modularLambda P = modularLambda R := by
  obtain ⟨C, hC⟩ : ∃ C, Y - Y.adjugate = (N : ℤ) • C :=
    reduce_eq_zero_iff.1 (by simp [Matrix.map_sub, self_dual])
  have scalar {l : ℕ} (hl : l.Prime) (l_dvd : 2 * l ∣ N) :
      ∃ a ≠ (0 : ZMod l), reduce l Y = a • 1 := by
    obtain ⟨m, rfl⟩ := l_dvd
    have entries : Y 0 0 = Y 1 1 + 2 * l * m * C 0 0 ∧ Y 0 1 = l * m * C 0 1 ∧
        Y 1 0 = l * m * C 1 0 := by
      simp [← Matrix.ext_iff, adjugate_fin_two, -zsmul_eq_mul] at hC
      grind
    have eq : reduce l Y = (Y 1 1 : ZMod l) • 1 := by simp [← Matrix.ext_iff, entries]
    exact ⟨_, fun zero ↦ cyclic l hl.one_lt (by simp [eq, zero]), eq⟩
  have det_eq : Y.det = 1 := by_contra fun ne ↦ by
    obtain ⟨l, hl, l_dvd⟩ := Nat.exists_prime_and_dvd (n := Y.det.natAbs) (by grind [hY.1])
    have := Fact.mk hl
    obtain ⟨a, ha, eq⟩ := scalar hl ((mul_dvd_mul (by norm_num) l_dvd).trans dvd)
    have singular : (reduce l Y).det = 0 := by
      rwa [det_reduce, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    simp [eq, ha] at singular
  have congruent : reduce 2 Y = 1 := by
    obtain ⟨a, ha, eq⟩ := scalar Nat.prime_two (dvd_of_mul_right_dvd dvd)
    rw [eq, (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) a ha, one_smul]
  let γ : SL(2, ℤ) := ⟨Y, det_eq⟩
  rw [← modularLambda_smul (g := γ) congruent, ← moebiusAct_coe, ← hY.2]

namespace SmallImagePoint

open arithmeticModularFunctions

variable {p : ℕ} [Fact p.Prime] {S : SmallImagePoint p} {O : ValuationSubring ℂ} {Y : MatInt}

theorem exists_mul_eq_adjugate {σ R} (hσ : IsGaloisMatrix σ S.P R (1 : MatMod S.badModulus))
    (congruent : IsCongruent O S.badModulus (1, R) (1, S.P)) (hY : IsIsogeny Y S.P R) {m : ℕ}
    (det_eq : Y.det = m) (dvd : m ∣ S.badModulus) : ∃ B : SL(2, ℤ), B * Y = Y.adjugate ∧
      IsCongruent O S.badModulus (reduce _ B * reduce _ Y, S.P) (reduce _ Y, S.P) := by
  let T := moebiusAct Y R
  have hT : IsIsogeny Y R T := ⟨hY.1, rfl⟩
  have conjugate : σ.trans σ (jInvariant S.P) = jInvariant T := by
    obtain ⟨F, hF, F_eq⟩ :=
      exists_apply_eq_moebiusAct arithmeticModularFunctions.jInvariant_mem det_eq dvd
    simpa only [mul_one, F_eq, hY.2, ← hσ.map_jInvariant] using! hσ.map_apply hF 1
  have square : IsIsogenousInDegree (Y.det ^ 2) (jInvariant S.P) (σ.trans σ (jInvariant S.P)) := by
    simpa [↓conjugate, sq] using (hT.mul hY).isIsogenousInDegree
  obtain ⟨B, smul_eq, dual⟩ : ∃ B : SL(2, ℤ), B • T = S.P ∧ B * Y = Y.adjugate := by
    obtain ⟨B, smul_eq⟩ : ∃ B : SL(2, ℤ), B • T = S.P :=
      jInvariant_eq_iff.1 (conjugate.symm.trans (S.isCentral square))
    have back : IsIsogeny (B * Y) R S.P := smul_eq ▸ (isIsogeny_coe B T).mul hT
    obtain dual | dual : B * Y = Y.adjugate ∨ B * Y = -Y.adjugate :=
      (S.nonCM.of_isIsogeny hY).eq_or_eq_neg hY.adjugate back (by simp [det_adjugate])
    · exact ⟨B, smul_eq, dual⟩
    · exact ⟨-B, by simpa, by simp [dual]⟩
  refine ⟨B, dual, fun f hf ↦ ?_⟩
  have first : O.valuation (f (reduce _ Y) T - f (reduce _ Y) R) < 1 := by
    obtain ⟨F, hF, F_eq⟩ := exists_apply_eq_moebiusAct hf det_eq dvd
    simpa only [F_eq, hY.2] using congruent F hF
  have second : O.valuation (f (reduce _ Y) R - f (reduce _ Y) S.P) < 1 := by
    simpa only [one_mul] using congruent _ (comp_mul_right hf _)
  rw [← apply_smul hf _ B T, smul_eq] at first
  simpa only [sub_add_sub_cancel] using O.valuation.map_add_lt first second

variable (unit : O.valuation S.badModulus = 1)
include unit

theorem reduce_mul_eq_of_det_sub_one_eq_zero {B : SL(2, ℤ)}
    (near : IsCongruent O S.badModulus (reduce _ B * reduce _ Y, S.P) (reduce _ Y, S.P))
    (invertible : IsUnit (reduce p Y)) (singular : (reduce p B - 1).det = 0) :
    reduce S.badModulus B * reduce _ Y = reduce _ Y := by
  obtain ⟨a, a_ne, fixed⟩ : ∃ a ≠ 0, reduce p B *ᵥ a = a := by
    simpa only [sub_mulVec, one_mulVec, sub_eq_zero] using exists_mulVec_eq_zero_iff.2 singular
  have smul_ne {k : ℕ} (pos : 0 < k) (lt : k < 5) : k • a ≠ 0 := by
    simpa [← Nat.cast_smul_eq_nsmul (ZMod p), a_ne, ZMod.natCast_eq_zero_iff]
      using Nat.not_dvd_of_pos_of_lt pos (lt.trans_le S.five_le)
  have double : 2 • a ≠ 0 := smul_ne two_pos (by norm_num)
  have distinct : ¬(a = 2 • a ∨ a = -(2 • a)) := by grind [smul_ne three_pos (by norm_num)]
  obtain one | neg := levelStructure_rigidity (S.valuation_six_mul_badModulus unit)
    (S.jInvariant_mem unit) near S.dvd_badModulus invertible a_ne double distinct
    fixed (by rw [mulVec_smul, fixed])
  · exact one
  have neg_one : reduce p B = -1 := invertible.mul_right_cancel <| by
    simpa only [map_mul, map_neg, mapMatrix_reduce, neg_one_mul] using
      congr((ZMod.castHom S.dvd_badModulus (ZMod p)).mapMatrix $neg)
  exact absurd (by simpa [neg_one, neg_mulVec, neg_eq_iff_add_eq_zero, two_smul] using fixed) double

theorem IsCongruentIsogeny.exists_mem_eigenvalueRatioSpace {Q X R}
    (image : S.IsCongruentIsogeny Q O X R) (det_eq : X.det = 1) (hQ : S.HasSmallIsogeny Q)
    (ne : modularLambda S.P ≠ modularLambda R) (prime : (reduce p (S.isogenyGenerator Q)).det ≠ 0)
    {v : Fin 2 → GaloisField p 2} (hv : v ≠ 0)
    (keeps : reduce p X * (reduce p (S.isogenyGenerator Q)).adjugate ∈ lineTransporter p v v) :
    ∃ ζ ≠ 1, ζ ^ 12 = 1 ∧
      reduce p X * (reduce p (S.isogenyGenerator Q)).adjugate ∈ eigenvalueRatioSpace p v ζ := by
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g = X := ⟨⟨X, det_eq⟩, rfl⟩
  obtain ⟨σ, carries⟩ : ∃ σ, IsGaloisMatrix σ S.P R (1 : MatMod S.badModulus) := by
    obtain ⟨σ, hσ⟩ := image.exists_isGaloisMatrix
    exact ⟨σ.symm, by simpa only [mul_nonsing_inv _ hσ.isUnit_det, ← moebiusAct_coe,
      image.isIsogeny.2] using hσ.symm.smul g⟩
  rw [adjugate_reduce, ← reduce_mul] at keeps ⊢
  set Z := S.isogenyGenerator Q
  set Y : MatInt := g * Z.adjugate
  have hY : IsIsogeny Y S.P R := image.isIsogeny.mul hQ.1.adjugate
  have det_Y : Y.det = S.isogenyDegree Q := by simp [Y, Z, det_adjugate, hQ.1.coe_isogenyDegree]
  have invertible : IsUnit (reduce p Y) := by
    simpa [isUnit_iff_isUnit_det, det_reduce, Y, det_adjugate] using prime
  have cyclic (l) (hl : 1 < l) : reduce l Y ≠ 0 := by
    rw [reduce_mul, Ne, (isUnit_reduce l g).mul_right_eq_zero, ← adjugate_reduce]
    exact fun zero : (reduce l Z).adjugate = 0 ↦ (S.generatesIsogenies Q).reduce_ne_zero hQ.1 hl
      (by simpa [adjugate_adjugate_fin_two] using congr(adjugate $zero))
  obtain ⟨B, dual : B * Y = Y.adjugate, near⟩ := exists_mul_eq_adjugate carries image.isCongruent hY
    det_Y (dvd_of_mul_left_dvd hQ.dvd_badModulus)
  have order : reduce p B ^ 12 = 1 := near.reduce_pow_twelve_eq_one
    (S.valuation_six_mul_badModulus unit) (S.jInvariant_mem unit) S.dvd_badModulus invertible
  let u := reduce p Y • v
  have hu : u ≠ 0 := invertible.smul_eq_zero.not.2 hv
  obtain ⟨ζ, ratio : _ = (1 + ζ) • u⟩ := exists_mem_eigenvalueRatioSpace_of_ne_zero keeps hu
  have adjugate_eq (A : MatMod p) : A.adjugate = A.trace • 1 - A := by
    simp [← Matrix.ext_iff, adjugate_fin_two, trace_fin_two]
  have eigen : reduce p B • u = ζ • u :=
    calc _ = (reduce p Y).adjugate • v := by rw [← mul_smul, ← reduce_mul, dual, adjugate_reduce]
      _ = (1 + ζ) • u - u := by rw [adjugate_eq, sub_smul, smul_one_smul, ratio]
      _ = ζ • u := by simp [add_smul]
  refine ⟨ζ, ?_, smul_left_injective _ hu (by simp [← pow_smul_eq eigen, order]), ratio⟩
  rintro rfl
  have singular : (reduce p B - 1).det = 0 :=
    det_eq_zero_of_smul_eq_zero hu (by simp [sub_smul, eigen])
  have self_dual : reduce S.badModulus Y = reduce _ Y.adjugate := by
    rw [← dual, reduce_mul _ Y, reduce_mul_eq_of_det_sub_one_eq_zero unit near invertible singular]
  exact ne (hY.modularLambda_eq cyclic (by simpa [det_Y] using hQ.dvd_badModulus) self_dual)

end SmallImagePoint

end SerreUniformityTheory
