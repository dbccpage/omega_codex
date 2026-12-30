import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Basic

namespace PadicSections.G.WeilPairingAlternating

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Stability₂ PadicSections.G.HomClosureProperties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem nsmul_mem_hom {T T' : ThetaVarietyData K Ω} (h2 : IsStableUnderAutomorphismsAndReductions k T') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T') :
    ∀ n : ℕ, n • u ∈ Hom k T T'
  | 0 => by
      have h := add_mem_thetaHom h2 hu (hm_neg h2 hu)
      rw [add_neg_cancel] at h
      rw [zero_nsmul]; exact h
  | n + 1 => by
      rw [succ_nsmul]
      exact add_mem_thetaHom h2 (nsmul_mem_hom h2 hu n) hu

theorem sub_mem_hom₂ {T T' : ThetaVarietyData K Ω} (h2 : IsStableUnderAutomorphismsAndReductions k T') {u w : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T')
    (hw : w ∈ Hom k T T') : u - w ∈ Hom k T T' := by
  rw [sub_eq_add_neg]; exact add_mem_thetaHom h2 hu (hm_neg h2 hw)

theorem mem_tn_of_nsmul_cl_eq_zero {T : ThetaVarietyData K Ω} (m : ℕ) (A : T.M) (h : m • cl T A = 0) : A ∈ T.TorsionPreimageSubgroup m := by
  show m • A ∈ T.Λ
  have h' : cl T (m • A) = 0 := by rw [← h]; rfl
  exact (QuotientAddGroup.eq_zero_iff _).1 h'

theorem nsmul_class_eq_zero_of_mem_torsion {T : ThetaVarietyData K Ω} (m : ℕ) (A : T.M) (h : A ∈ T.TorsionPreimageSubgroup m) : m • cl T A = 0 := by
  have h' : cl T (m • A) = 0 := (QuotientAddGroup.eq_zero_iff _).2 h
  rw [← h']; rfl

theorem mem_torsion_of_map_class_eq {T T' : ThetaVarietyData K Ω} (m : ℕ) (f : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (A : T.M) (A' : T'.M)
    (hA : A ∈ T.TorsionPreimageSubgroup m) (hf : f (cl T A) = cl T' A') : A' ∈ T'.TorsionPreimageSubgroup m := by
  apply mem_tn_of_nsmul_cl_eq_zero
  rw [← hf, ← map_nsmul, nsmul_class_eq_zero_of_mem_torsion m A hA, map_zero]

theorem eq_of_mul_eq_one_of_mul_eq_one₃ {x y z : Ω} (h1 : x * y = 1) (h2 : z * y = 1) : x = z :=
  mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)

section ee
variable {T : ThetaVarietyData K Ω} {n : ℕ}
  (h1 : ∀ A A' B, A ∈ T.TorsionPreimageSubgroup n → A' ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n →
      T.ee n (A + A') B = T.ee n A B * T.ee n A' B ∧ T.ee n B (A + A') = T.ee n B A * T.ee n B A')
  (h2 : ∀ A B, A ∈ T.TorsionPreimageSubgroup n → B ∈ T.Λ → T.ee n A B = 1 ∧ T.ee n B A = 1)
  (h4 : ∀ A ∈ T.TorsionPreimageSubgroup n, T.ee n A A = 1)
include h1 h2

theorem weilPairing_nsmul_left₂ (A B : T.M) (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n) (r : ℕ) :
    T.ee n (r • A) B = T.ee n A B ^ r := by
  induction r with
  | zero => rw [zero_nsmul, pow_zero]; exact (h2 B 0 hB T.Λ.zero_mem).2
  | succ r ih =>
      rw [succ_nsmul, (h1 (r • A) A B ((T.TorsionPreimageSubgroup n).nsmul_mem hA r) hA hB).1, ih, pow_succ]

theorem weilPairing_neg_left_mul (A B : T.M) (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n) :
    T.ee n (-A) B * T.ee n A B = 1 := by
  rw [← (h1 (-A) A B ((T.TorsionPreimageSubgroup n).neg_mem hA) hA hB).1, neg_add_cancel]
  exact (h2 B 0 hB T.Λ.zero_mem).2

include h4 in
theorem weilPairing_mul_swap_eq_one₂ (A B : T.M) (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n) :
    T.ee n A B * T.ee n B A = 1 := by
  have hAB := (T.TorsionPreimageSubgroup n).add_mem hA hB
  have h := h4 (A + B) hAB
  rw [(h1 A B (A + B) hA hB hAB).1, (h1 A B A hA hB hA).2, (h1 A B B hA hB hB).2, h4 A hA,
    h4 B hB, one_mul, mul_one] at h
  exact h

end ee

end PadicSections.G.WeilPairingAlternating
