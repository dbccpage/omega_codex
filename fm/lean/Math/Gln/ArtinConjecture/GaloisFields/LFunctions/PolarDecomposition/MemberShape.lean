import Gln.ArtinConjecture.GaloisFields.LFunctions.PolarDecomposition.Uniqueness
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourPairFactorBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

theorem member_pair_zero_close (hW : W.Ax c) (hS : ArtinGalois.A6.Symm) (hst : ∀ π : B.Form, B.star (B.star π) = π)
    {M : Set B.Form} {ξ₁ : KindPoint B} (hξ : OnC W c i M ξ₁) (h5ϑ : W.𝓛 i ^ (-5 : ℝ) ≤ c.ϑ) (hϑ : 0 ≤ c.ϑ) (k : Fin 4) :
    (∃ b, (kindPointMembers ξ₁).map (mp (!hs k) k) = [b] ∧ ‖W.DD b.1 b.1 0‖ ≤ rho W ξ₁.1) ∨
    ∃ b b', (kindPointMembers ξ₁).map (mp (!hs k) k) = [b, b'] ∧ b.1 ≠ b'.1 ∧
      (W.DD b.1 b'.1 (b'.2 - b.2) = 0 ∨ W.DD b'.1 b.1 (b.2 - b'.2) = 0) ∧ |(b'.2 - b.2).re| ≤ rho W ξ₁.1 := by
  obtain ⟨κ, s⟩ := ξ₁
  obtain ⟨hK, -⟩ := hξ
  cases κ with
  | inl π =>
    left
    refine ⟨_, rfl, le_of_eq ?_⟩
    have e := (hS B c W hW.a4 π π hK.1 hK.1 0 (by simp [hϑ])).2
    simp only [rho, TowerWithFamilies.Res]
    fin_cases k <;> simp [mp, hs, e]
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    obtain ⟨hc, -⟩ := hK
    have hz0 := re_nonpos_of_couple W c i hW hc
    obtain ⟨hne, hp, hp', h0, hzr, -⟩ := hc
    have hzϑ : -c.ϑ ≤ z.re := by linarith
    have S := hS B c W hW.a4 π π' hp.1 hp'.1 z hzϑ
    have S' := hS B c W hW.a4 π' π hp'.1 hp.1 z hzϑ
    have S2 := hS B c W hW.a4 π π' hp.1 hp'.1 (conj z) (by simpa using hzϑ)
    right
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · fin_cases k <;> simp only [mp, hs, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] <;>
        first
        | exact hne
        | (intro h; apply hne; rw [← hst π, h, hst])
    · fin_cases k <;> simp only [mp, hs, tf, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]
      · right; rw [sub_sub_cancel, S'.2, h0]
      · left; rw [show -(s - z) - -s = z by ring, h0]
      · right; rw [show (starRingEnd ℂ) s - (starRingEnd ℂ) (s - z) = (starRingEnd ℂ) z by simp [map_sub]]
        rw [S.1, h0, map_zero]
      · left; rw [show -(starRingEnd ℂ) (s - z) - -(starRingEnd ℂ) s = (starRingEnd ℂ) z by simp [map_sub]]
        rw [S2.2, S.1, h0, map_zero]
    · simp only [mp, rho]
      rw [← fourfoldTransform_sub, abs_re_tf, sub_sub_cancel_left, neg_re, abs_neg, abs_of_nonpos hz0]

end ArtinGaloisProofs.ContourPairFactorBound
