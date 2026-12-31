import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.FinitenessLemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem SaVNormA_of (hA : DivisorPullbackAdditive₂) (hNP : NormOfPrincipalPullback) : NormClassFiniteness := by
  classical
  intro k F _ _ _ p l n hs K₁ _ _ hK y Q hQ q hq
  have hs0 := hs
  obtain ⟨hk, hkF, -, -, -, hF, -⟩ := hs0
  have hd0 : 0 < Module.finrank y.fieldRange K₁ := VNormA_finrank_pos hF hK y
  set d := Module.finrank y.fieldRange K₁ with hd
  set m : ℕ := (q * (d : ℤ)).natAbs with hm
  have hm1 : 1 ≤ m := by
    have : q * (d : ℤ) ≠ 0 := mul_ne_zero hq (by exact_mod_cast hd0.ne')
    exact Int.natAbs_pos.2 this
  have htor : (Pic0Tors k F m : Set (PicardZero k F)).Finite :=
    Set.finite_coe_iff.1 (hkF.2 m hm1)
  have key : ∀ (de1 : HDiv k F) (h1 : de1 ∈ DegreeZeroDivisors k F) (Dy1 : HDiv k K₁) (de2 : HDiv k F)
      (h2 : de2 ∈ DegreeZeroDivisors k F) (Dy2 : HDiv k K₁), IsDivisorPullback y de1 Dy1 → IsDivisorPullback y de2 Dy2 →
      (QuotientAddGroup.mk (q • Dy1) : Pic k K₁) = QuotientAddGroup.mk (q • Dy2) →
      (QuotientAddGroup.mk (⟨de1, h1⟩ : DegreeZeroDivisors k F) : PicardZero k F) -
        QuotientAddGroup.mk (⟨de2, h2⟩ : DegreeZeroDivisors k F) ∈ Pic0Tors k F m := by
    intro de1 h1 Dy1 de2 h2 Dy2 p1 p2 he
    have hP := VNormA_pull_smul (hA k F p l n hs K₁ hK y de1 ((-1 : ℤ) • de2) Dy1
      ((-1 : ℤ) • Dy2) p1 (VNormA_pull_smul p2 (-1))) q
    have hprin : q • (Dy1 + (-1 : ℤ) • Dy2) ∈ Prin k K₁ := by
      have h0 := (QuotientAddGroup.eq).1 he
      have e : q • (Dy1 + (-1 : ℤ) • Dy2) = -(-(q • Dy1) + q • Dy2) := by
        simp only [neg_smul, one_smul, smul_add, smul_neg]; abel
      rw [e]; exact (Prin k K₁).neg_mem h0
    have h3 := hNP k F p l n hs K₁ hK y _ _ hP hprin
    have e3 : (d : ℤ) • q • (de1 + (-1 : ℤ) • de2) = (q * d) • (de1 - de2) := by
      rw [smul_smul, mul_comm (d : ℤ) q, neg_smul, one_smul, ← sub_eq_add_neg]
    rw [e3] at h3
    have h4 : (m : ℤ) • (de1 - de2) ∈ Prin k F := by
      rcases Int.natAbs_eq (q * (d : ℤ)) with h | h
      · rw [hm, ← h]; exact h3
      · have e4 : ((m : ℕ) : ℤ) = -(q * d) := by rw [hm]; omega
        rw [e4, neg_smul]; exact (Prin k F).neg_mem h3
    change m • (_ - _) = 0
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    rw [natCast_zsmul] at h4
    simpa using h4
  let S : Pic k K₁ → Set (PicardZero k F) := fun c => {x | ∃ (de : HDiv k F) (h : de ∈ DegreeZeroDivisors k F),
    (QuotientAddGroup.mk (⟨de, h⟩ : DegreeZeroDivisors k F) : PicardZero k F) = x ∧
      ∃ Dy : HDiv k K₁, IsDivisorPullback y de Dy ∧ (QuotientAddGroup.mk (q • Dy) : Pic k K₁) = c}
  have hS : ∀ c, (S c).Finite := by
    intro c
    rcases (S c).eq_empty_or_nonempty with he | ⟨x0, de0, h0, rfl, Dy0, p0, c0⟩
    · rw [he]; exact Set.finite_empty
    · refine (htor.image (fun t => (QuotientAddGroup.mk (⟨de0, h0⟩ : DegreeZeroDivisors k F) : PicardZero k F) + t)).subset ?_
      rintro x ⟨de, h, rfl, Dy, pD, cD⟩
      exact ⟨_, key de h Dy de0 h0 Dy0 pD p0 (cD.trans c0.symm), add_sub_cancel _ _⟩
  refine (hQ.biUnion fun c _ => hS c).subset ?_
  rintro x ⟨de, h, rfl, Dy, pD, hc⟩
  exact Set.mem_biUnion hc ⟨de, h, rfl, Dy, pD, rfl⟩

end G
end PadicSections

end
