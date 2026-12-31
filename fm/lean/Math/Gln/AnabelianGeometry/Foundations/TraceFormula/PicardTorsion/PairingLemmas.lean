import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G
namespace PairingPowerRestriction

open B V K UnramifiedGaloisCover

theorem e_pow {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} (e : PicardZero k F → PicardZero k F → k)
    (hn : 1 ≤ n) (hPr : WeilPairingProperties₂ n e) (x y : PicardZero k F) (hx : n • x = 0) (hy : n • y = 0) (m : ℕ) :
    e x (m • y) = e x y ^ m := by
  have hm : ∀ m : ℕ, e (m • y) x = e y x ^ m := by
    intro m
    induction m with
    | zero =>
      have h := hPr.2.1 0 0 x (by simp) (by simp) hx
      rw [add_zero] at h
      have h0 : e 0 x ≠ 0 := by
        intro h0
        have := hPr.1 0 x (by simp) hx
        rw [h0, zero_pow (by omega)] at this
        exact zero_ne_one this
      rw [zero_smul, pow_zero]
      exact (mul_eq_left₀ h0).1 h.symm
    | succ m ih =>
      have hmy : n • (m • y) = 0 := by rw [smul_comm, hy, smul_zero]
      rw [succ_nsmul, hPr.2.1 _ _ _ hmy hy hx, ih, pow_succ]
  have hmy : n • (m • y) = 0 := by rw [smul_comm, hy, smul_zero]
  rw [hPr.2.2.1 _ _ hmy hx, hm, hPr.2.2.1 _ _ hy hx, inv_pow]

theorem restriction_mul_of_compatible {K F' Om : Type} [Field K] [Field F'] [Field Om] [Algebra K F'] [Algebra K Om]
    (j : F' →ₐ[K] Om) (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F'))
    (hrs : ∀ σ (x : F'), σ (j x) = j (rs σ x)) (σ τ : Om ≃ₐ[K] Om) : rs (σ * τ) = rs σ * rs τ := by
  ext x
  apply j.injective
  change j (rs (σ * τ) x) = j (rs σ (rs τ x))
  rw [← hrs, ← hrs σ, ← hrs τ]
  rfl

variable {k K F' : Type} [Field k] [Field K] [Field F'] [Algebra k K] [Algebra k F']
  [Algebra K F'] [IsScalarTower k K F']

theorem ord_cong [IsAlgClosed k] (hF' : IsFunField k F') (n : ℕ) (W : HPlace k F') {U : F'} {D : HDiv k F'}
    (hD : IsDivOf k F' U D) (z : ℤ)
    (h : ∀ tW, IsUnif W tW → ∃ a : ℤ, W.1.valuation U = W.1.valuation tW ^ (z + n * a)) :
    ∃ a : ℤ, D W = z + n * a := by
  obtain ⟨tW, htW⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF' W
  obtain ⟨a, ha⟩ := h tW htW
  refine ⟨a, ?_⟩
  have h0 : 0 < W.1.valuation tW := zero_lt_iff.2 (Voc_unif_ne_zero W htW)
  exact (zpow_right_strictAnti₀ h0 htW.1).injective ((hD W tW htW).symm.trans ha)

theorem fix_fin (cv : UnramifiedGaloisCover₂ k K F') (s : ConstantPreservingAut₃ k K) (Q : ℕ) (P0 P1 : HPlace k K) (D : HDiv k F')
    (q n : ℕ) (hn : 2 ≤ n) (hq : (q : ZMod n) = 1)
    (hD : ∀ W, ∃ a : ℤ, D W = q * FrobeniusTraceConstantExtension.iV s Q P0 P1 (cv.res W) + n * a) :
    {V : HPlace k K | HPlace.push s V = V}.Finite := by
  classical
  refine ((((D.support.finite_toSet.image cv.res).insert P1).insert
    (HPlace.push s.inv P0))).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  by_cases h1 : V = HPlace.push s.inv P0
  · exact Or.inl h1
  by_cases h2 : V = P1
  · exact Or.inr (Or.inl h2)
  right; right
  obtain ⟨W, hW, -⟩ := cv.exists_place_above₆ V
  refine ⟨W, ?_, hW⟩
  have hi : FrobeniusTraceConstantExtension.iV s Q P0 P1 V = 1 := by
    have h3 : HPlace.push s V ≠ P0 := by
      intro h; apply h1; rw [← h, HPlace.inv_push]
    have h3' : V ≠ P0 := by rwa [hV] at h3
    simp [FrobeniusTraceConstantExtension.iV, hV, h2, h3']
  obtain ⟨a, ha⟩ := hD W
  rw [hW, hi, mul_one] at ha
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0] at ha
  have : Fact (1 < n) := ⟨hn⟩
  have : ((q : ℤ) : ZMod n) + ((n * a : ℤ) : ZMod n) = 0 := by
    rw [← Int.cast_add, ← ha, Int.cast_zero]
  push_cast at this
  rw [ZMod.natCast_self, zero_mul, add_zero, hq] at this
  exact one_ne_zero this

end PairingPowerRestriction
end G
end PadicSections
