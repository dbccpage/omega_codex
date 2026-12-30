import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.QuadraticMapStatement

namespace PadicSections.G.ParallelogramLawQuadraticMapProof

open PadicSections.G.ZarhinThetaJacobians

theorem quad_of (hPl : ParallelogramBiadditivity) : PadicSections.G.ParallelogramLawQuadraticMap.ParallelogramLawImpliesQuadratic := by
  intro H _ q hq
  have h0 : q 0 = 0 := by have := hq 0 0; simp only [add_zero, sub_zero] at this; linarith
  have hneg : ∀ b, q (-b) = q b := by
    intro b; have := hq 0 b; simp only [zero_add, zero_sub] at this; linarith
  let P : H → H → ℤ := fun a b => q (a + b) - q a - q b
  have hPD : ∀ a b, ((q (a + b) : ℚ) - q (a - b)) = 2 * (P a b : ℚ) := by
    intro a b; have := hq a b; simp only [P]; push_cast
    have : (q (a + b) : ℚ) + q (a - b) = 2 * q a + 2 * q b := by exact_mod_cast this
    linarith
  have hqQ : ∀ a b, ((fun x => (q x : ℚ)) (a + b) + (fun x => (q x : ℚ)) (a - b)) =
      2 * (fun x => (q x : ℚ)) a + 2 * (fun x => (q x : ℚ)) b := by
    intro a b; simp only; exact_mod_cast hq a b
  have hadd1 : ∀ a a' b, P (a + a') b = P a b + P a' b := by
    intro a a' b
    have h := (hPl H (fun x => (q x : ℚ)) hqQ a a' b b).1
    rw [hPD, hPD, hPD] at h
    have : (P (a + a') b : ℚ) = P a b + P a' b := by linarith
    exact_mod_cast this
  have hadd2 : ∀ a b b', P a (b + b') = P a b + P a b' := by
    intro a b b'
    have h := (hPl H (fun x => (q x : ℚ)) hqQ a a b b').2
    rw [hPD, hPD, hPD] at h
    have : (P a (b + b') : ℚ) = P a b + P a b' := by linarith
    exact_mod_cast this
  let B1 : H → H →+ ℤ := fun a => AddMonoidHom.mk' (P a) (hadd2 a)
  let B2 : H →+ (H →+ ℤ) := AddMonoidHom.mk' B1 (fun a a' => by ext b; exact hadd1 a a' b)
  let B : LinearMap.BilinMap ℤ H ℤ :=
    { toFun := fun a => (B2 a).toIntLinearMap
      map_add' := fun a a' => by ext b; simp [map_add]
      map_smul' := fun m a => by ext b; simp [map_zsmul] }
  have hnat : ∀ m : ℕ, ∀ x, q (m • x) = (m : ℤ) * m * q x := by
    intro m x
    have key : ∀ m : ℕ, q (m • x) = (m : ℤ) * m * q x ∧ q ((m + 1) • x) = ((m + 1 : ℕ) : ℤ) * (m + 1 : ℕ) * q x := by
      intro m
      induction m with
      | zero => exact ⟨by simp [h0], by simp⟩
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have e := hq ((m + 1) • x) x
        have e1 : (m + 1) • x + x = (m + 1 + 1) • x := (succ_nsmul x (m + 1)).symm
        have e2 : (m + 1) • x - x = m • x := by rw [succ_nsmul, add_sub_cancel_right]
        rw [e1, e2, ih.1, ih.2] at e
        push_cast at e ⊢
        linarith
    exact (key m).1
  refine ⟨{ toFun := q, toFun_smul := ?_, exists_companion' := ⟨B, ?_⟩ }, fun x => rfl⟩
  · intro a x
    rw [smul_eq_mul]
    rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
    · rw [natCast_zsmul]; exact hnat m x
    · rw [neg_smul, hneg, natCast_zsmul, hnat]; ring
  · intro x y
    show q (x + y) = q x + q y + P x y
    simp only [P]; ring

end PadicSections.G.ParallelogramLawQuadraticMapProof
