import Gln.AbelianVarieties.UniformBounds.Part01
import Gln.ZilberPink.Siegel.WeaklySpecial.SymplecticAction

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix

theorem andrePinkZannier_lemma1 {R : Type} [Ring R] {a ai b bi C D X : R} (ha : ai * a = 1) (hb : bi * b = 1)
    (h : a * C * ai * X = X * (b * D * bi)) : C * (ai * X * b) = ai * X * b * D := by
  calc C * (ai * X * b) = ai * a * C * (ai * X * b) := by rw [ha, one_mul]
    _ = ai * (a * C * ai * X) * b := by simp only [mul_assoc]
    _ = ai * (X * (b * D * bi)) * b := by rw [h]
    _ = ai * X * b * D * (bi * b) := by simp only [mul_assoc]
    _ = ai * X * b * D := by rw [hb, mul_one]

theorem andrePinkZannier_lemma2 {R : Type} [Ring R] {a ai b bi C D Y : R} (ha : ai * a = 1) (hb : bi * b = 1)
    (h : C * Y = Y * D) : a * C * ai * (a * Y * bi) = a * Y * bi * (b * D * bi) := by
  calc a * C * ai * (a * Y * bi) = a * C * (ai * a) * Y * bi := by simp only [mul_assoc]
    _ = a * (C * Y) * bi := by rw [ha, mul_one]; simp only [mul_assoc]
    _ = a * (Y * D) * bi := by rw [h]
    _ = a * Y * (bi * b) * D * bi := by rw [hb, mul_one]; simp only [mul_assoc]
    _ = a * Y * bi * (b * D * bi) := by simp only [mul_assoc]

theorem isg : AndrePinkZannierTheory.ISG := by
  intro g n γ γ' τ hτ s hs
  set f := (Int.castRingHom ℝ).mapMatrix (m := SymplecticIndex g) with hf
  have hmap : ∀ M : Mat g ℤ, M.map (Int.cast : ℤ → ℝ) = f M := fun _ => rfl
  have hinv : ∀ δ : Sp g, f δ.1 * f (δ⁻¹).1 = 1 ∧ f (δ⁻¹).1 * f δ.1 = 1 := fun δ => by
    constructor
    · rw [← map_mul, show δ.1 * (δ⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel δ), map_one]
    · rw [← map_mul, show (δ⁻¹).1 * δ.1 = 1 from congrArg Subtype.val (inv_mul_cancel δ), map_one]
  have hcx : ∀ δ : Sp g, ∀ x ∈ siegel g, cx (act δ.1 x) = f δ.1 * cx x * f (δ⁻¹).1 := by
    intro δ x hx
    obtain ⟨h1, h2, -, h4⟩ := L2_holds g
    have e1 : toR (toQ δ.1) = f δ.1 := by
      rw [← hmap]; ext i j; simp [toR, toQ]
    rw [h1 δ.1 x, ((h4 _ (h2 δ).1).2 x hx).2.1, e1, Matrix.inv_eq_right_inv (hinv δ).1]
  have hu : ∀ δ : Sp g, δ.1.det.natAbs = 1 := fun δ => by
    have e : δ.1 * (δ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
    have e2 := congrArg (fun M : Mat g ℤ => (Matrix.det M).natAbs) e
    simp only [Matrix.det_mul, Int.natAbs_mul, Matrix.det_one, Int.natAbs_one] at e2
    exact (mul_eq_one.mp e2).1
  have hdet : ∀ (δ δ' : Mat g ℤ) (α : Mat g ℤ), δ.det.natAbs = 1 → δ'.det.natAbs = 1 →
      (δ * α * δ').det.natAbs = α.det.natAbs := by
    intro δ δ' α h h'
    rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul, h, h', one_mul, mul_one]
  have hne : ∀ (δ δ' : Mat g ℤ) (α : Mat g ℤ), δ.det.natAbs = 1 → δ'.det.natAbs = 1 →
      α.det ≠ 0 → (δ * α * δ').det ≠ 0 := fun δ δ' α h h' hd =>
    Int.natAbs_ne_zero.mp (by rw [hdet δ δ' α h h']; exact Int.natAbs_ne_zero.mpr hd)
  constructor
  · rintro ⟨α, h, hd, hn⟩
    have h' : f γ.1 * cx τ * f (γ⁻¹).1 * f α = f α * (f γ'.1 * cx s * f (γ'⁻¹).1) := by
      have := h
      unfold IsHom at this
      rw [hmap, hcx γ τ hτ, hcx γ' s hs] at this
      exact this
    refine ⟨(γ⁻¹).1 * α * γ'.1, ?_, hne _ _ _ (hu γ⁻¹) (hu γ') hd, ?_⟩
    · show cx τ * f ((γ⁻¹).1 * α * γ'.1) = f ((γ⁻¹).1 * α * γ'.1) * cx s
      rw [map_mul, map_mul]
      exact andrePinkZannier_lemma1 (hinv γ).2 (hinv γ').2 h'
    · rw [hdet _ _ _ (hu γ⁻¹) (hu γ')]; exact hn
  · rintro ⟨β, h, hd, hn⟩
    have h' : cx τ * f β = f β * cx s := h
    refine ⟨γ.1 * β * (γ'⁻¹).1, ?_, hne _ _ _ (hu γ) (hu γ'⁻¹) hd, ?_⟩
    · show cx (act γ.1 τ) * f (γ.1 * β * (γ'⁻¹).1) = f (γ.1 * β * (γ'⁻¹).1) * cx (act γ'.1 s)
      rw [hcx γ τ hτ, hcx γ' s hs, map_mul, map_mul]
      exact andrePinkZannier_lemma2 (hinv γ).2 (hinv γ').2 h'
    · rw [hdet _ _ _ (hu γ) (hu γ'⁻¹)]; exact hn

end AndrePinkZannierTheory.P
