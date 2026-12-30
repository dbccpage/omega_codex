import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open Complex Matrix
open scoped MatrixGroups
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

namespace GeneralLinearForms.Proofs₂.HeckeMultiplicativity₃

theorem cst_map {n : ℕ} (C : Fin n → Fin n → ℕ) : (cst ℤ C).map (Int.castRingHom ℝ) = cst ℝ C := by
  ext a b
  simp [cst]

theorem main : GeneralLinearForms.ClassicalHecke.St_uni → GeneralLinearForms.ClassicalHecke.HermiteFormTriangularDet → GeneralLinearForms.ClassicalHecke.HermiteCoprimeBijection → GeneralLinearForms.ClassicalHecke.HeckeCoprimeMultiplicative := by
  intro uni her0 mulB n N χ m m' ψ hm hm' hco hψ
  obtain ⟨F, hF, hFx⟩ := mulB (n + 1) m m' hm hm' hco
  have hmm : m * m' ≠ 0 := mul_ne_zero hm hm'
  funext g
  have key : ∀ x ∈ HermiteNormalForms (n + 1) m ×ˢ HermiteNormalForms (n + 1) m',
      χ (∏ a : Fin n, x.2 a.castSucc a.castSucc : ℕ) * (χ (∏ a : Fin n, x.1 a.castSucc a.castSucc : ℕ) * ψ (realGLOfMatrix x.1 * (realGLOfMatrix x.2 * g)))
        = χ (∏ a : Fin n, F x a.castSucc a.castSucc : ℕ) * ψ (realGLOfMatrix (F x) * g) := by
    intro x hx
    obtain ⟨hd, u, hu, hux⟩ := hFx x hx
    have hx1 := (Finset.mem_product.mp hx).1
    have hx2 := (Finset.mem_product.mp hx).2
    have hFm : F x ∈ HermiteNormalForms (n + 1) (m * m') := by
      have := hF.mapsTo (Finset.mem_coe.mpr hx)
      exact Finset.mem_coe.mp this
    have v1 := ((her0 _ _ _ hx1).2 hm).1
    have v2 := ((her0 _ _ _ hx2).2 hm').1
    have v3 := ((her0 _ _ _ hFm).2 hmm).1
    let γ : SpecialLinearGroup (Fin (n + 1)) ℤ := ⟨u, (uni ℤ _ u hu).1⟩
    have hgl : realGLOfMatrix (F x) = integralToRealGL γ * realGLOfMatrix x.1 * realGLOfMatrix x.2 := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, v1, v2, v3, ← cst_map (F x), ← hux, Matrix.map_mul, Matrix.map_mul, cst_map, cst_map]
      rfl
    have hp : (∏ a : Fin n, F x a.castSucc a.castSucc) = (∏ a : Fin n, x.1 a.castSucc a.castSucc) * ∏ a : Fin n, x.2 a.castSucc a.castSucc := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => hd _
    rw [hp, hgl, mul_assoc, mul_assoc, hψ γ hu, Nat.cast_mul, map_mul]
    ring
  have hs : (((√((m * m' : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ ^ n = (((√(m' : ℝ) : ℝ) : ℂ))⁻¹ ^ n * (((√(m : ℝ) : ℝ) : ℂ))⁻¹ ^ n := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), ofReal_mul, mul_inv, mul_pow, mul_comm]
  unfold Tm
  rw [hs, ← Finset.sum_nbij F (fun a ha => Finset.mem_coe.mp (hF.mapsTo (Finset.mem_coe.mpr ha))) hF.injOn hF.surjOn key,
    Finset.sum_product_right, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C' _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  ring

end GeneralLinearForms.Proofs₂.HeckeMultiplicativity₃
