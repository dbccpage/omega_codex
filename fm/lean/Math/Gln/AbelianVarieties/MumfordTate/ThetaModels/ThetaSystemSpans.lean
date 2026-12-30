import Gln.AbelianVarieties.MumfordTate.ThetaModels.KleinThetaSystem
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SectionSpace
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.NormalisingFactor

open Abc.ThetaFunction Abc.ComplexTorus Matrix Complex

namespace MumfordTateTateForms
open Bridge

variable {g : ℕ} {Ω : Mat ℂ g} {K : IntermediateField ℚ ℂ} {Rel}

theorem normalisedThetaFunction_period_shift {n : ℕ} {ι : Type} [Fintype ι] {Rel} (Θ : Klein K n g ι Rel) (i u x) :
    exp (-(1 / 2) * ((Θ.η *ᵥ x) ⬝ᵥ (Θ.P *ᵥ x))) * normalisedThetaFunction Θ i u (Θ.P *ᵥ x)
      = exp (Real.pi * I * IntMatrixBilinearForm Θ.E u x) * normalisedThetaFunction Θ i (x + u) 0 := by
  rw [normalisedThetaFunction_apply_zero, normalisedThetaFunction, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add, mulVec_add, mulVec_add,
    add_comm (Θ.P *ᵥ u)]
  congr 2
  simp only [normalisingExponent, add_dotProduct, dotProduct_add]
  linear_combination (1 / 2) * Θ.leg u x

theorem spans_normalisedThetaFunction (h : Sieg Ω) (Θ : Klein K (g + g) g (ThetaIndexType g) Rel) {c : ℂ} (c0 : c ≠ 0)
    (e1 : Θ.θ = fun β z => Bridge.th Ω β z / c) (e2 : Θ.P = PP Ω) (e3 : Θ.η = et g)
    (e4 : Θ.E = IntegralFormMatrix g) : Spans Θ.o (normalisedThetaFunction Θ) := by
  classical
  intro N i k hN
  have h' : IsPeriodMatrix Ω := h
  have N0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have N1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have yT : ∀ β x, normalisedThetaFunction Θ β (rc x) 0 = T Ω β (sp x) / c := fun β x => by
    rw [normalisedThetaFunction_apply_zero, e1, e2, e3, y_eq h']
  have n2 : N ^ 2 - 1 + 1 = N ^ 2 := Nat.sub_add_cancel (Nat.pos_of_ne_zero (pow_ne_zero _ hN))
  let q : (Fin (g + g) → ℂ) → ℂ := fun x => exp (-(1 / 2) * ((Θ.η *ᵥ x) ⬝ᵥ (Θ.P *ᵥ x)))
  let f : (Fin g → ℂ) → ℂ := fun w => Θ.θ i ((N : ℂ)⁻¹ • w) * Θ.θ k ((N : ℂ)⁻¹ • w) ^ (N ^ 2 - 1)
  let G : RealVector (Fin g) → ℂ := fun a =>
    expPiI ((1 : ℝ) * (complexOfReal a.1 ⬝ᵥ periodPoint Ω a)) * f (periodPoint Ω a)
  have Gq : ∀ x, G (sp x) = q (rc x) * f (Θ.P *ᵥ rc x) := fun x => by
    simp only [G, q, e2, e3, periodMatrix_mulVec_ofReal_eq_periodPoint, et_mul, expPiI, smul_dotProduct, smul_eq_mul]
    congr 2
    rw [show (sp (rc x)).1 = complexOfReal (sp x).1 from rfl]
    push_cast
    ring
  have qf : ∀ x, q x * f (Θ.P *ᵥ x) = normalisedThetaFunction Θ i ((N : ℂ)⁻¹ • x) 0 *
      normalisedThetaFunction Θ k ((N : ℂ)⁻¹ • x) 0 ^ (N ^ 2 - 1) := fun x => by
    have : q x = q ((N : ℂ)⁻¹ • x) ^ (N ^ 2 - 1 + 1) := by
      simp only [q, n2, ← exp_nat_mul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      field_simp
    rw [normalisedThetaFunction_apply_zero, normalisedThetaFunction_apply_zero, this]
    simp only [q, f, mulVec_smul]
    ring
  have per : ∀ β (l : Fin (g + g) → ℤ) x, normalisedThetaFunction Θ β (x + zc (8 • l)) 0
      = exp (Real.pi * I * IntMatrixBilinearForm Θ.E x (zc (8 • l))) * normalisedThetaFunction Θ β x 0 := fun β l x => by
    obtain ⟨ε, -, h8, k⟩ := Θ.per β (8 • l)
    rw [normalisedThetaFunction_quasi_periodic Θ β _ ε k x 0, h8 fun a => ⟨l a, by simp⟩, one_mul]
  have hd : ∀ β, Differentiable ℂ fun w : Fin g → ℂ => Θ.θ β ((N : ℂ)⁻¹ • w) := fun β =>
    (klein_theta_differentiable Θ β).comp (f := fun w : Fin g → ℂ => (N : ℂ)⁻¹ • w) (by fun_prop)
  obtain ⟨d, hG⟩ := h'.exists_eq_sum_levelTranslate (F := G) (m := 8 * N) ⟨4 * N, by ring⟩
    (by omega) ⟨f, (hd i).mul ((hd k).pow _), fun _ => rfl⟩ fun l => by
      funext a
      obtain ⟨x, rfl⟩ : ∃ x, sp x = a := ⟨(spL g).symm a, (spL g).apply_symm_apply a⟩
      obtain ⟨m, rfl⟩ : ∃ m : Fin (g + g) → ℤ, sp m = l :=
        ⟨Fin.append l.1 l.2, by ext <;> simp [sp, -Fin.natAdd_eq_addNat]⟩
      have s1 : ((8 * N : ℕ) : ℝ) • latticeVector (sp m) = sp (((8 * N : ℕ) : ℝ) • zr m) := rfl
      have s2 : (N : ℂ)⁻¹ • rc (x + ((8 * N : ℕ) : ℝ) • zr m) = (N : ℂ)⁻¹ • rc x + zc (8 • m) := by
        ext j; simp [rc, zr, zc]; field_simp
      rw [levelTranslate, s1, show ∀ y, sp x + sp y = sp (x + y) from fun _ => rfl, Gq,
        Gq, qf, qf, s2, per, per, ← standardForm_ofReal_eq_realSymplectic, e4]
      have s3 : expPiI ((1 : ℝ) * IntMatrixBilinearForm (IntegralFormMatrix g) (rc (((8 * N : ℕ) : ℝ) • zr m)) (rc x)) *
          exp (Real.pi * I * IntMatrixBilinearForm (IntegralFormMatrix g) ((N : ℂ)⁻¹ • rc x) (zc (8 • m))) ^ (N ^ 2 - 1 + 1) = 1 := by
        have s4 : rc (((8 * N : ℕ) : ℝ) • zr m) = (N : ℂ) • zc (8 • m) := by
          ext j; simp [rc, zr, zc]; ring
        rw [n2, ← exp_nat_mul, expPiI, ← exp_add, s4, standardForm_eq_dotProduct_sub_dotProduct, standardForm_eq_dotProduct_sub_dotProduct, ← exp_zero]
        congr 1
        generalize zc (8 • m) = u
        rw [show sp ((N : ℂ) • u) = (N : ℂ) • sp u from rfl,
          show sp ((N : ℂ)⁻¹ • rc x) = (N : ℂ)⁻¹ • sp (rc x) from rfl]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
        rw [dotProduct_comm (sp u).1, dotProduct_comm (sp u).2]
        push_cast
        field_simp
        ring
      rw [pow_succ] at s3
      rw [mul_pow]
      linear_combination (normalisedThetaFunction Θ i ((N : ℂ)⁻¹ • rc x) 0 *
        normalisedThetaFunction Θ k ((N : ℂ)⁻¹ • rc x) 0 ^ (N ^ 2 - 1)) * s3
  have key : ∀ b : LevelIndex (Fin g) (8 * N), ∃ (m : Fin (g + g) → ℤ) (u : ℂ), ∀ x,
      levelTranslate 1 (realCharacteristic b) (realTheta Ω) (sp x)
        = u * (q (rc x) * normalisedThetaFunction Θ Θ.o (rq (8 * N) m) (Θ.P *ᵥ rc x)) := fun b => by
    let m : Fin (g + g) → ℤ := Fin.append (fun j => ((b.1 j : ℕ) : ℤ)) (fun j => ((b.2 j : ℕ) : ℤ))
      - (2 * N : ℤ) • iv Θ.o
    have s1 : sp (rr (8 * N) m) + realCharacteristic Θ.o = realCharacteristic b := by
      ext j <;> simp [m, sp, rr, iv, realCharacteristic, -Fin.natAdd_eq_addNat] <;> field_simp <;>
        ring
    refine ⟨m, c * expPiI (-realSymplectic (realCharacteristic Θ.o) (sp (rr (8 * N) m))),
      fun x => ?_⟩
    have s2 : rq (8 * N) m = rc (rr (8 * N) m) := rq_eq _ _
    have s3 : rc x + rc (rr (8 * N) m) = rc (x + rr (8 * N) m) := by ext j; simp [rc]
    simp only [q]
    rw [normalisedThetaFunction_period_shift, s2, s3, yT, e4, standardForm_ofReal_eq_realSymplectic, T, ← s1, levelTranslate, levelTranslate,
      show sp (x + rr (8 * N) m) = sp x + sp (rr (8 * N) m) from rfl, add_assoc,
      realSymplectic_add_fst, realSymplectic_add_snd]
    generalize realTheta Ω _ = θ
    simp only [expPiI]
    rw [show ∀ A B C : ℂ, c * exp A * (exp B * (exp C * θ / c)) = exp (A + B + C) * θ from
      fun A B C => by rw [exp_add, exp_add]; field_simp]
    congr 2
    push_cast
    ring
  choose m u hu using key
  refine ⟨8 * N, Finset.univ.image m, fun z => ∑ b with m b = z, d b * u b, by omega, fun w => ?_⟩
  obtain ⟨x, hx⟩ := Θ.onto ((N : ℂ) • w)
  have e := congrFun hG (sp x)
  rw [Gq, Finset.sum_apply] at e
  simp only [Pi.smul_apply, smul_eq_mul, hu, hx] at e
  have y0 : ∀ β, normalisedThetaFunction Θ β 0 w = Θ.θ β w := fun β => by simp [normalisedThetaFunction, normalisingExponent]
  refine mul_left_cancel₀ (a := q (rc x)) (exp_ne_zero _) ?_
  rw [y0, y0, show Θ.θ i w * Θ.θ k w ^ (N ^ 2 - 1) = f ((N : ℂ) • w) by
    simp only [f, inv_smul_smul₀ N0], e, ← Finset.sum_fiberwise_of_maps_to (g := m)
    (t := Finset.univ.image m) fun b _ => Finset.mem_image_of_mem m (Finset.mem_univ b),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(Finset.mem_filter.1 hb).2]
  ring

end MumfordTateTateForms
