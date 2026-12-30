import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.RootUpperBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.InverseTranspose₂ (inverseTranspose_jFin inverseTranspose_mem_maximalCompact₂)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem rho_mul_partialScalar_inv (hm : St_mat) {R : Type} [CommRing R] (y κ : GL (Fin m) R) (t : Fin m → Rˣ) (x : Rˣ) (i j : ℕ) (hi : 0 < i) (hij : i + j = m + 1) :
    rho (y * dg t * (blockScalarDiagonal j x)⁻¹ * κ) = rho y * dg (tp t) * (blockScalarDiagonal i x⁻¹ * blockScalarDiagonal (m + 1) x) * rho κ := by
  rw [rho_mul, rho_mul, rho_mul, rho_diagonal hm, rho_dia_inv hm x i j hi hij]

theorem keyA (B : St_base) {S : Finset (Pl k)} {u : Pl k} (hu : u ∈ S) {M : (Ad k)ˣ} {Λ : G k (m + 1) → ℂ} (hT : IsPartialWhittakerType 1 S 0 Λ) (hL : Lev S M Λ) (ε₀ : ℝ) (hε : ε₀ ≤ ‖pv u M.val‖) (h1 : ε₀ < 1)
    (μ : G k (m + 1) →₀ ℂ) (C : Set (GL (Fin (m + 1)) (u.adicCompletion k))) (hC : ∀ κ' ∈ KO u (m + 1), ∀ z ∈ μ.support, κ' * (wl (m + 1) * gv u z) ∈ C) (ε : ℝ)
    (hJ : ∀ (W : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (i : ℕ), (∀ y g, Uni y → W (y * g) = psi (algebraMap k _ 1 * ev u (sup 0 y)) * W g) →
      (∀ x ∈ KO u (m + 1), (∀ a b, ‖(x.val - 1) a b‖ ≤ ε₀) → ∀ g, W (g * x) = W g) → 0 < i → i < m + 1 →
      ∀ (t : Fin (m + 1) → (u.adicCompletion k)ˣ) (x : (u.adicCompletion k)ˣ), (∀ a b : Fin (m + 1), a.val + 1 = i → b.val = i → ‖(t a).val‖ ≤ ε * ‖(t b).val‖) → ‖x.val - 1‖ ≤ ε₀ →
        ∀ g ∈ C, W (dg t * blockScalarDiagonal i x * g) = W (dg t * g))
    (X : Subgroup (G k m)) (χ : G k m → ℂ) (hΦ : ∀ x ∈ X, ∀ g, act μ Λ (g * uh x) = χ x * act μ Λ g)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i + j = m + 1) (x : (u.adicCompletion k)ˣ) (c : ℂ) (hc1 : c ≠ 1) (hx : ‖x.val - 1‖ ≤ ε₀)
    (hX : ∀ o ∈ KO u m, finitePlaceEmbedding u (o⁻¹ * blockScalarDiagonal j x * o) ∈ X ∧ χ (finitePlaceEmbedding u (o⁻¹ * blockScalarDiagonal j x * o)) = c)
    (h : G k m) (y : GL (Fin m) (u.adicCompletion k)) (t : Fin m → (u.adicCompletion k)ˣ) (κ : GL (Fin m) (u.adicCompletion k)) (hy : Uni y) (hκ : κ ∈ KO u m) (hh : gv u h = y * dg t * κ)
    (hr : ∀ a b : Fin (m + 1), a.val + 1 = i → b.val = i → ‖(tp t a).val‖ ≤ ε * ‖(tp t b).val‖) : act μ Λ (TT h) = 0 := by
  have hc := B.cmp k (m + 1)
  have hx1 : ‖x.val - 1‖ < 1 := lt_of_le_of_lt hx h1
  have E1 : act μ Λ (TT (h * finitePlaceEmbedding u (κ⁻¹ * (blockScalarDiagonal j x)⁻¹ * κ))) = c * act μ Λ (TT h) := by
    rw [TT_mul, inverseTranspose_jFin B.cmp, tinv_conj_dia_inv, hΦ _ (hX _ (inverseTranspose_mem_maximalCompact₂ B.cmp hκ)).1, (hX _ (inverseTranspose_mem_maximalCompact₂ B.cmp hκ)).2]
  obtain ⟨h', g1, g2⟩ := dec B u h
  rw [hh] at g2
  have e : h * finitePlaceEmbedding u (κ⁻¹ * (blockScalarDiagonal j x)⁻¹ * κ) = finitePlaceEmbedding u (y * dg t * (blockScalarDiagonal j x)⁻¹ * κ) * h' := by
    calc h * finitePlaceEmbedding u (κ⁻¹ * (blockScalarDiagonal j x)⁻¹ * κ) = finitePlaceEmbedding u (y * dg t * κ) * h' * finitePlaceEmbedding u (κ⁻¹ * (blockScalarDiagonal j x)⁻¹ * κ) := by rw [← g2]
      _ = _ := by rw [mul_assoc, ← comm (B.cmp k m) u _ h' g1, ← mul_assoc, ← map_mul, mul_mul_mul_conj_eq]
  have e' : TT h = finitePlaceEmbedding u (rho y * dg (tp t) * rho κ) * TT h' := by
    calc TT h = TT (finitePlaceEmbedding u (y * dg t * κ) * h') := by rw [← g2]
      _ = _ := by rw [TT_j B.mat (B.cmp k m) hc, rho_mul_diagonal_mul B.mat]
  have E2 : act μ Λ (TT (h * finitePlaceEmbedding u (κ⁻¹ * (blockScalarDiagonal j x)⁻¹ * κ))) = act μ Λ (TT h) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    show μ z * Λ (TT (h * finitePlaceEmbedding u (κ⁻¹ * (blockScalarDiagonal j x)⁻¹ * κ)) * z) = μ z * Λ (TT h * z)
    obtain ⟨q', q1, q2⟩ := split B u h' g1 z
    rw [e, e', TT_j B.mat (B.cmp k m) hc, rho_mul_partialScalar_inv B.mat y κ t x i j hi hij, q2, q2, mul_assoc _ (rho κ), mul_assoc _ (rho κ)]
    rw [termA B hu hT hL ε₀ hε i (tp t) x _ (fun W w1 w2 => hJ W i w1 w2 hi (by omega) (tp t) x⁻¹ hr (by rw [(norm_eq_one_of_norm_sub_one_lt₈ (B.bas k) u x hx1).2]; exact hx) _ (hC _ (rho_mem_maximalCompact B u κ hκ) z hz))
      (scalar_mem_maximalCompact₂ B u x hx1).1 (fun a b => ((scalar_mem_maximalCompact₂ B u x hx1).2 a b).trans hx) _ (rho_uni B.mat y hy).1 q' q1]
  rw [E1] at E2
  have : (c - 1) * act μ Λ (TT h) = 0 := by rw [sub_mul, E2, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc1)

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
