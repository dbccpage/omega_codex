import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TermPairExponents
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.WeightPolyExponents
open Matrix ArtinAllFields.EF.Op ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc

section
variable {R : Type} [CommRing R]

theorem eval_leadingMinor {σ : Type} {n : ℕ} (f : σ → R) (Y : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (j : Fin n) :
    MvPolynomial.eval f (tl j Y) = tl j (Y.map (MvPolynomial.eval f)) := by
  unfold tl
  rw [RingHom.map_det]
  rfl

theorem tri_one_lower {a b : ℕ} (m : Matrix (Fin a) (Fin b) R) (i j : Fin (a + b)) (h : j < i) : tri 1 m i j = 0 := by
  rw [← Prod.mk_one_one, tri_apply]
  rw [Fin.lt_def] at h
  split_ifs with h1 h2 h3
  · rw [one_apply_ne (by intro e; rw [Fin.ext_iff] at e; simp at e; omega)]
  · omega
  · rfl
  · rw [one_apply_ne (by intro e; rw [Fin.ext_iff] at e; simp at e; omega)]

theorem tri_one_diag {a b : ℕ} (m : Matrix (Fin a) (Fin b) R) (i : Fin (a + b)) : tri 1 m i i = 1 := by
  rw [← Prod.mk_one_one, tri_apply]
  split_ifs <;> simp

end

variable {p : ℕ} [Fact p.Prime]

theorem eval_rigidPolynomial {n : ℕ} (V : Fin n → ℤ) (k : ℤ) (X : Matrix (Fin n) (Fin n) ℂ_[p]) :
    MvPolynomial.eval (fun e : Fin n × Fin n => X e.1 e.2) (pP V k) = ∏ j, tl j X ^ eP V k j := by
  unfold pP
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, eval_leadingMinor]
  congr 2
  ext r c
  simp [Matrix.mvPolynomialX]

theorem eval_movingPolynomial {n : ℕ} (V : Fin n → ℤ) (k : ℤ) (X : Matrix (Fin n) (Fin n) ℂ_[p]) :
    MvPolynomial.eval (fun e : Fin n × Fin n => X e.1 e.2) (pR V k) = ∏ j, tl j (X.submatrix Fin.rev Fin.rev) ^ eR V k j := by
  unfold pR
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, eval_leadingMinor]
  congr 2
  ext r c
  simp [Matrix.mvPolynomialX]

variable {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)

theorem evalAt_rigidProduct {n : ℕ} (V : Fin n → ℤ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (x : Fin F.a → EF.Op.SquareMatrix₁₃ n ℂ_[p]) :
    EF.Op.evalAt (PP F s V χ) x = ∏ i, ∏ j, tl j (x i) ^ eP V (integerWeights χ (F.emb (s, i))) j := by
  unfold EF.Op.evalAt PP
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval_rename]
  exact eval_rigidPolynomial V _ (x i)

theorem evalAt_movingProduct {n : ℕ} (V : Fin n → ℤ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (x : Fin F.a → EF.Op.SquareMatrix₁₃ n ℂ_[p]) :
    EF.Op.evalAt (RR F s V χ) x = ∏ i, ∏ j, tl j ((x i).submatrix Fin.rev Fin.rev) ^ eR V (integerWeights χ (F.emb (!s, i))) j := by
  unfold EF.Op.evalAt RR
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval_rename]
  exact eval_movingPolynomial V _ (x i)

theorem evalAt_rigidProduct_unipotent_mul {a b : ℕ} (V : Fin (a + b) → ℤ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (m : Fin F.a → Matrix (Fin a) (Fin b) ℂ_[p])
    (u : Fin F.a → EF.Op.SquareMatrix₁₃ (a + b) ℂ_[p]) :
    EF.Op.evalAt (PP F s V χ) (fun i => (tri 1 (m i))ᵀ * u i) = EF.Op.evalAt (PP F s V χ) u := by
  rw [evalAt_rigidProduct, evalAt_rigidProduct]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [leadingMinor_lowerUnitriangular_mul _ _ (fun r c h => by rw [transpose_apply]; exact tri_one_lower _ _ _ h)
    (fun r => by rw [transpose_apply]; exact tri_one_diag _ _)]

theorem evalAt_movingProduct_unipotent_mul {a b : ℕ} (V : Fin (a + b) → ℤ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (m : Fin F.a → Matrix (Fin a) (Fin b) ℂ_[p])
    (x : Fin F.a → EF.Op.SquareMatrix₁₃ (a + b) ℂ_[p]) :
    EF.Op.evalAt (RR F s V χ) (fun i => tri 1 (m i) * x i) = EF.Op.evalAt (RR F s V χ) x := by
  rw [evalAt_movingProduct, evalAt_movingProduct]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [submatrix_mul _ _ _ _ _ Fin.rev_bijective, leadingMinor_lowerUnitriangular_mul _ _ (fun r c h => by
      rw [submatrix_apply]; exact tri_one_lower _ _ _ (Fin.rev_lt_rev.2 h))
    (fun r => by rw [submatrix_apply]; exact tri_one_diag _ _)]

theorem evalAt_PP_append_blockDiagonal {N M : ℕ} [NeZero N] [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w'))
    (χ : Kˣ →ₜ* ℂ_[p]ˣ) (hk : ∀ i : Fin F.a, ∀ j, 1 ≤ integerWeights χ (F.emb (s, i)) + Fin.append w w' j)
    (u : Fin F.a → EF.Op.SquareMatrix₁₃ N ℂ_[p] × EF.Op.SquareMatrix₁₃ M ℂ_[p]) :
    EF.Op.evalAt (PP F s (Fin.append w w') χ) (fun i => tri (u i) 0) * ∏ i, (u i).1.det ^ M =
      EF.Op.evalAt (PP F s w χ) (Prod.fst ∘ u) * EF.Op.evalAt (PP F s w' χ) (Prod.snd ∘ u) := by
  rw [evalAt_rigidProduct, evalAt_rigidProduct, evalAt_rigidProduct, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => rigid anti _ (hk i) (u i).1 (u i).2

theorem evalAt_RR_append_blockDiagonal {N M : ℕ} [NeZero N] [NeZero M] {w : Fin N → ℤ} {w' : Fin M → ℤ} (anti : StrictAnti (Fin.append w w'))
    (χ : Kˣ →ₜ* ℂ_[p]ˣ) (hm : ∀ i : Fin F.a, integerWeights χ (F.emb (!s, i)) + w 0 ≤ 0)
    (x : Fin F.a → EF.Op.SquareMatrix₁₃ N ℂ_[p] × EF.Op.SquareMatrix₁₃ M ℂ_[p]) :
    EF.Op.evalAt (RR F s (Fin.append w w') χ) (fun i => tri (x i) 0) * ∏ i, (x i).2.det ^ N =
      EF.Op.evalAt (RR F s w χ) (Prod.fst ∘ x) * EF.Op.evalAt (RR F s w' χ) (Prod.snd ∘ x) := by
  rw [evalAt_movingProduct, evalAt_movingProduct, evalAt_movingProduct, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => moving anti _ (hm i) (x i).1 (x i).2

end ArtinAllFieldsProofs.DistributionProduct.WeightPolyExponents
