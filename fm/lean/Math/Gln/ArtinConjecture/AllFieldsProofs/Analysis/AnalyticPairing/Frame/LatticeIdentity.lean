import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.NumeratorOperator
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem lattice_scalar (χ : Kˣ →ₜ* ℂ_[p]ˣ) (D : Emb p K → ℤ) (hD : ∀ σ, D σ ≤ integerWeights χ σ) (u v : Kˣ) :
    (algHom D (v * u⁻¹) : ℂ_[p]) * (χ u : ℂ_[p]) =
      (sm χ u : ℂ_[p]) * ((algHom D v : ℂ_[p]) * ∏ σ, (embIn ℂ_[p] σ (u : K)) ^ (integerWeights χ σ - D σ).toNat) := by
  have e2 : ((sm χ u : ℂ_[p]ˣ) : ℂ_[p]) = (χ u : ℂ_[p]) * (((algHom (integerWeights χ) u)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) := rfl
  have hu : ∀ σ, embIn ℂ_[p] σ (u : K) ≠ 0 := fun σ => (u.isUnit.map (embIn ℂ_[p] σ)).ne_zero
  have e3 : ∀ σ, embIn ℂ_[p] σ (u : K) ^ (integerWeights χ σ - D σ).toNat = embIn ℂ_[p] σ (u : K) ^ (integerWeights χ σ - D σ) := fun σ => by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (hD σ))]
  have key : ∏ σ, embIn ℂ_[p] σ ((v * u⁻¹ : Kˣ) : K) ^ D σ = (∏ σ, embIn ℂ_[p] σ (u : K) ^ integerWeights χ σ)⁻¹ *
      ((∏ σ, embIn ℂ_[p] σ (v : K) ^ D σ) * ∏ σ, embIn ℂ_[p] σ (u : K) ^ (integerWeights χ σ - D σ)) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, mul_zpow, zpow_sub₀ (hu σ), inv_zpow']
    rw [zpow_neg]
    have : embIn ℂ_[p] σ (u : K) ^ integerWeights χ σ ≠ 0 := zpow_ne_zero _ (hu σ)
    have : embIn ℂ_[p] σ (u : K) ^ D σ ≠ 0 := zpow_ne_zero _ (hu σ)
    field_simp
  rw [e2, Units.val_inv_eq_inv_val, algHom_apply, algHom_apply, algHom_apply, key]
  simp only [e3]
  ring

omit [FiniteDimensional ℚ_[p] K] in
theorem eval_monomialPolynomial (a b g : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) (σ : Emb p K) :
    (MvPolynomial.eval fun e : Fin N × Fin N => ((g : Vec.Mat K N).map (embIn ℂ_[p] σ)) e.1 e.2)
      (∏ i, ∏ j, (((b⁻¹ : GL (Fin N) K).1.map fun z => MvPolynomial.C (embIn ℂ_[p] σ z)) * Matrix.mvPolynomialX (Fin N) (Fin N) ℂ_[p] *
        ((a⁻¹ : GL (Fin N) K).1.map fun z => MvPolynomial.C (embIn ℂ_[p] σ z)) :
          Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ_[p])) i j ^ m σ i j) =
      ∏ i, ∏ j, embIn ℂ_[p] σ (((a * g⁻¹ * b)⁻¹ : GL (Fin N) K) i j) ^ m σ i j := by
  simp only [map_prod, map_pow]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have h1 : ∀ M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) ℂ_[p]),
      MvPolynomial.eval (fun e : Fin N × Fin N => ((g : Vec.Mat K N).map (embIn ℂ_[p] σ)) e.1 e.2) (M i j) =
        ((MvPolynomial.eval fun e : Fin N × Fin N => ((g : Vec.Mat K N).map (embIn ℂ_[p] σ)) e.1 e.2).mapMatrix M) i j := fun _ => rfl
  have h2 : ∀ c : Matrix (Fin N) (Fin N) K,
      (MvPolynomial.eval fun e : Fin N × Fin N => ((g : Vec.Mat K N).map (embIn ℂ_[p] σ)) e.1 e.2).mapMatrix
        (c.map fun z => MvPolynomial.C (embIn ℂ_[p] σ z)) = c.map (embIn ℂ_[p] σ) := by
    intro c; ext r s; simp
  rw [h1, map_mul, map_mul, Matrix.mvPolynomialX_mapMatrix_eval, h2, h2]
  rw [mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [Units.val_mul, mul_assoc]
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]

theorem lattice_core [NeZero N] (a b g : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ) (x : Vec.Pt K)
    (hD : ∀ σ, (N : ℤ) + D σ ≤ integerWeights x.χ σ) (Q : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p])
    (hQ : ∀ (g : GL (Fin N) K) (σ : Emb p K),
      (MvPolynomial.eval fun e : Fin N × Fin N => ((g : Vec.Mat K N).map (embIn ℂ_[p] σ)) e.1 e.2) (Q σ) =
        ∏ r, ∏ c, embIn ℂ_[p] σ (((a * g⁻¹ * b)⁻¹ : GL (Fin N) K) r c) ^ m σ r c) :
    monom m D (a * (g⁻¹ * 1) * b) * (∏ σ, embIn ℂ_[p] σ (g : Vec.Mat K N).det ^ (-(N : ℤ))) *
        (x.χ (Matrix.GeneralLinearGroup.det g) : ℂ_[p]) =
      (sm x.χ (Matrix.GeneralLinearGroup.det g) : ℂ_[p]) *
        ((algHom D (Matrix.GeneralLinearGroup.det (a * b)) : ℂ_[p]) *
          latticePolynomial Q (fun σ => (integerWeights x.χ σ - D σ - N).toNat) (g : Vec.Mat K N)) := by
  have hdet : Matrix.GeneralLinearGroup.det (a * g⁻¹ * b) =
      Matrix.GeneralLinearGroup.det (a * b) * (Matrix.GeneralLinearGroup.det g)⁻¹ := by
    simp only [map_mul, map_inv]; exact mul_right_comm _ _ _
  have hs := lattice_scalar x.χ D (fun σ => by have := hD σ; omega) (Matrix.GeneralLinearGroup.det g)
    (Matrix.GeneralLinearGroup.det (a * b))
  have hσ : ∀ σ, ((g : Vec.Mat K N).map (embIn ℂ_[p] σ)).det =
      embIn ℂ_[p] σ ((Matrix.GeneralLinearGroup.det g : Kˣ) : K) := fun σ => (RingHom.map_det _ _).symm
  have hu : ∀ σ, embIn ℂ_[p] σ ((Matrix.GeneralLinearGroup.det g : Kˣ) : K) ≠ 0 :=
    fun σ => ((Matrix.GeneralLinearGroup.det g).isUnit.map (embIn ℂ_[p] σ)).ne_zero
  have key : (∏ σ, embIn ℂ_[p] σ ((Matrix.GeneralLinearGroup.det g : Kˣ) : K) ^ (integerWeights x.χ σ - D σ).toNat) *
      (∏ σ, embIn ℂ_[p] σ ((Matrix.GeneralLinearGroup.det g : Kˣ) : K) ^ (-(N : ℤ))) =
      ∏ σ, embIn ℂ_[p] σ ((Matrix.GeneralLinearGroup.det g : Kˣ) : K) ^ (integerWeights x.χ σ - D σ - N).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have h1 : ((integerWeights x.χ σ - D σ).toNat : ℤ) = integerWeights x.χ σ - D σ := Int.toNat_of_nonneg (by have := hD σ; omega)
    have h2 : ((integerWeights x.χ σ - D σ - N).toNat : ℤ) = integerWeights x.χ σ - D σ - N := Int.toNat_of_nonneg (by have := hD σ; omega)
    rw [← zpow_natCast, ← zpow_natCast, h1, h2]
    simp only [zpow_sub₀ (hu σ), zpow_neg, div_eq_mul_inv]
  have gen : ∀ A P M X S B W W' : ℂ_[p], A * X = S * (B * W) → W * M = W' → A * P * M * X = S * (B * (W' * P)) := by
    intro A P M X S B W W' h k; rw [← k]; linear_combination (P * M) * h
  have e0 : ((g : Vec.Mat K N)).det = ((Matrix.GeneralLinearGroup.det g : Kˣ) : K) := rfl
  simp only [monom, latticePolynomial, mul_one, hQ, hσ, e0, Finset.prod_mul_distrib]
  rw [hdet]
  exact gen _ _ _ _ _ _ _ _ hs key

end ArtinAllFieldsProofs.AnalyticPairing.Frame
