import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open MvPowerSeries

variable {σ τ Q : Type} [CommRing Q]

theorem pderiv_pderiv (i j : σ) (f : MvPowerSeries σ Q) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  obtain rfl | h := eq_or_ne i j
  · rfl
  ext d
  simp [coeff_pderiv, h, h.symm, add_right_comm d, mul_right_comm]

theorem map_pderiv_eq {Q' : Type} [CommRing Q'] (φ : Q →+* Q') (i : σ) (f : MvPowerSeries σ Q) :
    map φ (pderiv i f) = pderiv i (map φ f) := by
  ext d
  simp [coeff_pderiv]

theorem exists_eq_add_single {d : σ →₀ ℕ} {i : σ} (h : d i ≠ 0) : ∃ e, d = e + Finsupp.single i 1 :=
  ⟨d - Finsupp.single i 1, (Finsupp.sub_add_single_one_cancel h).symm⟩

theorem coeff_X_mul_pderiv (i : σ) (f : MvPowerSeries σ Q) (d : σ →₀ ℕ) :
    coeff d (X i * pderiv i f) = d i • coeff d f := by
  classical
  rw [X_def, coeff_monomial_mul]
  by_cases h : d i = 0
  · simp [h]
  obtain ⟨e, rfl⟩ := exists_eq_add_single h
  simp [coeff_pderiv, mul_comm]

variable [Algebra ℚ Q] (δ : Derivation ℚ Q Q)

theorem exists_eq_C_add_sum [Fintype σ] (f : MvPowerSeries σ Q) :
    ∃ (c : Q) (h : σ → MvPowerSeries σ Q), f = C c + ∑ i, X i * h i := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : MvPowerSeries σ Q, ∀ d, coeff d h = ((d.degree : ℕ) : ℚ)⁻¹ • coeff d f :=
    ⟨fun d => ((d.degree : ℕ) : ℚ)⁻¹ • coeff d f, fun _ => rfl⟩
  refine ⟨coeff 0 f, fun i => pderiv i h, ext fun d => ?_⟩
  simp only [map_add, map_sum, coeff_X_mul_pderiv, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, hh,
    coeff_C]
  split_ifs with hd
  · simp [hd]
  · rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀, zero_add]
    simpa [Finsupp.degree_eq_zero_iff] using hd

def mapLinear (φ : Q →ₗ[ℚ] Q) : MvPowerSeries σ Q →ₗ[ℚ] MvPowerSeries σ Q where
  toFun f d := φ (coeff d f)
  map_add' f h := ext fun d => φ.map_add (coeff d f) (coeff d h)
  map_smul' c f := ext fun d => φ.map_smul c (coeff d f)

theorem coeff_mapLinear (φ : Q →ₗ[ℚ] Q) (f : MvPowerSeries σ Q) (d : σ →₀ ℕ) :
    coeff d (mapLinear φ f) = φ (coeff d f) := rfl

def mapDeriv : Derivation ℚ (MvPowerSeries σ Q) (MvPowerSeries σ Q) :=
  .mk' (mapLinear δ.toLinearMap) fun f h => by
    classical
    rw [smul_eq_mul, smul_eq_mul, mul_comm h]
    ext d
    simp only [coeff_mapLinear, map_add, coeff_mul, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]

@[simp] theorem coeff_mapDeriv (f : MvPowerSeries σ Q) (d : σ →₀ ℕ) :
    coeff d (mapDeriv δ f) = δ (coeff d f) := rfl

@[simp] theorem mapDeriv_C (c : Q) : mapDeriv δ (C c : MvPowerSeries σ Q) = C (δ c) := by
  classical
  ext d
  simp [coeff_C, apply_ite δ]

@[simp] theorem mapDeriv_X (i : σ) : mapDeriv δ (X i : MvPowerSeries σ Q) = 0 := by
  classical
  ext d
  simp [coeff_X, apply_ite δ]

theorem pderiv_mapDeriv (i : σ) (f : MvPowerSeries σ Q) :
    pderiv i (mapDeriv δ f) = mapDeriv δ (pderiv i f) := by
  ext d
  simp [coeff_pderiv, mul_comm]

theorem derivation_subst [Fintype σ] (D : Derivation ℚ (MvPowerSeries τ Q) (MvPowerSeries τ Q))
    (hD : ∀ c, D (C c) = C (δ c)) {a : σ → MvPowerSeries τ Q} (h0 : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries σ Q) :
    D (subst a f) = subst a (mapDeriv δ f) + ∑ i, subst a (pderiv i f) * D (a i) := by
  classical
  have ha := hasSubst_of_constantCoeff_zero h0
  rw [← coe_substAlgHom ha, ← sub_eq_zero]
  have hC (c : Q) : substAlgHom ha (C c) = C c := by rw [coe_substAlgHom, subst_C]
  have hX := substAlgHom_X (R := Q) ha
  generalize substAlgHom (R := Q) ha = s at hC hX
  let E : MvPowerSeries σ Q →+ MvPowerSeries τ Q :=
    .mk' (fun f => D (s f) - (s (mapDeriv δ f) + ∑ i, s (pderiv i f) * D (a i))) fun f h => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
  have EC (c : Q) : E (C c) = 0 := by simp [E, hC, hD]
  have EX (i f) : E (X i * f) = a i * E f := by
    simp [E, hX, add_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, apply_ite s, mul_assoc,
      ← Finset.mul_sum]
    ring
  change E f = 0
  ext d
  induction d using WellFoundedLT.induction generalizing f with | _ d ih =>
  obtain ⟨c, h, rfl⟩ := exists_eq_C_add_sum f
  simp only [map_add, map_sum, EC, EX, map_zero, zero_add, coeff_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e he => ?_
  obtain h1 | h1 := eq_or_ne e.1 0
  · simp [h1, h0]
  · have : e.1 + e.2 = d := by simpa using he
    rw [ih e.2 (this ▸ lt_add_of_pos_left _ (pos_iff_ne_zero.2 h1)), map_zero, mul_zero]

end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
