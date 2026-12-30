import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.NormalisingFactor

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι]
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem exists_thetaSystem_normalisedThetaFunction [NumberField K] (Θ : Klein K n g ι Rel) (hn : n ≠ 0) (hJ : Θ.Jets) :
    ∃ (X : GalRep K n) (T : ThetaSystem₂ X g ι), T.o = Θ.o ∧ T.Y = normalisedThetaFunction Θ ∧ ∀ (γ : ℂ ≃ₐ[K] ℂ) (N : ℕ), N ≠ 0 →
      ∃ U, Rel γ.toRingEquiv N U ∧ U.map (Int.cast : ℤ → ZMod N) = X.r N γ := by
  classical
  obtain ⟨X, hchi, hrep⟩ := Θ.exists_rep hn
  obtain ⟨hJ1, hJ2⟩ := hJ
  choose W hW using hJ1
  choose H hH using hJ2
  choose pp qq κ hp hq hrie using Θ.riemannTheta₂
  choose ej ue hev using Θ.even
  choose Nu hNu using Θ.null
  have hK := klein_theta_zero_mem₂ Θ
  have hd : ∀ i j, (Θ.θ (pp i j) 0 * Θ.θ (qq i j) 0)⁻¹ ∈ K := fun i j =>
    K.inv_mem (K.mul_mem (hK _) (hK _))
  have hσ : ∀ γ : ℂ ≃ₐ[K] ℂ, ∀ z ∈ K, γ.toRingEquiv z = z := fun γ z hz => γ.commutes ⟨z, hz⟩
  refine ⟨X, {
      o := Θ.o, Y := normalisedThetaFunction Θ, an := analyticOnNhd_normalisedThetaFunction Θ, E := Θ.E, per := ?_, per_o := ?_,
      W := W, wr := ?_, H := H, hs := ?_,
      B := fun i j p q r s => ∑ u, if ej u = s then κ i j p q r u * ue u * ⟨_, hd i j⟩ else 0,
      fe := ?_, Nu := Nu, null := ?_, shift := ?_, law := ?_, nz := ?_, ne := ?_, inj := ?_,
      chi := hchi }, rfl, rfl, ?_⟩
  ·
    intro i l x b
    obtain ⟨ε, -, h8, h⟩ := Θ.per i (8 • l)
    have hε : ε = 1 := h8 fun a => ⟨l a, by simp⟩
    rw [normalisedThetaFunction_quasi_periodic Θ i _ ε h x b, hε, integralBilinForm_eight_smul_right, one_mul,
      show (Real.pi : ℂ) * I * (8 * IntMatrixBilinearForm Θ.E x (zc l)) = 8 * Real.pi * I * IntMatrixBilinearForm Θ.E x (zc l) by ring]
  ·
    intro l
    obtain ⟨ε, hε1, -, h⟩ := Θ.per Θ.o l
    exact ⟨ε, hε1, fun x b => normalisedThetaFunction_quasi_periodic Θ Θ.o _ ε h x b⟩
  ·
    intro k i j x b
    rw [partialDeriv_normalisedThetaFunction, partialDeriv_normalisedThetaFunction]
    simp only [normalisedThetaFunction]
    calc _ = exp (normalisingExponent Θ.P Θ.η x b) ^ 2 * (pd k (Θ.θ i) (Θ.P *ᵥ x + b) * Θ.θ j (Θ.P *ᵥ x + b)
          - Θ.θ i (Θ.P *ᵥ x + b) * pd k (Θ.θ j) (Θ.P *ᵥ x + b)) := by ring
      _ = _ := by
        rw [hW k i j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  ·
    intro k l x b
    rw [partialDeriv_two_normalisedThetaFunction, partialDeriv_normalisedThetaFunction, partialDeriv_normalisedThetaFunction]
    simp only [normalisedThetaFunction]
    calc _ = exp (normalisingExponent Θ.P Θ.η x b) ^ 2 * (Θ.θ Θ.o (Θ.P *ᵥ x + b)
          * pd k (pd l (Θ.θ Θ.o)) (Θ.P *ᵥ x + b)
          - pd k (Θ.θ Θ.o) (Θ.P *ᵥ x + b) * pd l (Θ.θ Θ.o) (Θ.P *ᵥ x + b)) := by ring
      _ = _ := by
        rw [hH k l, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  ·
    intro i j x x' b b'
    have hE : exp (normalisingExponent Θ.P Θ.η (x + x') (b + b')) * exp (normalisingExponent Θ.P Θ.η (x - x') (b - b'))
        = exp (normalisingExponent Θ.P Θ.η x b) ^ 2 * exp (normalisingExponent Θ.P Θ.η x' b') ^ 2 := by
      simp only [pow_two, ← exp_add]
      congr 1
      linear_combination normalisingExponent_parallelogram Θ.P Θ.η x x' b b'
    have hz1 : Θ.P *ᵥ (x + x') + (b + b') = (Θ.P *ᵥ x + b) + (Θ.P *ᵥ x' + b') := by
      rw [mulVec_add]; abel
    have hz2 : Θ.P *ᵥ (x - x') + (b - b') = (Θ.P *ᵥ x + b) - (Θ.P *ᵥ x' + b') := by
      rw [mulVec_sub]; abel
    have key := hsys_key Θ.θ i j (pp i j) (qq i j) (fun r s t u => (κ i j r s t u : ℂ)) ej
      (fun u => (ue u : ℂ)) (Θ.θ (pp i j) 0 * Θ.θ (qq i j) 0)⁻¹
      (inv_mul_cancel₀ (mul_ne_zero (hp i j) (hq i j))) hev (hrie i j)
      (Θ.P *ᵥ x + b) (Θ.P *ᵥ x' + b')
    have e2 : ∀ p q r s, ((∑ u, if ej u = s then κ i j p q r u * ue u * (⟨_, hd i j⟩ : K)
        else 0 : K) : ℂ) = ∑ u, if ej u = s then (κ i j p q r u : ℂ) * (ue u : ℂ)
          * (Θ.θ (pp i j) 0 * Θ.θ (qq i j) 0)⁻¹ else 0 := fun p q r s => by
      rw [coe_sum_ite_eq_fibre]; rfl
    simp only [normalisedThetaFunction, e2]
    rw [hz1, hz2]
    calc _ = (exp (normalisingExponent Θ.P Θ.η (x + x') (b + b')) * exp (normalisingExponent Θ.P Θ.η (x - x') (b - b')))
          * (Θ.θ i ((Θ.P *ᵥ x + b) + (Θ.P *ᵥ x' + b'))
            * Θ.θ j ((Θ.P *ᵥ x + b) - (Θ.P *ᵥ x' + b'))) := by ring
      _ = _ := by
        rw [hE, key]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  ·
    intro i x b
    simp only [normalisedThetaFunction]
    have hx : Θ.P *ᵥ (x + x) + (b + b) = (Θ.P *ᵥ x + b) + (Θ.P *ᵥ x + b) := by
      rw [mulVec_add]; abel
    rw [hx, normalisingExponent_add_self, exp_four_mul_eq_pow, mul_pow, hNu i (Θ.P *ᵥ x + b), Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  ·
    intro a
    obtain ⟨Ei, hEi⟩ : ∃ Ei : Matrix (Fin n) (Fin n) ℤ, Θ.E * Ei = 1 :=
      ⟨Θ.E⁻¹, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp Θ.unit)⟩
    obtain ⟨ε, hε1, -, h⟩ := Θ.per Θ.o (Ei *ᵥ Pi.single a 1)
    refine ⟨Θ.P *ᵥ zc (Ei *ᵥ Pi.single a 1), ε * exp ((1 / 2 : ℂ) *
      ((Θ.η *ᵥ zc (Ei *ᵥ Pi.single a 1)) ⬝ᵥ (Θ.P *ᵥ zc (Ei *ᵥ Pi.single a 1)))), ?_, fun x => ?_⟩
    · refine mul_ne_zero ?_ (exp_ne_zero _)
      rintro rfl
      simp at hε1
    · have hEl : ∀ i, ∑ j, (Θ.E i j : ℂ) * ((Ei *ᵥ Pi.single a 1) j : ℂ)
          = if i = a then 1 else 0 := by
        intro i
        have h2 : Θ.E *ᵥ (Ei *ᵥ Pi.single a 1) = Pi.single a 1 := by
          rw [Matrix.mulVec_mulVec, hEi, Matrix.one_mulVec]
        generalize Ei *ᵥ Pi.single a 1 = v at h2 ⊢
        have h1 := congrFun h2 i
        simp only [mulVec, dotProduct, Pi.single_apply] at h1
        exact_mod_cast h1
      have hEf : IntMatrixBilinearForm Θ.E x (zc (Ei *ᵥ Pi.single a 1)) = x a := by
        simp only [IntMatrixBilinearForm, zc, mul_assoc, ← Finset.mul_sum, hEl]
        simp
      have hexp : normalisingExponent Θ.P Θ.η x (Θ.P *ᵥ zc (Ei *ᵥ Pi.single a 1))
          + (Θ.η *ᵥ zc (Ei *ᵥ Pi.single a 1)) ⬝ᵥ (Θ.P *ᵥ x
            + (1 / 2 : ℂ) • Θ.P *ᵥ zc (Ei *ᵥ Pi.single a 1))
          = (1 / 2 : ℂ) * ((Θ.η *ᵥ zc (Ei *ᵥ Pi.single a 1))
            ⬝ᵥ (Θ.P *ᵥ zc (Ei *ᵥ Pi.single a 1)))
            + 2 * Real.pi * I * x a + normalisingExponent Θ.P Θ.η x 0 := by
        have hl := Θ.leg x (zc (Ei *ᵥ Pi.single a 1))
        rw [hEf] at hl
        simp only [normalisingExponent, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_mulVec,
          dotProduct_zero]
        linear_combination hl
      have e3 := congrArg exp hexp
      simp only [exp_add] at e3
      simp only [normalisedThetaFunction, add_zero]
      rw [h]
      linear_combination (ε * Θ.θ Θ.o (Θ.P *ᵥ x)) * e3
  ·
    intro γ N hN
    obtain ⟨U, -, hl, -⟩ := Θ.law γ.toRingEquiv (hσ γ) N hN
    refine ⟨U, hrep γ N hN U (exists_galois_theta_torsion_eq_mul Θ γ N U hl), fun m i => ?_⟩
    rw [normalisedThetaFunction_apply_zero, normalisedThetaFunction_apply_zero]
    exact hl m i
  ·
    intro x
    obtain ⟨i, hi⟩ := Θ.nz (Θ.P *ᵥ x)
    exact ⟨i, by rw [normalisedThetaFunction_apply_zero]; exact mul_ne_zero (exp_ne_zero _) hi⟩
  ·
    obtain ⟨z, hz⟩ := Θ.ne
    obtain ⟨x, hx⟩ := Θ.onto z
    exact ⟨x, by rw [normalisedThetaFunction_apply_zero, hx]; exact mul_ne_zero (exp_ne_zero _) hz⟩
  ·
    intro N hN m m' c h a
    have hrq : ∀ m : Fin n → ℤ, rq N m = rc (fun i => (m i : ℝ) / N) := fun m => by
      funext i; simp [rq, rc]
    obtain ⟨k, hk⟩ := Θ.inj (fun i => (m i : ℝ) / N) (fun i => (m' i : ℝ) / N)
      (c * exp (-(1 / 2) * ((Θ.η *ᵥ rq N m') ⬝ᵥ (Θ.P *ᵥ rq N m')))
        / exp (-(1 / 2) * ((Θ.η *ᵥ rq N m) ⬝ᵥ (Θ.P *ᵥ rq N m)))) (fun i => by
          have h1 := h i
          rw [normalisedThetaFunction_apply_zero, normalisedThetaFunction_apply_zero] at h1
          rw [← hrq, ← hrq, div_mul_eq_mul_div, eq_div_iff (exp_ne_zero _)]
          linear_combination h1) a
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [← sub_div, div_eq_iff hN'] at hk
    have h3 : m a - m' a = k * N := by exact_mod_cast hk
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-k, by linear_combination -h3⟩
  ·
    intro γ N hN
    obtain ⟨U, hR, hl, -⟩ := Θ.law γ.toRingEquiv (hσ γ) N hN
    exact ⟨U, hR, hrep γ N hN U (exists_galois_theta_torsion_eq_mul Θ γ N U hl)⟩

end MumfordTateTateForms
