import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.CauchyExponentialSums
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.Polynomials.HomogeneousPowerSeries
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.WeightedDegree

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem jet_poly {ι : Type} [Fintype ι] (o : ι) {κ e : ℕ} (A : Fin κ → MvPolynomial (ι ⊕ Fin g) ℤ) (hA : ∀ k, (A k).IsHomogeneous e) :
    ∃ C₁, ∀ C ≥ C₁, ∀ (a : Fin κ →₀ ℕ) (d : Fin (g + g) →₀ ℕ) (W : ℕ), a.degree + d.degree < W → ∃ F : MvPolynomial (ι × (Fin g →₀ ℕ)) ℤ,
      F.IsHomogeneous (C * W) ∧ (∀ μ ∈ F.support, (μ.sum fun v m => m * v.2.degree) ≤ C₁ * W) ∧
      ∑ μ ∈ F.support, |F.coeff μ| ≤ (W + 1) ^ (C₁ * W) ∧ ∀ G : ι → (Fin g → ℂ) → ℂ, (∀ i, AnalyticOnNhd ℂ (G i) Set.univ) → G o 0 ≠ 0 →
        MvPolynomial.aeval (fun v : ι × (Fin g →₀ ℕ) => ((∏ i, (v.2 i).factorial : ℕ) * MvPowerSeries.coeff v.2 (tc (G v.1)) : ℂ)) F =
          G o 0 ^ (C * W) * W.factorial * MvPowerSeries.coeff d (tc fun δ : Fl g => ∏ k, (MvPolynomial.aeval
            (Sum.elim (fun i => G i fun k => δ (k.castAdd g)) fun k => pd k (G o) (fun k => δ (k.castAdd g)) -
              δ (k.natAdd g) * G o fun k => δ (k.castAdd g)) (A k) / (G o fun k => δ (k.castAdd g)) ^ e) ^ a k) := by
  obtain ⟨φ, hφd⟩ : ∃ φ : ι ⊕ Fin g → MvPolynomial (ChainRuleVariable ι g) ℤ, φ = Sum.elim
      (fun i => MvPolynomial.X (Sum.inl (i, 0))) (fun k => MvPolynomial.X (Sum.inl (o, Finsupp.single k 1)) -
        MvPolynomial.X (Sum.inr k) * MvPolynomial.X (Sum.inl (o, 0))) := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : Fin κ → MvPolynomial (ChainRuleVariable ι g) ℤ, P = fun k => MvPolynomial.bind₁ φ (A k) :=
    ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℕ, B₀ = ∑ k, (MvPolynomialL1Norm (P k)).toNat := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ, b₀ = ∑ k, ∑ s ∈ (P k).support, Finsupp.weight DerivativeCountWeight s := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℕ, D₀ = ∑ k, ∑ s ∈ (P k).support, Finsupp.weight (1 : ChainRuleVariable ι g → ℕ) s :=
    ⟨_, rfl⟩
  have hφ : ∀ v, MvPolynomial.IsWeightedHomogeneous JetVariableDegree (φ v) ((1 : ι ⊕ Fin g → ℕ) v) := by
    rintro (i | k)
    · simpa [hφd, JetVariableDegree] using
        MvPolynomial.isWeightedHomogeneous_X ℤ (JetVariableDegree (ι := ι) (g := g)) (Sum.inl (i, 0))
    · have a1 := MvPolynomial.isWeightedHomogeneous_X ℤ (JetVariableDegree (ι := ι) (g := g))
        (Sum.inl (o, Finsupp.single k 1))
      have a2 := (MvPolynomial.isWeightedHomogeneous_X ℤ (JetVariableDegree (ι := ι) (g := g)) (Sum.inr k)).mul
        (MvPolynomial.isWeightedHomogeneous_X ℤ (JetVariableDegree (ι := ι) (g := g)) (Sum.inl (o, 0)))
      have w1 : (JetVariableDegree (ι := ι) (g := g) (Sum.inl (o, Finsupp.single k 1)) : ℕ) = 1 := rfl
      have w2 : (JetVariableDegree (ι := ι) (g := g) (Sum.inl (o, 0)) : ℕ) = 1 := rfl
      have w3 : (JetVariableDegree (Sum.inr k : ChainRuleVariable ι g) : ℕ) = 0 := rfl
      rw [w1] at a1
      rw [w2, w3, zero_add] at a2
      simpa [hφd] using a1.sub a2
  have hPh : ∀ k, MvPolynomial.IsWeightedHomogeneous JetVariableDegree (P k) e := fun k => by
    rw [hPd]; exact isWeightedHomogeneous_bind φ hφ (hA k)
  have hP1 : ∀ k, MonomialWeightLe 1 D₀ (P k) := fun k s hs => by
    rw [hD₀]
    exact (Finset.single_le_sum (f := fun s => Finsupp.weight (1 : ChainRuleVariable ι g → ℕ) s)
      (fun _ _ => Nat.zero_le _) hs).trans (Finset.single_le_sum
        (f := fun k => ∑ s ∈ (P k).support, Finsupp.weight (1 : ChainRuleVariable ι g → ℕ) s)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hP2 : ∀ k, MonomialWeightLe DerivativeCountWeight b₀ (P k) := fun k s hs => by
    rw [hb₀]
    exact (Finset.single_le_sum (f := fun s => Finsupp.weight DerivativeCountWeight s)
      (fun _ _ => Nat.zero_le _) hs).trans (Finset.single_le_sum
        (f := fun k => ∑ s ∈ (P k).support, Finsupp.weight DerivativeCountWeight s)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hPl : ∀ k, MvPolynomialL1Norm (P k) ≤ B₀ := fun k => by
    have h1 : ((MvPolynomialL1Norm (P k)).toNat : ℤ) = MvPolynomialL1Norm (P k) := Int.toNat_of_nonneg (mvPolynomialL1Norm_nonneg _)
    have h2 : (MvPolynomialL1Norm (P k)).toNat ≤ B₀ := by
      rw [hB₀]
      exact Finset.single_le_sum (f := fun k => (MvPolynomialL1Norm (P k)).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    rw [← h1]; exact_mod_cast h2
  refine ⟨B₀ + b₀ + D₀ + e + 6, fun C hC a d W hW => ?_⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℕ, A' = ∑ k, a k := ⟨_, rfl⟩
  have ha : a.degree = A' := by rw [hA']; exact Finsupp.degree_eq_sum a
  obtain ⟨D', hD'⟩ : ∃ D' : ℕ, D' = d.degree := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L : List (Fin (g + g)), L = d.toMultiset.toList := ⟨_, rfl⟩
  have hL : L.length = D' := by
    rw [hLd, Multiset.length_toList, Finsupp.card_toMultiset, hD', Finsupp.degree_apply]; rfl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = e * A' := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : MvPolynomial (ChainRuleVariable ι g) ℤ, N₀ = ∏ k, P k ^ a k := ⟨_, rfl⟩
  have h0 : MvPolynomial.IsWeightedHomogeneous JetVariableDegree N₀ m := by
    have := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun k => P k ^ a k) (fun k => a k • e)
      fun k _ => (hPh k).pow (a k)
    have e1 : ∑ k, a k • e = m := by
      rw [hm, hA', Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]
    rwa [e1, ← hN₀] at this
  have h1 : MonomialWeightLe 1 (D₀ * A') N₀ := by
    have := monomialWeightLe_prod Finset.univ (fun k => P k ^ a k) (fun k => a k * D₀)
      fun k _ => monomialWeightLe_pow (hP1 k) (a k)
    rwa [← Finset.sum_mul, mul_comm, ← hA', ← hN₀] at this
  have h2 : MonomialWeightLe DerivativeCountWeight (b₀ * A') N₀ := by
    have := monomialWeightLe_prod Finset.univ (fun k => P k ^ a k) (fun k => a k * b₀)
      fun k _ => monomialWeightLe_pow (hP2 k) (a k)
    rwa [← Finset.sum_mul, mul_comm, ← hA', ← hN₀] at this
  have hl : MvPolynomialL1Norm N₀ ≤ (B₀ : ℤ) ^ A' := by
    rw [hN₀]
    refine (mvPolynomialL1Norm_prod_le _ _).trans ?_
    rw [hA', ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun k _ => mvPolynomialL1Norm_nonneg _) fun k _ =>
      (mvPolynomialL1Norm_pow_le _ _).trans (pow_le_pow_left₀ (mvPolynomialL1Norm_nonneg _) (hPl k) _)
  have hAW : A' ≤ W := by omega
  have hDW : D' ≤ W := by omega
  have hW1 : 1 ≤ W := by omega
  have inv := iteratedDerivativeNumerator_weight_le o N₀ m (D₀ * A') (b₀ * A') h0 h1 h2 L
  rw [hL] at inv
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = D₀ + e + 2 := ⟨_, rfl⟩
  have hK : D₀ * A' + m + 2 * L.length ≤ K₀ * W := by
    rw [hL, hm, hK₀]
    have := Nat.mul_le_mul_left D₀ hAW
    have := Nat.mul_le_mul_left e hAW
    nlinarith
  have hNl := l1Norm_iteratedDerivativeNumerator_le o N₀ m (D₀ * A') (b₀ * A') h0 h1 h2 ((B₀ : ℤ) ^ A') hl (K₀ * W) L hK
  rw [hL] at hNl
  obtain ⟨ψ, hψd⟩ : ∃ ψ : ChainRuleVariable ι g → MvPolynomial (ι × (Fin g →₀ ℕ)) ℤ,
    ψ = Sum.elim MvPolynomial.X (fun _ => 0) := ⟨_, rfl⟩
  have hψ : ∀ v, MvPolynomial.IsWeightedHomogeneous (1 : ι × (Fin g →₀ ℕ) → ℕ) (ψ v) (JetVariableDegree v) := by
    rintro (x | k)
    · simpa [hψd, JetVariableDegree] using MvPolynomial.isWeightedHomogeneous_X ℤ (1 : ι × (Fin g →₀ ℕ) → ℕ) x
    · rw [hψd]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  have hψ2 : ∀ v, MonomialWeightLe (fun v : ι × (Fin g →₀ ℕ) => v.2.degree) (DerivativeCountWeight v) (ψ v) := by
    rintro (x | k)
    · rw [hψd]; exact monomialWeightLe_X (w := fun v : ι × (Fin g →₀ ℕ) => v.2.degree) x
    · rw [hψd]; exact monomialWeightLe_zero _
  have hψl : ∀ v, MvPolynomialL1Norm (ψ v) ≤ 1 := by
    rintro (x | k)
    · rw [hψd]; exact (mvPolynomialL1Norm_X x).le
    · simp [hψd, MvPolynomialL1Norm]
  have hdvd : ∏ k, (d k).factorial ∣ W.factorial :=
    (Nat.prod_factorial_dvd_factorial_sum Finset.univ d).trans
      (Nat.factorial_dvd_factorial (by rw [← Finsupp.degree_eq_sum]; omega))
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = W.factorial / ∏ k, (d k).factorial := ⟨_, rfl⟩
  have hmW : m + D' ≤ C * W := by
    have e1 : e * A' + D' ≤ (e + 1) * W := by nlinarith
    have e2 : (e + 1) * W ≤ C * W := Nat.mul_le_mul_right W (by omega)
    omega
  refine ⟨MvPolynomial.C (c : ℤ) * MvPolynomial.X (o, 0) ^ (C * W - (m + D')) *
    MvPolynomial.bind₁ ψ (IteratedDerivativeNumerator o N₀ m L), ?_, ?_, ?_, ?_⟩
  · show MvPolynomial.IsWeightedHomogeneous 1 _ (C * W)
    have a1 := ((MvPolynomial.isWeightedHomogeneous_X ℤ (1 : ι × (Fin g →₀ ℕ) → ℕ) (o, 0)).pow
      (C * W - (m + D'))).C_mul (c : ℤ)
    have a2 : MvPolynomial.IsWeightedHomogeneous 1 (MvPolynomial.bind₁ ψ (IteratedDerivativeNumerator o N₀ m L)) (m + D') :=
      isWeightedHomogeneous_bind ψ hψ inv.1
    have a3 := a1.mul a2
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at a3
    rwa [Nat.sub_add_cancel hmW] at a3
  · intro μ hμ
    have a1 := monomialWeightLe_mul (monomialWeightLe_mul (monomialWeightLe_C (w := fun v : ι × (Fin g →₀ ℕ) => v.2.degree) (c : ℤ))
      (monomialWeightLe_pow (monomialWeightLe_X (w := fun v : ι × (Fin g →₀ ℕ) => v.2.degree) (o, 0)) (C * W - (m + D'))))
      (monomialWeightLe_bind ψ hψ2 inv.2.2)
    have a2 := a1 μ hμ
    have a3 : (μ.sum fun v m => m * v.2.degree) = Finsupp.weight (fun v : ι × (Fin g →₀ ℕ) => v.2.degree) μ := by
      simp [Finsupp.weight_apply, smul_eq_mul]
    rw [a3]
    refine a2.trans ?_
    simp only [map_zero, mul_zero, zero_add]
    nlinarith
  · show MvPolynomialL1Norm _ ≤ _
    have a1 : MvPolynomialL1Norm (MvPolynomial.C (c : ℤ) * MvPolynomial.X ((o, 0) : ι × (Fin g →₀ ℕ)) ^ (C * W - (m + D'))) ≤ c := by
      refine (mvPolynomialL1Norm_mul_le _ _).trans ?_
      rw [mvPolynomialL1Norm_C, abs_of_nonneg (Nat.cast_nonneg _)]
      have b1 := (mvPolynomialL1Norm_pow_le (MvPolynomial.X ((o, 0) : ι × (Fin g →₀ ℕ))) (C * W - (m + D')))
      rw [mvPolynomialL1Norm_X, one_pow] at b1
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) b1
    have a2 : MvPolynomialL1Norm (MvPolynomial.bind₁ ψ (IteratedDerivativeNumerator o N₀ m L)) ≤ MvPolynomialL1Norm (IteratedDerivativeNumerator o N₀ m L) :=
      mvPolynomialL1Norm_bind_le ψ hψl _
    have a3 := mul_pow_mul_pow_le_succ_pow W c B₀ A' K₀ D' hW1 (by rw [hc]; exact Nat.div_le_self _ _) hAW hDW
    have a4 : MvPolynomialL1Norm (MvPolynomial.C (c : ℤ) * MvPolynomial.X ((o, 0) : ι × (Fin g →₀ ℕ)) ^ (C * W - (m + D')) *
        MvPolynomial.bind₁ ψ (IteratedDerivativeNumerator o N₀ m L)) ≤ (c : ℤ) * ((B₀ : ℤ) ^ A' * ((K₀ * W : ℕ) : ℤ) ^ D') :=
      (mvPolynomialL1Norm_mul_le _ _).trans (mul_le_mul a1 (a2.trans hNl) (mvPolynomialL1Norm_nonneg _) (Nat.cast_nonneg _))
    refine a4.trans ?_
    have a5 : (c : ℤ) * ((B₀ : ℤ) ^ A' * ((K₀ * W : ℕ) : ℤ) ^ D') ≤ (((W + 1) ^ ((B₀ + K₀ + 2) * W) : ℕ) : ℤ) := by
      exact_mod_cast a3
    refine a5.trans ?_
    push_cast
    exact pow_le_pow_right₀ (by omega) (Nat.mul_le_mul_right W (by omega))
  · intro G hGa hG0
    have hG : ∀ i z, AnalyticAt ℂ (G i) z := fun i z => hGa i z (Set.mem_univ z)
    have htc : ∀ (F : (Fin g → ℂ) → ℂ) (α : Fin g →₀ ℕ), MvPowerSeries.coeff α (tc F) =
        (α.toMultiset.toList.foldr partialDerivAt F) 0 / ∏ k, ((α k).factorial : ℂ) := fun _ _ => rfl
    have htc2 : ∀ (F : Fl g → ℂ) (α : Fin (g + g) →₀ ℕ), MvPowerSeries.coeff α (tc F) =
        (α.toMultiset.toList.foldr partialDerivAt F) 0 / ∏ k, ((α k).factorial : ℂ) := fun _ _ => rfl
    have ht : ∀ v : ι × (Fin g →₀ ℕ), ((∏ i, (v.2 i).factorial : ℕ) * MvPowerSeries.coeff v.2 (tc (G v.1)) : ℂ) =
        IteratedPartialDerivative v.2 (G v.1) 0 := by
      intro v
      rw [htc]
      push_cast
      have : (∏ i, ((v.2 i).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [mul_div_assoc', mul_div_cancel_left₀ _ this]
      rfl
    simp only [ht]
    have hev0 : ∀ N, MvPolynomial.aeval (fun v : ι × (Fin g →₀ ℕ) => IteratedPartialDerivative v.2 (G v.1) 0)
        (MvPolynomial.bind₁ ψ N) = ChainRulePolynomialEval G N 0 := by
      intro N
      rw [MvPolynomial.aeval_bind₁, ChainRulePolynomialEval]
      have e : (fun i => MvPolynomial.aeval (fun v : ι × (Fin g →₀ ℕ) => IteratedPartialDerivative v.2 (G v.1) 0) (ψ i)) =
          fun v => ChainRuleVariableValue G v 0 := by
        funext v
        rcases v with x | k
        · simp [hψd, ChainRuleVariableValue]
        · simp [hψd, ChainRuleVariableValue]
      rw [e]
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hev0, algebraMap_int_eq,
      eq_intCast, Int.cast_natCast, iteratedPartialDerivative_zero, map_natCast]
    have h00 : G o (FirstCoordinatesProjection g 0) ≠ 0 := by rwa [map_zero]
    rw [htc2, ← hLd, foldr_partialDeriv_eq_numerator_div_pow G hG o N₀ m _ ?_ L 0 h00, map_zero, hL]
    · have hcW : (c : ℂ) * ∏ k, ((d k).factorial : ℂ) = W.factorial := by
        have := Nat.div_mul_cancel hdvd
        rw [← hc] at this
        exact_mod_cast this
      have hpow : G o 0 ^ (C * W) = G o 0 ^ (C * W - (m + D')) * G o 0 ^ (m + D') := by
        rw [← pow_add, Nat.sub_add_cancel hmW]
      have hpr : (∏ k, ((d k).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have alg : ∀ (c' G0 E Pr : ℂ) (r s : ℕ), G0 ≠ 0 → Pr ≠ 0 →
          c' * G0 ^ r * E = G0 ^ r * G0 ^ s * (c' * Pr) * (E / G0 ^ s / Pr) := by
        intro c' G0 E Pr r s h1 h2
        have h3 : G0 ^ s ≠ 0 := pow_ne_zero _ h1
        field_simp
      rw [hpow, ← hcW]
      have hl := alg (c : ℂ) (G o 0) (ChainRulePolynomialEval G (IteratedDerivativeNumerator o N₀ m L) 0) (∏ k, ((d k).factorial : ℂ))
        (C * W - (m + D')) (m + D') hG0 hpr
      exact hl
    · intro δ
      have e3 : ∀ k, ChainRulePolynomialEval G (P k) δ = MvPolynomial.aeval (Sum.elim (fun i => G i fun k => δ (Fin.castAdd g k))
          fun k => pd k (G o) (fun k => δ (Fin.castAdd g k)) - δ (Fin.natAdd g k) * G o fun k => δ (Fin.castAdd g k))
          (A k) := by
        intro k
        rw [hPd, ChainRulePolynomialEval, MvPolynomial.aeval_bind₁]
        have e : (fun i => MvPolynomial.aeval (fun v => ChainRuleVariableValue G v δ) (φ i)) =
            Sum.elim (fun i => G i fun k => δ (Fin.castAdd g k)) fun k => pd k (G o) (fun k => δ (Fin.castAdd g k)) -
              δ (Fin.natAdd g k) * G o fun k => δ (Fin.castAdd g k) := by
          funext v
          rcases v with i | k'
          · simp [hφd, ChainRuleVariableValue, iteratedPartialDerivative_zero, firstCoordinatesProjection_apply]
          · simp [hφd, ChainRuleVariableValue, iteratedPartialDerivative_zero, iteratedPartialDerivative_single, firstCoordinatesProjection_apply]
            rfl
        rw [e]
      have e2 : ChainRulePolynomialEval G N₀ δ = ∏ k, ChainRulePolynomialEval G (P k) δ ^ a k := by
        rw [hN₀]; simp only [ChainRulePolynomialEval, map_prod, map_pow]
      rw [e2, firstCoordinatesProjection_apply]
      simp only [e3]
      rw [hm, hA', Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      simp only [div_pow, Finset.prod_div_distrib, ← pow_mul]

end MumfordTateTateForms.LG
