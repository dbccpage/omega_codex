import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.ScaledPolynomial

open MvPolynomial NumberField
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG

lemma padicComplex_norm_prime₁₃ (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    rw [← PadicComplex.norm_extends']
    congr 1
    simp
  rw [this, Padic.norm_p]

lemma ringOfIntegers_coe_aeval {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (F : Polynomial ℤ) :
    ((Polynomial.aeval θ F : 𝓞 K) : K) = Polynomial.aeval (θ : K) F := by
  show algebraMap (𝓞 K) K (Polynomial.aeval θ F) = _
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1

lemma exists_houseBound {K : Type} [Field K] [NumberField K] (y : 𝓞 K) : ∃ s, HouseBound s y := by
  have h : ∀ σ : K →+* ℂ, ∃ n : ℕ, ‖σ y‖ < 2 ^ n := fun σ => pow_unbounded_of_one_lt _ one_lt_two
  choose n hn using h
  refine ⟨∑ σ, n σ, fun σ => (hn σ).le.trans (pow_le_pow_right₀ one_le_two ?_)⟩
  exact Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)

lemma houseBound_of_le {K : Type} [Field K] {s t : ℕ} {y : 𝓞 K} (h : HouseBound s y) (hst : s ≤ t) : HouseBound t y :=
  fun σ => (h σ).trans (pow_le_pow_right₀ one_le_two hst)

lemma aeval_scale_jet {V S : Type} [CommRing S] [Algebra ℤ (MvPolynomial V S)] (c : S) (a' : V → S) (g : MvPolynomial V ℤ) :
    aeval (fun u => (C c * X u : MvPolynomial V S)) (jt (fun u => c * a' u) g) =
      aeval (fun u => (C c * (C (a' u) + X u) : MvPolynomial V S)) g := by
  rw [jet_eq_aeval_C_add_X]
  induction g using MvPolynomial.induction_on with
  | C k => simp [eq_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp only [aeval_X, map_add, aeval_C, algebraMap_eq, map_mul]
    ring

set_option maxHeartbeats 1000000 in
lemma exists_integral_jet_coeff_embedding_norm_le {K P V : Type} [Field K] [NumberField K] (A : V → MvPolynomial P (𝓞 K)) (Lz s : ℕ)
    (hLz : Lz ≠ 0) (g : MvPolynomial V ℤ) (hg : g.totalDegree ≤ s) (α : V →₀ ℕ) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ (σ : K →+* ℂ) u, sizeL1Norm (fun x : ℂ => ‖x‖) (map (σ.comp (algebraMap (𝓞 K) K)) (A u)) + 1 ≤ B) :
    ∃ E : MvPolynomial P (𝓞 K), map (algebraMap (𝓞 K) K) E =
      C ((Lz : K) ^ s) * (jt (fun u => C ((Lz : K)⁻¹) * map (algebraMap (𝓞 K) K) (A u)) g).coeff α ∧
      ∀ (σ : K →+* ℂ) β, ‖σ (E.coeff β)‖ ≤ (Lz : ℝ) ^ α.degree * (mvPolynomialLength (degreeScaledPolynomial g s Lz) : ℝ) * B ^ s := by
  classical
  have hl0 : (Lz : K) ≠ 0 := Nat.cast_ne_zero.mpr hLz
  set A' : V → MvPolynomial P K := fun u => map (algebraMap (𝓞 K) K) (A u) with hA'
  refine ⟨C ((Lz : 𝓞 K) ^ α.degree) * (jt A (degreeScaledPolynomial g s Lz)).coeff α, ?_, ?_⟩
  · have hT := aeval_scale_jet (C (Lz : K)⁻¹) A' g
    have hm : ((Lz : ℤ) : MvPolynomial V (MvPolynomial P K)) * C (C (Lz : K)⁻¹) = 1 := by
      have e0 : ((Lz : ℤ) : MvPolynomial V (MvPolynomial P K)) = C (C (Lz : K)) := by simp
      rw [e0, ← map_mul, ← map_mul, mul_inv_cancel₀ hl0, map_one, map_one]
    have hh := pow_mul_aeval_eq_aeval_degreeScaledPolynomial g s hg (Lz : ℤ) (C (C (Lz : K)⁻¹)) hm (fun u => C (A' u) + X u)
    rw [← hT] at hh
    have hc := congrArg (fun F : MvPolynomial V (MvPolynomial P K) => F.coeff α) hh
    try simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
    have e1 : ((Lz : ℤ) : MvPolynomial V (MvPolynomial P K)) ^ s = C (C ((Lz : K) ^ s)) := by
      rw [Int.cast_natCast, map_pow, map_pow, map_natCast, map_natCast]
    rw [e1, coeff_C_mul, coeff_aeval_C_mul_X₃] at hc
    have e2 : aeval (fun u => C (A' u) + X u) (degreeScaledPolynomial g s Lz) = jt A' (degreeScaledPolynomial g s Lz) :=
      (jet_eq_aeval_C_add_X _ _).symm
    rw [e2, ← map_jet_eq_jet_comp, coeff_map] at hc
    rw [map_mul, map_C, ← hc]
    simp only [map_pow, map_natCast, eq_natCast, hA']
    have hk' : ((Lz : MvPolynomial P K)) ^ α.degree * (C (Lz : K)⁻¹) ^ α.degree = 1 := by
      rw [← map_natCast (C : K →+* MvPolynomial P K), ← mul_pow, ← map_mul, mul_inv_cancel₀ hl0, map_one, one_pow]
    linear_combination ((Lz : MvPolynomial P K) ^ s *
      (jt (fun u => C (Lz : K)⁻¹ * map (algebraMap (𝓞 K) K) (A u)) g).coeff α) * hk'
  · intro σ β
    set σ' : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K)
    have h₂ : isSizeFunction (sizeL1Norm (V := V) (sizeL1Norm (V := P) (fun x : ℂ => ‖x‖))) :=
      isSizeFunction_sizeL1Norm (isSizeFunction_sizeL1Norm isSizeFunction_complex_norm)
    have h₁ : isSizeFunction (sizeL1Norm (V := P) (fun x : ℂ => ‖x‖)) := isSizeFunction_sizeL1Norm isSizeFunction_complex_norm
    have hE : σ ((C ((Lz : 𝓞 K) ^ α.degree) * (jt A (degreeScaledPolynomial g s Lz)).coeff α).coeff β : 𝓞 K) =
        (Lz : ℂ) ^ α.degree * (((jt (fun u => map σ' (A u)) (degreeScaledPolynomial g s Lz)).coeff α).coeff β) := by
      rw [← map_jet_eq_jet_comp, coeff_map, coeff_map, coeff_C_mul]
      simp [σ']
    rw [hE, norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine ((coeff_le_sizeL1Norm isSizeFunction_complex_norm _ β).trans (coeff_le_sizeL1Norm h₁ _ α)).trans ?_
    rw [jet_eq_aeval_C_add_X]
    refine isSizeFunction_aeval_le_length_mul_pow h₂ _ _ B s hB1 (fun u => ?_) ((totalDegree_degreeScaledPolynomial_le g s Lz).trans hg)
    refine (h₂.add _ _).trans ?_
    rw [sizeL1Norm_C h₁.zero, sizeL1Norm_X h₁.zero, ← C_1, sizeL1Norm_C (by simp)]
    simpa using hB σ u

lemma padic_norm_jet_coeff_sub_le {K P V : Type} [Field K] {p : ℕ} [Fact p.Prime] (io : K →+* ℂ_[p])
    (a : V → MvPolynomial P K) (w : V → MvPowerSeries P ℂ_[p]) (o' : P → ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (ha : ∀ u β, (∀ i, β i < o' i) → ‖io ((a u).coeff β)‖ ≤ B)
    (hw : ∀ u β, (∀ i, β i < o' i) → ‖MvPowerSeries.coeff β (w u)‖ ≤ B)
    (hd : ∀ u β, (∀ i, β i < o' i) → ‖io ((a u).coeff β) - MvPowerSeries.coeff β (w u)‖ ≤ δ)
    (g : MvPolynomial V ℤ) (s : ℕ) (hg : g.totalDegree ≤ s) (α : V →₀ ℕ) (β : P →₀ ℕ) (hβ : ∀ i, β i < o' i) :
    ‖io (((jt a g).coeff α).coeff β) - MvPowerSeries.coeff β ((jt w g).coeff α)‖ ≤ δ * B ^ s := by
  set ρ : MvPolynomial P K →+* MvPowerSeries P ℂ_[p] := coeToMvPowerSeries.ringHom.comp (map io) with hρ
  have h1 : io (((jt a g).coeff α).coeff β) = MvPowerSeries.coeff β ((jt (fun u => ρ (a u)) g).coeff α) := by
    rw [← map_jet_eq_jet_comp ρ, coeff_map, coeff_coeToMvPowerSeries_comp_map]
  have hps := isUltrametricSizeFamily_seriesSmallBelow (F := ℂ_[p]) o'
  have hum := isUltrametricSizeFamily_coefficientsSatisfySize (V := V) hps
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  rw [h1, jet_eq_aeval_C_add_X, jet_eq_aeval_C_add_X, ← map_sub, ← MvPolynomial.coeff_sub]
  exact isUltrametricSizeFamily_aeval_sub_aeval hum hB hδ (x := fun u => C (ρ (a u)) + X u) (x' := fun u => C (w u) + X u)
    (fun u => hum.add (coefficientsSatisfySize_C hps hB0 fun β hβ => by rw [coeff_coeToMvPowerSeries_comp_map]; exact ha u β hβ)
      (hum.mono hB (coefficientsSatisfySize_X hps u)))
    (fun u => hum.add (coefficientsSatisfySize_C hps hB0 fun β hβ => hw u β hβ) (hum.mono hB (coefficientsSatisfySize_X hps u)))
    (fun u => by
      rw [show C (ρ (a u)) + X u - (C (w u) + X u) = (C (ρ (a u) - w u) : MvPolynomial V (MvPowerSeries P ℂ_[p])) by
        rw [map_sub]; ring]
      exact coefficientsSatisfySize_C hps hδ fun β hβ => by rw [map_sub, coeff_coeToMvPowerSeries_comp_map]; exact hd u β hβ)
    g s hg α β hβ

lemma weightedMonomialCount_jet_coeff_le {K P V : Type} [Field K] (a : V → MvPolynomial P K) (W : ℝ) (hW1 : 1 ≤ W)
    (hW : ∀ u, weightedMonomialCount (a u) + 1 ≤ W) (g : MvPolynomial V ℤ) (s : ℕ) (hg : g.totalDegree ≤ s) (α : V →₀ ℕ) :
    weightedMonomialCount ((jt a g).coeff α) ≤ (mvPolynomialLength g : ℝ) * W ^ s := by
  have h₂ : isSizeFunction (sizeL1Norm (V := V) (weightedMonomialCount (P := P) (R := K))) := isSizeFunction_sizeL1Norm isSizeFunction_weightedMonomialCount
  refine (coeff_le_sizeL1Norm isSizeFunction_weightedMonomialCount _ α).trans ?_
  rw [jet_eq_aeval_C_add_X]
  refine isSizeFunction_aeval_le_length_mul_pow h₂ _ _ W s hW1 (fun u => ?_) hg
  refine (h₂.add _ _).trans ?_
  rw [sizeL1Norm_C isSizeFunction_weightedMonomialCount.zero, sizeL1Norm_X isSizeFunction_weightedMonomialCount.zero]
  have := weightedMonomialCount_C_le (P := P) (1 : K)
  rw [C_1] at this
  linarith [hW u]

end MumfordTateTateForms.LU.S
