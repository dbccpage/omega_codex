import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open MvPolynomial Matrix
open scoped Classical
variable {k : Type} [Field k] {h m : ℕ}

theorem ch1_swap {R : Type} [CommRing R] (A B : Matrix (Fin m ⊕ Fin m) (Fin m) R) :
    (fromCols B A).det = (-1) ^ m * (fromCols A B).det := by
  have e : fromCols B A = fromCols A B * (fromBlocks (1 : Matrix (Fin m) (Fin m) R) 1 0 1 *
      fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 (-1) 1 * fromBlocks (-1 : Matrix (Fin m) (Fin m) R) 1 0 1) := by
    simp [fromBlocks_multiply, fromCols_mul_fromBlocks]
  rw [e]
  simp [det_mul, det_neg, mul_comm]

theorem ch1_poly (N : Fin h → Matrix (Fin m ⊕ Fin m) (Fin m) k) : ∃ F : MvPolynomial (Fin h ⊕ Fin h) k,
    F.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (m, m) ∧
    rename Sum.swap F = (-1) ^ m * F ∧ ∀ a b, e2 F a b = (fromCols (∑ j, a j • N j) (∑ j, b j • N j)).det := by
  let Q : (Fin h → Fin h ⊕ Fin h) → Matrix (Fin m ⊕ Fin m) (Fin m) (MvPolynomial (Fin h ⊕ Fin h) k) :=
    fun s => Matrix.of fun i c => ∑ j, C (N j i c) * X (s j)
  refine ⟨(fromCols (Q Sum.inl) (Q Sum.inr)).det, ?_, ?_, fun a b => ?_⟩
  · rw [det_apply']
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    have e : ((m, m) : ℕ × ℕ) = 0 + ∑ i : Fin m ⊕ Fin m, Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) (fun _ => (0, 1)) i := by
      simp [Fintype.sum_sum_type]
    rw [e]
    refine IsWeightedHomogeneous.mul ?_ (IsWeightedHomogeneous.prod _ _ _ ?_)
    · rw [← map_intCast (C : k →+* MvPolynomial (Fin h ⊕ Fin h) k)]
      exact isWeightedHomogeneous_C _ _
    · rintro (i | i) _
      · refine IsWeightedHomogeneous.sum Finset.univ (fun j => C (N j (σ (Sum.inl i)) i) * X (Sum.inl j)) _ fun j _ => ?_
        exact (isWeightedHomogeneous_X k (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (Sum.inl j)).C_mul _
      · refine IsWeightedHomogeneous.sum Finset.univ (fun j => C (N j (σ (Sum.inr i)) i) * X (Sum.inr j)) _ fun j _ => ?_
        exact (isWeightedHomogeneous_X k (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (Sum.inr j)).C_mul _
  · rw [← ch1_swap, AlgHom.map_det]
    congr 1
    ext1 i c
    rcases c with c | c <;> simp [Q]
  · unfold e2
    rw [RingHom.map_det]
    congr 1
    ext1 i c
    rcases c with c | c <;> simp [Q, Matrix.sum_apply, mul_comm]

theorem ch1_det_ne {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n k) (hA : ∀ v, A *ᵥ v = 0 → v = 0) : A.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.mpr h0
  exact hv (hA v e)

theorem ch1_ker (A B : Matrix (Fin m ⊕ Fin m) (Fin m) k) :
    (fromCols A B).det = 0 ↔ ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ A *ᵥ u + B *ᵥ v = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨x ∘ Sum.inl, x ∘ Sum.inr, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      apply hx
      funext i
      rcases i with i | i
      · exact congrFun hc.1 i
      · exact congrFun hc.2 i
    · rw [← fromCols_mulVec_sumElim, Sum.elim_comp_inl_inr, e]
  · rintro ⟨u, v, huv, e⟩
    refine ⟨Sum.elim u v, ?_, by rw [fromCols_mulVec_sumElim, e]⟩
    intro h0
    rcases huv with hu | hu
    · exact hu (funext fun i => congrFun h0 (Sum.inl i))
    · exact hu (funext fun i => congrFun h0 (Sum.inr i))

theorem ch1_tri (A : Matrix (Fin m ⊕ Fin m) (Fin m) k) (Φ : Matrix (Fin m) (Fin m ⊕ Fin m) k) (Ψ : Matrix (Fin m) (Fin m) k)
    (hA : ∀ u, A *ᵥ u = 0 → u = 0) (hΨ : ∀ u, Ψ *ᵥ u = 0 → u = 0) (hΦ : ∀ t, Φ *ᵥ t = 0 ↔ ∃ u, A *ᵥ u = t) :
    ∃ c ≠ 0, ∀ (B : Matrix (Fin m ⊕ Fin m) (Fin m) k) (d : Fin m → k), (∀ v l, (Φ *ᵥ (B *ᵥ v)) l = d l * (Ψ *ᵥ v) l) →
      (fromCols A B).det = c * ∏ l, d l := by
  obtain ⟨r, hr⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr hA)
  set R := LinearMap.toMatrix' r
  have hRA : R * A = 1 := by
    have := congrArg LinearMap.toMatrix' hr
    simpa [LinearMap.toMatrix'_comp] using this
  have hΦA : Φ * A = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact (hΦ _).mpr ⟨_, rfl⟩
  have h1 : (fromRows R Φ).det ≠ 0 := by
    refine ch1_det_ne _ fun t ht => ?_
    rw [fromRows_mulVec] at ht
    obtain ⟨u, rfl⟩ := (hΦ t).mp (funext fun i => congrFun ht (Sum.inr i))
    have : R *ᵥ (A *ᵥ u) = 0 := funext fun i => congrFun ht (Sum.inl i)
    rw [mulVec_mulVec, hRA, one_mulVec] at this
    simp [this]
  refine ⟨Ψ.det / (fromRows R Φ).det, div_ne_zero (ch1_det_ne _ hΨ) h1, fun B d hd => ?_⟩
  have hB : Φ * B = diagonal d * Ψ := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    funext l
    rw [hd, mulVec_diagonal]
  have h2 := det_mul (fromRows R Φ) (fromCols A B)
  rw [fromRows_mul_fromCols, hRA, hΦA, hB, det_fromBlocks_zero₂₁, det_mul, det_diagonal, det_one] at h2
  field_simp
  linear_combination -h2

theorem ch1_alg {U T : Type} [AddCommGroup U] [Module k U] [AddCommGroup T] [Module k T] [FiniteDimensional k U]
    [FiniteDimensional k T] (hU : Module.finrank k U = m) (hT : Module.finrank k T = 2 * m)
    (μ : (Fin h → k) →ₗ[k] U →ₗ[k] T) : ∃ F : MvPolynomial (Fin h ⊕ Fin h) k,
    F.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (m, m) ∧
    rename Sum.swap F = (-1) ^ m * F ∧ (∀ a b, e2 F a b = 0 ↔ ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ μ a u + μ b v = 0) ∧
    ∀ a (φ : T →ₗ[k] Fin m → k) (ψ : U →ₗ[k] Fin m → k), (∀ u, μ a u = 0 → u = 0) → (∀ u, ψ u = 0 → u = 0) →
      (∀ t, φ t = 0 ↔ ∃ u, μ a u = t) → ∃ c ≠ 0, ∀ b (d : Fin m → k), (∀ v l, φ (μ b v) l = d l * ψ v l) →
        e2 F a b = c * ∏ l, d l := by
  let p : U ≃ₗ[k] (Fin m → k) := LinearEquiv.ofFinrankEq _ _ (by simp [hU])
  let q : T ≃ₗ[k] (Fin m ⊕ Fin m → k) := LinearEquiv.ofFinrankEq _ _ (by simp [hT, two_mul])
  let N : Fin h → Matrix (Fin m ⊕ Fin m) (Fin m) k := fun j =>
    LinearMap.toMatrix' (q.toLinearMap ∘ₗ μ (Pi.single j 1) ∘ₗ p.symm.toLinearMap)
  have hN : ∀ a u, (∑ j, a j • N j) *ᵥ u = q (μ a (p.symm u)) := by
    intro a u
    conv_rhs => rw [pi_eq_sum_univ' a]
    simp only [sum_mulVec, smul_mulVec, N, LinearMap.toMatrix'_mulVec, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    rfl
  obtain ⟨F, h1, h2, h3⟩ := ch1_poly N
  refine ⟨F, h1, h2, fun a b => ?_, fun a φ ψ ha hψ hφ => ?_⟩
  · rw [h3, ch1_ker]
    simp only [hN, ← map_add, q.map_eq_zero_iff]
    constructor
    · rintro ⟨u, v, huv, e⟩
      exact ⟨_, _, by simpa using huv, e⟩
    · rintro ⟨u, v, huv, e⟩
      exact ⟨p u, p v, by simpa using huv, by simpa using e⟩
  · obtain ⟨c, hc, H⟩ := ch1_tri (∑ j, a j • N j) (LinearMap.toMatrix' (φ ∘ₗ q.symm.toLinearMap))
      (LinearMap.toMatrix' (ψ ∘ₗ p.symm.toLinearMap))
      (fun u hu => by
        rw [hN, q.map_eq_zero_iff] at hu
        simpa using ha _ hu)
      (fun u hu => by
        rw [LinearMap.toMatrix'_mulVec] at hu
        simpa using hψ _ hu)
      (fun t => by
        rw [LinearMap.toMatrix'_mulVec]
        refine (hφ _).trans ⟨fun ⟨u, hu⟩ => ⟨p u, ?_⟩, fun ⟨u, hu⟩ => ⟨p.symm u, ?_⟩⟩
        · rw [hN]
          simp [hu]
        · rw [hN] at hu
          simp [← hu])
    refine ⟨c, hc, fun b d hd => ?_⟩
    rw [h3]
    refine H _ d fun v l => ?_
    rw [hN, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    simpa using hd (p.symm v) l
end ProPGrothendieck.NodalCurveReduction
