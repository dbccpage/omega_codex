import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TateBound.PolynomialGaussNorm

namespace AbsoluteGrothendieck.HolonomyTower.Fix
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.HolonomyTower MvPolynomial
noncomputable section

theorem norm_coeff_le_of_norm_character_sum_le {K : Type} [NormedField K] [IsUltrametricDist K] {g M : ℕ} (ζ : K) (hζ : IsPrimitiveRoot ζ M)
    (hM : ‖(M : K)‖ = 1) (T : Finset (Fin g →₀ ℕ)) (c : (Fin g →₀ ℕ) → K) (hT : ∀ J ∈ T, ∀ k, J k < M) (η : ℝ)
    (h0 : 0 ≤ η) (h : ∀ a : Fin g → ℕ, ‖∑ J ∈ T, (∏ k, (ζ ^ a k) ^ J k) * c J‖ ≤ η) : ∀ J ∈ T, ‖c J‖ ≤ η := by
  classical
  intro J0 hJ0
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have hn : ‖ζ‖ = 1 := by
    have := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM0).mp this
  have h1 : ∀ J ∈ T, ∑ a ∈ Fintype.piFinset fun _ : Fin g => Finset.range M,
      (∏ k, (ζ ^ a k) ^ (M - J0 k)) * ∏ k, (ζ ^ a k) ^ J k = if J = J0 then (M : K) ^ g else 0 := by
    intro J hJ
    have h2 : ∀ a : Fin g → ℕ, (∏ k, (ζ ^ a k) ^ (M - J0 k)) * ∏ k, (ζ ^ a k) ^ J k =
        ∏ k, (ζ ^ (M - J0 k + J k)) ^ a k := fun a => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [← pow_add, ← pow_mul, ← pow_mul, mul_comm]
    simp only [h2]
    rw [← Finset.prod_univ_sum (fun _ : Fin g => Finset.range M) fun k a => (ζ ^ (M - J0 k + J k)) ^ a]
    split_ifs with hJJ
    · subst hJJ
      rw [Finset.prod_congr rfl (g := fun _ => (M : K)) fun k _ => by
        rw [Nat.sub_add_cancel (hT J hJ k).le, hζ.pow_eq_one]; simp]
      simp
    · obtain ⟨k, hk⟩ : ∃ k, J k ≠ J0 k := by
        by_contra hc
        push Not at hc
        exact hJJ (Finsupp.ext hc)
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      have h3 : ζ ^ (M - J0 k + J k) ≠ 1 := by
        rw [Ne, hζ.pow_eq_one_iff_dvd]
        rintro ⟨t, ht⟩
        have := hT J hJ k
        have := hT J0 hJ0 k
        rcases t with _ | _ | t
        · omega
        · omega
        · have : M * (t + 1 + 1) = M * t + M + M := by ring
          omega
      have h4 := mul_geom_sum (ζ ^ (M - J0 k + J k)) M
      rw [← pow_mul, mul_comm _ M, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at h4
      exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr h3)
  have h5 : (M : K) ^ g * c J0 = ∑ a ∈ Fintype.piFinset fun _ : Fin g => Finset.range M,
      (∏ k, (ζ ^ a k) ^ (M - J0 k)) * ∑ J ∈ T, (∏ k, (ζ ^ a k) ^ J k) * c J := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun J hJ => by rw [h1 J hJ]]
    simp [hJ0]
  have h6 : ‖(M : K) ^ g * c J0‖ ≤ η := by
    rw [h5]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun a _ => ?_
    rw [norm_mul, norm_prod]
    simpa [hn] using h a
  simpa [hM] using h6

variable {p : ℕ} [Fact p.Prime]

theorem isometryFixedField_holds₂ : IsometryFixedField p := by
  classical
  intro g G x hx
  have hFF : x ∈ G.FF := GaussFieldAbelConverse.Ch.mem_of_forall_isometricAutFixing_fixed (G.ext (W71.GaussFamilies.genOver_FF_self_zero_X G)) x fun τ =>
    hx τ.1 τ.2.1 fun a => τ.2.2 _ (W71.GaussFamilies.mem_FF_of_mem_constants₃ G _ ((G.memIffMemRangeEmbedding _).mpr ⟨a, rfl⟩))
  suffices h : x ∈ closure (G.C' : Set G.CC) by
    rw [G.C'_closed.closure_eq] at h
    obtain ⟨a, ha⟩ := (G.memIffMemRangeEmbedding x).mp h
    exact ⟨a, ha.symm⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h1 : x ∈ (G.FF : Set G.CC) := hFF
  rw [G.FF_eq, Metric.mem_closure_iff] at h1
  obtain ⟨b, hb, hxb⟩ := h1 (ε / 2) (by positivity)
  obtain ⟨P, Q, hQ, rfl⟩ := ConstantClassPlane.Tf.exists_eq_eval_div_eval_of_mem_closure G.θ hb
  set A := eval₂ G.C'.subtype G.θ P
  set B := eval₂ G.C'.subtype G.θ Q with hB
  rw [dist_eq_norm] at hxb
  have hθ : ∀ k, ‖G.θ k‖ = 1 := fun k => by
    have := G.gauss (X k)
    rw [eval₂_X] at this
    rw [this]
    simp [mvPolynomialGaussNorm, support_X]
  let D := P.totalDegree + Q.totalDegree + 1
  have hp := (Fact.out : p.Prime)
  have hM : ‖((p * D + 1 : ℕ) : G.CC)‖ = 1 := by
    have : ‖((p * D : ℕ) : G.CC)‖ < ‖(1 : G.CC)‖ := by
      rw [Nat.cast_mul, norm_mul, G.norm_p, norm_one]
      exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    rw [Nat.cast_add, Nat.cast_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le,
      norm_one]
  have : NeZero ((p * D + 1 : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p * D + 1)
  have hζ' : IsPrimitiveRoot (G.io ζ) (p * D + 1) := hζ.map_of_injective G.io.injective
  have hn : ‖ζ‖ = 1 := by
    have := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero _)).mp this
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hn
  let T := P.support ∪ Q.support
  let c : (Fin g →₀ ℕ) → G.CC := fun J => (∏ k, G.θ k ^ J k) * (((P.coeff J : G.C') : G.CC) * B - ((Q.coeff J : G.C') : G.CC) * A)
  have hc := norm_coeff_le_of_norm_character_sum_le (G.io ζ) hζ' hM T c (fun J hJ k => by
    have h2 : J k ≤ P.totalDegree + Q.totalDegree := by
      rcases Finset.mem_union.mp hJ with h | h
      · exact ((monomial_le_degreeOf k h).trans (degreeOf_le_totalDegree _ _)).trans (Nat.le_add_right _ _)
      · exact ((monomial_le_degreeOf k h).trans (degreeOf_le_totalDegree _ _)).trans (Nat.le_add_left _ _)
    have : D ≤ p * D := Nat.le_mul_of_pos_left _ hp.pos
    omega) (ε / 2 * (‖B‖ * ‖B‖)) (by positivity) (fun a => by
    obtain ⟨φ, h1, h2, h3, h4⟩ := (W71.gaussFieldIsometricEmbeddings_holds₂ p g g G G 1 (Matrix.diagonal fun k => ζ ^ a k)
      (Matrix.diagonal fun k => (ζ ^ a k)⁻¹) (fun l k => by by_cases h : l = k <;> simp [h, hn])
      (fun l k => by by_cases h : l = k <;> simp [h, hn]) (by simp [hζ0])).1
    let γ : G.CC ≃+* G.CC := RingEquiv.ofBijective φ ⟨φ.injective, h4 (by simp [hζ0])⟩
    have h5 : φ x = x := hx γ h1 fun a => (h2 a).trans (congrArg G.io ((AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.instMulSemiringActionAbsGaloisPadicComplex (p := p)).one_smul a))
    have h6 : ∀ k, φ (G.θ k) = G.io ζ ^ a k * G.θ k := fun k => by
      rw [h3, Finset.sum_eq_single k (fun l _ h => by simp [h]) (by simp)]
      simp [mul_comm]
    have h7 : ∀ R : MvPolynomial (Fin g) G.C', R.support ⊆ T → φ (eval₂ G.C'.subtype G.θ R) =
        ∑ J ∈ T, (∏ k, (G.io ζ ^ a k) ^ J k) * ((∏ k, G.θ k ^ J k) * ((R.coeff J : G.C') : G.CC)) := by
      intro R hR
      rw [eval₂_eq', map_sum]
      rw [← Finset.sum_subset hR fun J _ hJ => by simp [notMem_support_iff.mp hJ]]
      refine Finset.sum_congr rfl fun J _ => ?_
      obtain ⟨z, hz⟩ := (G.memIffMemRangeEmbedding _).mp (R.coeff J).2
      have h8 : φ ((R.coeff J : G.C') : G.CC) = ((R.coeff J : G.C') : G.CC) := by 
        rw [← hz, h2]; exact congrArg G.io ((AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.instMulSemiringActionAbsGaloisPadicComplex (p := p)).one_smul z)
      simp only [map_mul, map_prod, map_pow, h6, mul_pow, Finset.prod_mul_distrib, Subfield.subtype_apply, h8]
      ring
    have h9 : ∑ J ∈ T, (∏ k, (G.io ζ ^ a k) ^ J k) * c J = φ A * B - φ B * A := by
      rw [h7 P Finset.subset_union_left, h7 Q Finset.subset_union_right, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun J _ => by simp only [c]; ring
    have hφB : φ B ≠ 0 := (map_ne_zero φ).mpr hQ
    have h10 : φ A * B - φ B * A = ((x - A / B) + -φ (x - A / B)) * (φ B * B) := by
      rw [map_sub, map_div₀, h5]; field_simp; ring
    rw [h9, h10, norm_mul, norm_mul, h1]
    refine mul_le_mul_of_nonneg_right ((IsUltrametricDist.norm_add_le_max _ _).trans ?_) (by positivity)
    rw [norm_neg, h1, max_self]; exact hxb.le)
  have hQ0 : Q ≠ 0 := by rintro rfl; simp [B] at hQ
  obtain ⟨J0, hJ0, hsup⟩ := Finset.exists_mem_eq_sup Q.support (support_nonempty.mpr hQ0)
    fun m => ‖((Q.coeff m : G.C') : G.CC)‖₊
  have hq : ‖((Q.coeff J0 : G.C') : G.CC)‖ = ‖B‖ := by
    rw [hB, G.gauss, mvPolynomialGaussNorm, hsup]; rfl
  have hB0 : 0 < ‖B‖ := norm_pos_iff.mpr hQ
  have hq0 : ((Q.coeff J0 : G.C') : G.CC) ≠ 0 := by rw [← norm_pos_iff, hq]; exact hB0
  have h11 := hc J0 (Finset.mem_union_right _ hJ0)
  refine ⟨((P.coeff J0 : G.C') : G.CC) / ((Q.coeff J0 : G.C') : G.CC), G.C'.div_mem (P.coeff J0).2 (Q.coeff J0).2, ?_⟩
  have h12 : ‖A / B - ((P.coeff J0 : G.C') : G.CC) / ((Q.coeff J0 : G.C') : G.CC)‖ ≤ ε / 2 := by
    rw [div_sub_div _ _ hQ hq0, norm_div, norm_mul, hq, div_le_iff₀ (by positivity), norm_sub_rev]
    simpa [c, hθ, mul_comm] using h11
  rw [dist_eq_norm]
  calc _ ≤ ‖x - A / B‖ + ‖A / B - ((P.coeff J0 : G.C') : G.CC) / ((Q.coeff J0 : G.C') : G.CC)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

end
end AbsoluteGrothendieck.HolonomyTower.Fix
