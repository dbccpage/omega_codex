import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LimitChowForm.Exponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

namespace AbsoluteGrothendieck.W77.LimitChowForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isAlgebraicOverSubfield_div_of_normedField {CC : Type} [NontriviallyNormedField CC] {K : Subfield CC} {a b : CC}
    (ha : isAlgebraicOverSubfield K a) (hb : isAlgebraicOverSubfield K b) : isAlgebraicOverSubfield K (a / b) := by
  rw [div_eq_mul_inv]
  refine isAlgebraicOverSubfield_mul ha ?_
  rw [isAlgebraicOverSubfield_iff_isIntegral] at hb ⊢
  exact (isAlgebraic_iff_isIntegral.1 (isAlgebraic_iff_isIntegral.2 hb).inv)

theorem gaussField_const_mem {g : ℕ} (G : GaussField₂ p g) (c : ℂ_[p]) : G.io c ∈ G.FF := by
  show G.io c ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).2 ⟨c, rfl⟩)))

theorem gaussField_theta_mem {g : ℕ} (G : GaussField₂ p g) (b : Fin g) : G.θ b ∈ G.FF := by
  show G.θ b ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨b, rfl⟩))

theorem chAt_mem_range_map_gaussField {g n : ℕ} (G : GaussField₂ p g) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ_[p]) (t : Fin n → G.CC)
    (ht : ∀ i, t i ∈ G.FF) : polynomialInSecondVariables p P t ∈ (MvPolynomial.map (σ := Fin n) G.FF.subtype).range := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨MvPolynomial.C ⟨G.io a, gaussField_const_mem G a⟩, ?_⟩
    simp only [polynomialInSecondVariables, MvPolynomial.map_C, MvPolynomial.aeval_C]
    rfl
  | add P Q hP hQ =>
    simp only [polynomialInSecondVariables, map_add] at hP hQ ⊢
    exact add_mem hP hQ
  | mul_X P i hP =>
    simp only [polynomialInSecondVariables, map_mul, MvPolynomial.aeval_X] at hP ⊢
    refine mul_mem hP ?_
    rcases i with j | j
    · exact ⟨MvPolynomial.C ⟨t j, ht j⟩, by simp⟩
    · exact ⟨MvPolynomial.X j, by simp⟩

theorem isAlgebraicOverSubfield_of_isAlgebraic {CC : Type} [NontriviallyNormedField CC] {K : Subfield CC} {x : CC} (h : IsAlgebraic K x) :
    isAlgebraicOverSubfield K x := isAlgebraicOverSubfield_iff_isIntegral.2 (isAlgebraic_iff_isIntegral.1 h)

theorem isAlgebraicOverSubfield_ratio_of_linearFactor {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {n δ : ℕ} (K : Subfield CC)
    (c : CC) (ys : Fin δ → Fin n → CC) (F : MvPolynomial (Fin n) CC)
    (hFK : F ∈ (MvPolynomial.map (σ := Fin n) K.subtype).range) (hF : F = linProd c ys) (h0 : F ≠ 0)
    (i : Fin δ) (j k : Fin n) (hk : ys i k ≠ 0) : isAlgebraicOverSubfield K (ys i j / ys i k) := by
  classical
  obtain ⟨FK, hFK⟩ := hFK
  have : Infinite K := Infinite.of_injective (fun m : ℕ => (m : K)) fun a b h => by
    have h' := congrArg K.subtype h
    simp only [map_natCast] at h'
    exact_mod_cast h'
  have hFK0 : FK ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hFK, map_zero]
  obtain ⟨w, hw⟩ : ∃ w : Fin n → K, MvPolynomial.eval w FK ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hFK0 (MvPolynomial.funext fun x => by simp [hc x])
  have hev : ∀ v : Fin n → CC, MvPolynomial.eval v F = c * ∏ i', ∑ k', ys i' k' * v k' := by
    intro v
    rw [hF]
    simp [linProd, map_prod, map_sum]
  have key : ∀ v : Fin n → K, ((MvPolynomial.eval v FK : K) : CC) = MvPolynomial.eval (fun s => (v s : CC)) F := by
    intro v
    rw [← hFK, MvPolynomial.eval_map]
    exact MvPolynomial.eval₂_comp_left K.subtype (RingHom.id K) v FK
  have hw' : c * ∏ i', ∑ k', ys i' k' * (w k' : CC) ≠ 0 := by
    rw [← hev, ← key]
    exact fun h => hw (Subtype.ext h)
  set sv : Fin δ → CC := fun i' => ∑ k', ys i' k' * (w k' : CC) with hsv
  have hc : c ≠ 0 := left_ne_zero_of_mul hw'
  have hs : ∀ i', sv i' ≠ 0 := fun i' => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hw') i' (Finset.mem_univ _)
  have halg : ∀ j', IsAlgebraic K (ys i j' / sv i) := by
    intro j'
    let g : Fin n → Polynomial K := fun s' =>
      Polynomial.C (w s') * Polynomial.X - Polynomial.C (if s' = j' then 1 else 0)
    let Q : Polynomial K := MvPolynomial.aeval g FK
    have hQ : ∀ r : CC, Polynomial.aeval r Q = c * ∏ i', (r * sv i' - ys i' j') := by
      intro r
      have h1 : Polynomial.aeval r Q = MvPolynomial.aeval (fun s' => Polynomial.aeval r (g s')) FK := by
        have := MvPolynomial.comp_aeval (R := K) (f := g) (Polynomial.aeval (R := K) r)
        exact DFunLike.congr_fun this FK
      rw [h1, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
      change MvPolynomial.eval _ (MvPolynomial.map K.subtype FK) = _
      rw [hFK, hev]
      congr 1
      refine Finset.prod_congr rfl fun i' _ => ?_
      simp only [g, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hsv]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k' _ => by
          rw [show (algebraMap K CC) (w k') = (w k' : CC) from rfl]; ring
      · simp [apply_ite]
    refine ⟨Q, ?_, ?_⟩
    · intro hQ0
      obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i' => ys i' j' / sv i')
      have h2 := hQ r
      rw [hQ0, map_zero] at h2
      refine mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun i' _ => ?_) h2.symm
      intro h
      apply hr
      refine Finset.mem_image.2 ⟨i', Finset.mem_univ _, ?_⟩
      rw [div_eq_iff (hs i')]
      linear_combination -h
    · rw [hQ]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      field_simp [hs i]
      ring
  have h3 : ys i j / ys i k = (ys i j / sv i) / (ys i k / sv i) := by
    field_simp [hs i, hk]
  rw [h3]
  exact isAlgebraicOverSubfield_div_of_normedField (isAlgebraicOverSubfield_of_isAlgebraic (halg j)) (isAlgebraicOverSubfield_of_isAlgebraic (halg k))

end
end AbsoluteGrothendieck.W77.LimitChowForm
