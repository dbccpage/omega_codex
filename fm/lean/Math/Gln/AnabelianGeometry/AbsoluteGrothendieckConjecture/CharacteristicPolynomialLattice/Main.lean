import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialLattice.GaugeTransformation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialLattice.SmithForm

open Polynomial Matrix

namespace AbsoluteGrothendieck

section
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma matrix_map_mul_leibniz (δ : F →+ F) (hL : ∀ f g : F, δ (f * g) = δ f * g + f * δ g)
    (g h : Matrix n n F) : (g * h).map δ = g.map δ * h + g * h.map δ := by
  ext i j
  simp [Matrix.mul_apply, map_sum, hL, Finset.sum_add_distrib]

omit [Fintype n] [DecidableEq n] in
lemma norm_map_apply_le_of_isUnitBallMatrix (ε : NNReal) (δ : F →+ F) (hδ : ∀ f, ‖δ f‖ ≤ ε * ‖f‖)
    {k : Matrix n n F} (hk : isUnitBallMatrix k) : ∀ i j, ‖(k.map δ) i j‖ ≤ ε := fun i j => by
  simpa using (hδ (k i j)).trans (mul_le_of_le_one_right ε.coe_nonneg (hk i j))

omit [Fintype n] [DecidableEq n] in
lemma isInt_addS {ε : NNReal} (hε : (ε : ℝ) ≤ 1) {M N : Matrix n n F}
    (hM : isUnitBallMatrix M) (hN : ∀ i j, ‖N i j‖ ≤ ε) : isUnitBallMatrix (M + N) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hM i j) ((hN i j).trans hε))

omit [Fintype n] [DecidableEq n] in
lemma isInt_subS {ε : NNReal} (hε : (ε : ℝ) ≤ 1) {M N : Matrix n n F}
    (hM : isUnitBallMatrix M) (hN : ∀ i j, ‖N i j‖ ≤ ε) : isUnitBallMatrix (M - N) := fun i j => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hM i j) (by rw [norm_neg]; exact (hN i j).trans hε))

end

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

lemma change_of_lattice_toMatrix {m : ℕ} (δ : F →+ F) (U : (Fin m → F) →+ (Fin m → F))
    (hU : ∀ (f : F) (v : Fin m → F), U (f • v) = δ f • v + f • U v)
    (b₁ b₂ : Module.Basis (Fin m) F (Fin m → F)) (A₁ A₂ : Matrix (Fin m) (Fin m) (ultrametricUnitBallSubring F))
    (h₁ : ∀ j, U (b₁ j) = ∑ i, (A₁ i j : F) • b₁ i)
    (h₂ : ∀ j, U (b₂ j) = ∑ i, (A₂ i j : F) • b₂ i) :
    b₁.toMatrix b₂ * unitBallMatrixCoe A₂ = unitBallMatrixCoe A₁ * b₁.toMatrix b₂ + (b₁.toMatrix b₂).map δ := by
  ext k j
  have hb : b₂ j = ∑ i, b₁.toMatrix b₂ i j • b₁ i := (b₁.sum_toMatrix_smul_self b₂ j).symm
  have e1 : b₁.repr (U (b₂ j)) k = ∑ i, b₁.toMatrix b₂ k i * (A₂ i j : F) := by
    rw [h₂ j, map_sum]
    simp [Module.Basis.toMatrix_apply, mul_comm]
  have e2 : b₁.repr (U (b₂ j)) k =
      δ (b₁.toMatrix b₂ k j) + ∑ i, (A₁ k i : F) * b₁.toMatrix b₂ i j := by
    rw [hb, map_sum U]
    simp only [hU, h₁]
    simp [map_sum, Finset.sum_add_distrib, Finsupp.single_apply, mul_comm]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply]
  change ∑ i, b₁.toMatrix b₂ k i * (A₂ i j : F) =
    ∑ i, (A₁ k i : F) * b₁.toMatrix b₂ i j + δ (b₁.toMatrix b₂ k j)
  rw [← e1, e2, add_comm]

theorem charpoly_mod_independent_of_smith_form
    (hsnf : ∀ (m : ℕ) (g g' : Matrix (Fin m) (Fin m) F), g' * g = 1 →
      ∃ (k k' : Matrix (Fin m) (Fin m) F) (d : Fin m → F),
        isIntegralInvertibleMatrix k ∧ isIntegralInvertibleMatrix k' ∧ (∀ i, d i ≠ 0) ∧ g = k * Matrix.diagonal d * k')
    (ε : NNReal) (δ : F →+ F) (m : ℕ) (U : (Fin m → F) →+ (Fin m → F))
    (hL : ∀ f g : F, δ (f * g) = δ f * g + f * δ g)
    (hδ : ∀ f : F, ‖δ f‖ ≤ ε * ‖f‖)
    (hU : ∀ (f : F) (v : Fin m → F), U (f • v) = δ f • v + f • U v)
    (b₁ b₂ : Module.Basis (Fin m) F (Fin m → F)) (A₁ A₂ : Matrix (Fin m) (Fin m) (ultrametricUnitBallSubring F))
    (h₁ : ∀ j, U (b₁ j) = ∑ i, (A₁ i j : F) • b₁ i)
    (h₂ : ∀ j, U (b₂ j) = ∑ i, (A₂ i j : F) • b₂ i) :
    A₁.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) =
      A₂.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) := by
  rcases le_or_gt (ε : ℝ) 1 with hε | hε
  swap
  · have htop : unitBallNormLeIdeal F ε = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      show ‖((1 : ultrametricUnitBallSubring F) : F)‖ ≤ ε
      simpa using hε.le
    have : Subsingleton (ultrametricUnitBallSubring F ⧸ unitBallNormLeIdeal F ε) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact Subsingleton.elim _ _
  have law := change_of_lattice_toMatrix δ U hU b₁ b₂ A₁ A₂ h₁ h₂
  obtain ⟨k, k', d, ⟨ki, hk, hki, hk1, hk2⟩, ⟨ki', hk', hki', hk1', hk2'⟩, hd, hg⟩ :=
    hsnf m (b₁.toMatrix b₂) (b₂.toMatrix b₁) (Module.Basis.toMatrix_mul_toMatrix_flip b₂ b₁)
  set D : Matrix (Fin m) (Fin m) F := Matrix.diagonal d with hD
  set A' : Matrix (Fin m) (Fin m) F := ki * unitBallMatrixCoe A₁ * k + ki * k.map δ with hA'
  set A'' : Matrix (Fin m) (Fin m) F := (k' * unitBallMatrixCoe A₂ - k'.map δ) * ki' with hA''
  have sA' : ∀ i j, ‖(ki * k.map δ) i j‖ ≤ ε := by
    have := norm_matrix_mul_apply_le _ _ zero_le_one ε.coe_nonneg hki (norm_map_apply_le_of_isUnitBallMatrix ε δ hδ hk)
    simpa using this
  have iA' : isUnitBallMatrix A' :=
    isInt_addS hε (isUnitBallMatrix_mul (isUnitBallMatrix_mul hki (isInt_co A₁)) hk) sA'
  have iA'' : isUnitBallMatrix A'' :=
    isUnitBallMatrix_mul (isInt_subS hε (isUnitBallMatrix_mul hk' (isInt_co A₂))
      (norm_map_apply_le_of_isUnitBallMatrix ε δ hδ hk')) hki'
  have r1 : k * A' = unitBallMatrixCoe A₁ * k + k.map δ := by
    rw [hA', mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hk2, one_mul, one_mul]
  have r3 : A'' * k' = k' * unitBallMatrixCoe A₂ - k'.map δ := by
    rw [hA'', mul_assoc, hk1', mul_one]
  have law' : k * D * k' * unitBallMatrixCoe A₂ =
      unitBallMatrixCoe A₁ * (k * D * k') + ((k.map δ * D + k * D.map δ) * k' + k * D * k'.map δ) := by
    rw [hg, matrix_map_mul_leibniz δ hL, matrix_map_mul_leibniz δ hL] at law
    exact law
  have key : k * (D * A'') * k' = k * (A' * D + D.map δ) * k' := by
    calc k * (D * A'') * k' = (k * D) * (A'' * k') := by simp only [mul_assoc]
      _ = k * D * k' * unitBallMatrixCoe A₂ - k * D * k'.map δ := by rw [r3, mul_sub, mul_assoc (k * D)]
      _ = unitBallMatrixCoe A₁ * (k * D * k') + ((k.map δ * D + k * D.map δ) * k' + k * D * k'.map δ)
            - k * D * k'.map δ := by rw [law']
      _ = (unitBallMatrixCoe A₁ * k + k.map δ) * D * k' + k * D.map δ * k' := by
            simp only [add_mul, mul_assoc]
            abel
      _ = (k * A') * D * k' + k * D.map δ * k' := by rw [r1]
      _ = k * (A' * D + D.map δ) * k' := by simp only [add_mul, mul_add, mul_assoc]
  have cancel : ∀ X : Matrix (Fin m) (Fin m) F, ki * (k * X * k') * ki' = X := fun X => by
    rw [← mul_assoc ki (k * X) k', ← mul_assoc ki k X, hk1, one_mul, mul_assoc, hk2', mul_one]
  have rD : D * A'' = A' * D + D.map δ := by rw [← cancel (D * A''), key, cancel]
  have e1 := gauge_int ε δ hδ hk hki hk1 A₁ (unitBallMatrixLift A' iA') (by rw [unitBallMatrixCoe_lift, r1])
  have e2 := gauge_diag ε hε δ hδ d hd (unitBallMatrixLift A' iA') (unitBallMatrixLift A'' iA'')
    (by rw [unitBallMatrixCoe_lift, unitBallMatrixCoe_lift]; exact rD)
  have e3 := gauge_int ε δ hδ hk' hki' hk1' (unitBallMatrixLift A'' iA'') A₂
    (by rw [unitBallMatrixCoe_lift, r3]; abel)
  rw [e1, e2, e3]

theorem charpoly_mod_independent_of_stable_lattice : AbsoluteGrothendieck.charpolyStableLatticeIndependent := by
  intro F _ _ _ ε δ C m U hL hδ _ _ hU b₁ b₂ A₁ A₂ h₁ h₂
  exact charpoly_mod_independent_of_smith_form (fun m g g' hg => smith_normal_form_unitBall m g g' hg) ε δ m U hL hδ hU b₁ b₂ A₁ A₂ h₁ h₂

theorem twoLatticesSatisfiable_holds : AbsoluteGrothendieck.twoLatticesSatisfiable := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  refine ⟨ℚ_[2], inferInstance, inferInstance, inferInstance, 1 / 2, 0, ⊤, 0,
    Pi.basisFun ℚ_[2] (Fin 1), (Pi.basisFun ℚ_[2] (Fin 1)).unitsSMul (fun _ => Units.mk0 2⁻¹ (inv_ne_zero h2)),
    0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · intro f g; simp
  · intro f; simp
  · intro c _; simp
  · intro f _; exact ⟨f, Subfield.mem_top f, rfl⟩
  · intro f v; simp
  · intro j; simp
  · intro j; simp
  · refine ⟨0, 0, ?_⟩
    have hn : ‖((2 : ℕ) : ℚ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := Padic.norm_p
    simp only [Module.Basis.unitsSMul_apply, Pi.basisFun_repr, Pi.smul_apply, Pi.basisFun_apply]
    simp only [Nat.cast_ofNat] at hn
    simp [norm_inv, hn]

end AbsoluteGrothendieck
