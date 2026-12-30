import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.JointIntegrability
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepZero
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem outer_int (Q : QS G) {t : ℕ} (ht : t = 1) (f : (QL.Tri t → Q.x.K) → ℂ) :
    ∫ U, f U ∂(Measure.pi fun _ => Q.splitQuotientMeasure) = f (fun _ => 0) := by
  subst ht
  have : IsEmpty (QL.Tri 1) := ⟨fun p => by have := p.2; omega⟩
  rw [Measure.pi_of_empty (fun _ => Q.splitQuotientMeasure) (fun _ => 0)]
  have e : ∀ U : QL.Tri 1 → Q.x.K, f U = f (fun _ => 0) := fun U => congrArg f (Subsingleton.elim _ _)
  simp only [e, integral_const]
  simp

theorem emb_one (Q : QS G) {t r : ℕ} (ht : t = 1) (U : QL.Tri t → Q.x.K) :
    Q.upperLeftEmbedSplit t r (Q.uT U) = 1 := by
  subst ht
  ext i c
  simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)

theorem unitriangularChar_eq_one_of_size_one (Q : QS G) {t : ℕ} (ht : t = 1) (U : QL.Tri t → Q.x.K) : Q.splitUnipotentCharacter U = 1 := by
  subst ht
  have : IsEmpty (QL.Tri 1) := ⟨fun p => by have := p.2; omega⟩
  simp [QS.splitUnipotentCharacter]

theorem split_orbital_eq_integral_factoredOrbitalMeasure (Q : QS G) {n r j : ℕ} (h : j + r ≤ n) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.FactoredOrbitalIntegral n r j Ψ a₁ a₂ = ∫ p, Ψ ((Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n a₁)⁻¹ *
        Q.sX n r (Q.shiftedIndicatorMatrix n r j) * (Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed n a₂)) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2)
        ∂Q.FactoredOrbitalMeasure n r j := by
  unfold QS.FactoredOrbitalIntegral
  rw [outer_int Q (by omega)]
  rw [unitriangularChar_eq_one_of_size_one Q (by omega), map_one, mul_one]
  unfold QS.FactoredOrbitalIntegrand
  rw [emb_one Q (by omega), one_mul]

section mat
variable {x : LocalCorrespondence.LF} {n r : ℕ}

theorem pull_g (A B s : Matrix (Fin n) (Fin n) x.K) (a₁ a₂ : Matrix (Fin r) (Fin r) x.K) :
    (A * upperLeftBlockEmbed n a₁)⁻¹ * s * (B * upperLeftBlockEmbed n a₂) = (upperLeftBlockEmbed n a₁)⁻¹ * (A⁻¹ * s * B) * upperLeftBlockEmbed n a₂ := by
  rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]

theorem upperLeftBlockEmbed_unit_mul_rowUnipotent {j : ℕ} (hr : r ≤ n) (hj : r < j) (g : x.G r) (v : Fin r → x.K) :
    upperLeftBlockEmbed n g.val * lowerUnipotentRow n r j v = lowerUnipotentRow n r j (v ᵥ* (g⁻¹).val) * upperLeftBlockEmbed n g.val := by
  obtain ⟨l, rfl⟩ : ∃ l, j = r + l + 1 := ⟨j - r - 1, by omega⟩
  rw [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.nRow_eq, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.nRow_eq (l := l)]
  have := congrArg Units.val (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.Au_mul_Lu_eq_Lu_vecMul_inv_mul_Au (l := l) hr g v)
  simp only [Units.val_mul] at this
  exact this

theorem upperLeftBlockEmbed_unit_mul_colUnipotent {j : ℕ} (hr : r ≤ n) (hj : r ≤ j) (g : x.G r) (z : Fin r → x.K) :
    upperLeftBlockEmbed n g.val * upperUnipotentColumn n r j z = upperUnipotentColumn n r j (g.val *ᵥ z) * upperLeftBlockEmbed n g.val := by
  rw [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.nCol_eq hj, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.nCol_eq hj]
  have := congrArg Units.val (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.Au_mul_Cu_eq_Cu_mulVec_mul_Au (n := n) hr hj g z)
  simp only [Units.val_mul] at this
  exact this

theorem row_pull {j : ℕ} (hr : r ≤ n) (hj : r < j) (g₁ g₂ : x.G r) (M : Matrix (Fin n) (Fin n) x.K)
    (v₁ v₂ : Fin r → x.K) :
    (lowerUnipotentRow n r j v₁)⁻¹ * ((upperLeftBlockEmbed n g₁.val)⁻¹ * M * upperLeftBlockEmbed n g₂.val) * lowerUnipotentRow n r j v₂ =
      (upperLeftBlockEmbed n g₁.val)⁻¹ * ((lowerUnipotentRow n r j (v₁ ᵥ* (g₁⁻¹).val))⁻¹ * M * lowerUnipotentRow n r j (v₂ ᵥ* (g₂⁻¹).val)) *
        upperLeftBlockEmbed n g₂.val := by
  have e1 : (lowerUnipotentRow n r j v₁)⁻¹ * (upperLeftBlockEmbed n g₁.val)⁻¹ = (upperLeftBlockEmbed n g₁.val)⁻¹ * (lowerUnipotentRow n r j (v₁ ᵥ* (g₁⁻¹).val))⁻¹ := by
    rw [← Matrix.mul_inv_rev, upperLeftBlockEmbed_unit_mul_rowUnipotent hr hj, Matrix.mul_inv_rev]
  calc (lowerUnipotentRow n r j v₁)⁻¹ * ((upperLeftBlockEmbed n g₁.val)⁻¹ * M * upperLeftBlockEmbed n g₂.val) * lowerUnipotentRow n r j v₂
      = ((lowerUnipotentRow n r j v₁)⁻¹ * (upperLeftBlockEmbed n g₁.val)⁻¹) * M * (upperLeftBlockEmbed n g₂.val * lowerUnipotentRow n r j v₂) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [e1, upperLeftBlockEmbed_unit_mul_rowUnipotent hr hj]; simp only [Matrix.mul_assoc]

theorem col_pull {j : ℕ} (hr : r ≤ n) (hj : r ≤ j) (g₁ g₂ : x.G r) (M : Matrix (Fin n) (Fin n) x.K)
    (z₁ z₂ : Fin r → x.K) :
    (upperUnipotentColumn n r j z₁)⁻¹ * ((upperLeftBlockEmbed n g₁.val)⁻¹ * M * upperLeftBlockEmbed n g₂.val) * upperUnipotentColumn n r j z₂ =
      (upperLeftBlockEmbed n g₁.val)⁻¹ * ((upperUnipotentColumn n r j (g₁.val *ᵥ z₁))⁻¹ * M * upperUnipotentColumn n r j (g₂.val *ᵥ z₂)) * upperLeftBlockEmbed n g₂.val := by
  have e1 : (upperUnipotentColumn n r j z₁)⁻¹ * (upperLeftBlockEmbed n g₁.val)⁻¹ = (upperLeftBlockEmbed n g₁.val)⁻¹ * (upperUnipotentColumn n r j (g₁.val *ᵥ z₁))⁻¹ := by
    rw [← Matrix.mul_inv_rev, upperLeftBlockEmbed_unit_mul_colUnipotent hr hj, Matrix.mul_inv_rev]
  calc (upperUnipotentColumn n r j z₁)⁻¹ * ((upperLeftBlockEmbed n g₁.val)⁻¹ * M * upperLeftBlockEmbed n g₂.val) * upperUnipotentColumn n r j z₂
      = ((upperUnipotentColumn n r j z₁)⁻¹ * (upperLeftBlockEmbed n g₁.val)⁻¹) * M * (upperLeftBlockEmbed n g₂.val * upperUnipotentColumn n r j z₂) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [e1, upperLeftBlockEmbed_unit_mul_colUnipotent hr hj]; simp only [Matrix.mul_assoc]
end mat

section meas
variable {x : LocalCorrespondence.LF} {r : ℕ}

abbrev mu2 (D : LocalCorrespondence.Ms x) (r : ℕ) : Measure ((Fin r → x.K) × (Fin r → x.K)) :=
  (Measure.pi fun _ => D.dx).prod (Measure.pi fun _ => D.dx)

theorem pair_subst (D : LocalCorrespondence.Ms x) (a₁ a₂ : x.G r) (f : (Fin r → x.K) × (Fin r → x.K) → ℂ) :
    ∫ y, f (y.1 ᵥ* a₁.val, y.2 ᵥ* a₂.val) ∂mu2 D r =
      ((‖a₁.val.det‖⁻¹ * ‖a₂.val.det‖⁻¹ : ℝ) : ℂ) * ∫ y, f y ∂mu2 D r := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let φ : ((Fin r → x.K) × (Fin r → x.K)) ≃ₜ ((Fin r → x.K) × (Fin r → x.K)) :=
    (SymplecticTransfer.vecMulH a₁).prodCongr (SymplecticTransfer.vecMulH a₂)
  have hφ : MeasurableEmbedding φ := φ.toMeasurableEquiv.measurableEmbedding
  have e : ∀ y, f (y.1 ᵥ* a₁.val, y.2 ᵥ* a₂.val) = f (φ y) := fun _ => rfl
  simp only [e]
  rw [← hφ.integral_map]
  have hm : (mu2 D r).map φ =
      (ENNReal.ofReal ‖a₁.val.det‖⁻¹ * ENNReal.ofReal ‖a₂.val.det‖⁻¹) • mu2 D r := by
    have h1 : (φ : _ → _) = Prod.map (fun y => y ᵥ* a₁.val) (fun y => y ᵥ* a₂.val) := rfl
    rw [h1, mu2, ← Measure.map_prod_map (f := fun y => y ᵥ* a₁.val) (g := fun y => y ᵥ* a₂.val) _ _
      (SymplecticTransfer.vecMulH a₁).continuous.measurable (SymplecticTransfer.vecMulH a₂).continuous.measurable, SymplecticTransfer.vec_map_vecMul, SymplecticTransfer.vec_map_vecMul, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul]
  rw [hm, integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
end meas

end ArtinGaloisProofs.SplitOrbitStepZero
