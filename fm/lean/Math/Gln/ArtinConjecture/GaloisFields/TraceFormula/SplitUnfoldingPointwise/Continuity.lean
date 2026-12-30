import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.Involution
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem unfolding_integrand_pointwise_eq {m r' : ℕ} (h : 2 * (r' + 1) < m + 1) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (u₁ : IsUnit a₁.det) (u₂ : IsUnit a₂.det) (q) :
    Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ ((-(2 * Q.dv)) • a₁) ((2 * Q.dv) • a₂) (unfoldingChangeOfVariables Q h a₁ a₂ q).1 (unfoldingChangeOfVariables Q h a₁ a₂ q).2 =
      Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) q.1.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) q.1.2) Φ)
        a₁ a₂ q.2 * (Q.D.ψ (q.1.2 (Fin.last r') - q.1.1 (Fin.last r')) : ℂ) := by
  obtain ⟨⟨z₁, z₂⟩, bA, ⟨bB₁, zz₁⟩, ⟨bB₂, zz₂⟩⟩ := q
  simp only [unfoldingChangeOfVariables, QS.SplitUnfoldingIntegrand, QS.SplitOrbitalIntegrand, QS.twoSidedTranslate]
  rw [arg Q h a₁ a₂ u₁ u₂ z₁ z₂ bA bB₁ bB₂ zz₁ zz₂]
  have hc := chars Q h (by omega) a₁ a₂ ((-(2 * Q.dv)) • a₁)⁻¹ ((2 * Q.dv) • a₂)⁻¹ z₁ z₂ bA bB₁ bB₂ zz₁ zz₂
  have hl : (⟨r' + 1 - 1, by omega⟩ : Fin (r' + 1)) = Fin.last r' := Fin.ext (by simp)
  simp only [hl] at hc
  rw [show ∀ P A B C D : ℂ, P * A * B * C * D = P * (A * B * C * D) from fun _ _ _ _ _ => by ring, hc]
  simp only [mul_assoc]

theorem psi_cont {n : ℕ} {α : Type} [TopologicalSpace α] {M : α → Matrix (Fin n) (Fin n) Q.x.K} (hM : Continuous M) :
    Continuous fun p => Q.splitSuperdiagonalCharacter (M p) := by
  refine continuous_subtype_val.comp (Q.D.cont.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_))
  split_ifs
  · exact hM.matrix_elem _ _
  · exact continuous_const

theorem det_uT_eq_one {r : ℕ} (b : QL.Tri r → Q.x.K) : (Q.uT b).det = 1 := by rw [unitriangular_eq_unitriangularMatrix]; exact det_unitriangularMatrix₂ b

theorem s0_unit {n r : ℕ} (h : 2 * r < n) : IsUnit (blockSwapMatrix n r : Matrix (Fin n) (Fin n) Q.x.K).det :=
  have e : (blockSwapMatrix n r : Matrix (Fin n) (Fin n) Q.x.K).det * (blockSwapMatrix n r : Matrix (Fin n) (Fin n) Q.x.K).det = 1 := by
    rw [← det_mul, s0_sq Q h, det_one]
  ⟨⟨_, _, e, e⟩, rfl⟩

theorem f_cont {m r' : ℕ} (h : 2 * (r' + 1) < m + 1) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hT : Q.Test ω Φ) (c₁ c₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (h₁ : c₁.det ≠ 0) (h₂ : c₂.det ≠ 0) :
    Continuous fun q : ((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) ×
        (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) =>
      Q.SplitUnfoldingIntegrand (m + 1) (r' + 1) Φ c₁ c₂ q.1 q.2 := by
  have hu : ∀ {c : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K}, c.det ≠ 0 → Continuous (fun b : QL.Tri (r' + 1) → Q.x.K => Q.uT b * c) :=
    fun _ => (ArtinGaloisProofs.SplitWhittakerFold.continuous_unitriangular_map Q).matrix_mul continuous_const
  have hN₁ : Continuous fun q : ((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) ×
        (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) =>
      upperLeftBlockEmbed (m + 1) (Q.uT q.1.1 * c₁) * Q.splitLocalYElement (m + 1) (r' + 1) q.2.1.1 q.2.1.2 :=
    ((continuous_upperLeftBlockEmbed₃ Q _ _).comp ((hu h₁).comp continuous_fst.fst)).matrix_mul ((continuous_splitLocalYElement Q _ _).comp continuous_snd.fst)
  have hN₂ : Continuous fun q : ((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) ×
        (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) =>
      upperLeftBlockEmbed (m + 1) (Q.uT q.1.2 * c₂) * Q.splitLocalYElement (m + 1) (r' + 1) 0 q.2.2 :=
    ((continuous_upperLeftBlockEmbed₃ Q _ _).comp ((hu h₂).comp continuous_fst.snd)).matrix_mul
      ((continuous_splitLocalYElement Q _ _).comp (continuous_const.prodMk continuous_snd.snd))
  have d₁ : ∀ q : ((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) ×
        (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)),
      (upperLeftBlockEmbed (m + 1) (Q.uT q.1.1 * c₁) * Q.splitLocalYElement (m + 1) (r' + 1) q.2.1.1 q.2.1.2).det = c₁.det := fun q => by
    rw [det_mul, det_splitLocalYElement₂, upperLeftBlockEmbed_eq_upperLeftBlockEmbed2, det_upperLeftBlockEmbed2 (by omega), det_mul, det_uT_eq_one]; ring
  have d₂ : ∀ q : ((QL.Tri (r' + 1) → Q.x.K) × (QL.Tri (r' + 1) → Q.x.K)) ×
        (((QL.InertMiddleCoordinates (m + 1) (r' + 1) → Q.x.K) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)) × (QL.OffBlockIndex (m + 1) (r' + 1) → Q.x.K)),
      (upperLeftBlockEmbed (m + 1) (Q.uT q.1.2 * c₂) * Q.splitLocalYElement (m + 1) (r' + 1) 0 q.2.2).det = c₂.det := fun q => by
    rw [det_mul, det_splitLocalYElement₂, upperLeftBlockEmbed_eq_upperLeftBlockEmbed2, det_upperLeftBlockEmbed2 (by omega), det_mul, det_uT_eq_one]; ring
  have hM := ((cont_inv hN₁ fun q => by rw [d₁]; exact h₁).matrix_mul
    (continuous_const (y := (blockSwapMatrix (m + 1) (r' + 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K)))).matrix_mul hN₂
  have hΦ := ArtinGaloisProofs.SplitWhittakerFold.cont_Test Q hT hM fun q => by
    rw [det_mul, det_mul]
    refine ((Matrix.isUnit_nonsing_inv_det _ ?_).mul (s0_unit Q h)).mul ?_
    · rw [d₁]; exact isUnit_iff_ne_zero.2 h₁
    · rw [d₂]; exact isUnit_iff_ne_zero.2 h₂
  simp only [QS.SplitUnfoldingIntegrand]
  refine (((hΦ.mul (Complex.continuous_conj.comp (psi_cont Q ((continuous_splitLocalYElement Q _ _).comp continuous_snd.fst)))).mul
    (psi_cont Q ((continuous_splitLocalYElement Q _ _).comp (continuous_const.prodMk continuous_snd.snd)))).mul
    (Complex.continuous_conj.comp ((ArtinGaloisProofs.SplitWhittakerFold.unitriangularCharacter_continuous Q).comp continuous_fst.fst))).mul
    ((ArtinGaloisProofs.SplitWhittakerFold.unitriangularCharacter_continuous Q).comp continuous_fst.snd)

theorem continuous_splitCharacter_comp {n : ℕ} {α : Type} [TopologicalSpace α] {M : α → Matrix (Fin n) (Fin n) Q.x.K} (hM : Continuous M) :
    Continuous fun p => Q.splitOrbitalSuperdiagonalCharacter (M p) := psi_cont Q hM

theorem g_cont {m r' : ℕ} (h : 2 * (r' + 1) < m + 1) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}
    (hT : Q.Test ω Φ) (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (h₁ : a₁.det ≠ 0) (h₂ : a₂.det ≠ 0) :
    Continuous fun q : ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × ((QL.TA (m + 1) (r' + 1) → Q.x.K) ×
        (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) ×
          ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))) =>
      Q.SplitOrbitalIntegrand (m + 1) (r' + 1) (Q.twoSidedTranslate (Q.nUp (m + 1) (r' + 1) (r' + 1) q.1.1) (Q.nUp (m + 1) (r' + 1) (r' + 1) q.1.2) Φ)
        a₁ a₂ q.2 := by
  have hP₁ : Continuous fun q : ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × ((QL.TA (m + 1) (r' + 1) → Q.x.K) ×
        (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) ×
          ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))) => Q.splitUnipotentSection (m + 1) (r' + 1) q.2.1 q.2.2.1.1 q.2.2.1.2 * upperLeftBlockEmbed (m + 1) a₁ :=
    ((continuous_splitUnipotentSection_prod Q (m + 1) (r' + 1)).comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)).matrix_mul continuous_const
  have hP₂ : Continuous fun q : ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × ((QL.TA (m + 1) (r' + 1) → Q.x.K) ×
        (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) ×
          ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))) => Q.splitUnipotentSection (m + 1) (r' + 1) 0 q.2.2.2.1 q.2.2.2.2 * upperLeftBlockEmbed (m + 1) a₂ :=
    ((continuous_splitUnipotentSection_prod Q (m + 1) (r' + 1)).comp (continuous_const.prodMk continuous_snd.snd.snd)).matrix_mul continuous_const
  have dP : ∀ (bA : QL.TA (m + 1) (r' + 1) → Q.x.K) bB zz (a : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K),
      (Q.splitUnipotentSection (m + 1) (r' + 1) bA bB zz * upperLeftBlockEmbed (m + 1) a).det = a.det := fun bA bB zz a => by
    rw [det_mul, splitUnipotentSection_det_eq_one, upperLeftBlockEmbed_eq_upperLeftBlockEmbed2, det_upperLeftBlockEmbed2 (by omega), one_mul]
  have hZ₁ : Continuous fun q : ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × ((QL.TA (m + 1) (r' + 1) → Q.x.K) ×
        (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) ×
          ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))) => Q.nUp (m + 1) (r' + 1) (r' + 1) q.1.1 :=
    (nUp_cont Q (m + 1) (r' + 1)).comp continuous_fst.fst
  have hZ₂ : Continuous fun q : ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × ((QL.TA (m + 1) (r' + 1) → Q.x.K) ×
        (((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)) ×
          ((QL.UpperTriangularTailIndex (m + 1) (r' + 1) → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - (r' + 1) - 1) → Q.x.K)))) => Q.nUp (m + 1) (r' + 1) (r' + 1) q.1.2 :=
    (nUp_cont Q (m + 1) (r' + 1)).comp continuous_fst.snd
  have hM := (((cont_inv hZ₁ fun q => by rw [nUp_det]; exact one_ne_zero).matrix_mul
    (((cont_inv hP₁ fun q => by rw [dP]; exact h₁).matrix_mul
      (continuous_const (y := Q.sX (m + 1) (r' + 1) (Q.eRS (m + 1) (r' + 1))))).matrix_mul hP₂)).matrix_mul hZ₂)
  have hΦ := ArtinGaloisProofs.SplitWhittakerFold.cont_Test Q hT hM fun q => by
    simp only [det_mul, det_nonsing_inv, nUp_det, dP, det_orbitPoint_representative Q h, Ring.inverse_one, one_mul, mul_one]
    rw [Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (inv_ne_zero h₁) h₂)
  simp only [QS.SplitOrbitalIntegrand, QS.twoSidedTranslate]
  exact (hΦ.mul (Complex.continuous_conj.comp (continuous_splitCharacter_comp Q ((continuous_splitUnipotentSection_prod Q (m + 1) (r' + 1)).comp
    (continuous_snd.fst.prodMk continuous_snd.snd.fst))))).mul
    (continuous_splitCharacter_comp Q ((continuous_splitUnipotentSection_prod Q (m + 1) (r' + 1)).comp (continuous_const.prodMk continuous_snd.snd.snd)))

end ArtinGaloisProofs.SplitUnfolding
