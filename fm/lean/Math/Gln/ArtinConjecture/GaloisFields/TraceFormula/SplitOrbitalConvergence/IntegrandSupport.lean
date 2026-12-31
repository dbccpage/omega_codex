import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.DeterminantsAndContinuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitalConvergence
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.EntryBoundsBallVolumes
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

abbrev PT (K : Type) (n r j : ℕ) : Type :=
  (Fin (j - r) × Fin r → K) × ((QL.TYd n r j → K) × (((QL.TYk n r j → K) × (Fin r × Fin (n - j - 1) → K)) ×
    ((QL.TYk n r j → K) × (Fin r × Fin (n - j - 1) → K))))

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G)

def SplitOrbitPoint (n r j : ℕ) (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : PT Q.x.K n r j) : Matrix (Fin n) (Fin n) Q.x.K :=
  (Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U)))⁻¹ *
    Q.sX n r (Q.shiftedIndicatorMatrix n r j) * Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2

def SectionOrbitPoint (n r j : ℕ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : PT Q.x.K n r j) :
    Matrix (Fin n) (Fin n) Q.x.K :=
  (Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * a₁))⁻¹ *
    Q.sX n r (Q.shiftedIndicatorMatrix n r j) * (Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed n a₂)

theorem factoredOrbitalIntegrand_eq {n r j : ℕ} (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) U p :
    Q.FactoredOrbitalIntegrand n r j Φ a₁ a₂ U p = Φ (SectionOrbitPoint Q n r j a₁ a₂ U p) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2) := rfl

theorem det_E {n r l : ℕ} (h : r ≤ n) (U : QL.Tri l → Q.x.K) : (Q.upperLeftEmbedSplit l r (Q.uT U)).det = 1 := by
  rw [← det_upperLeftBlockEmbed₂ Q h, det_upperLeftEmbed]

theorem Mf_eq_ulG_inv_mul_Nm_mul_ulG {n r j : ℕ} (h : r ≤ n) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) U p :
    SectionOrbitPoint Q n r j a₁ a₂ U p = (upperLeftBlockEmbed n a₁)⁻¹ * SplitOrbitPoint Q n r j U p * upperLeftBlockEmbed n a₂ := by
  rw [SectionOrbitPoint, SplitOrbitPoint, ← upperLeftBlockEmbed_mul_eq_of_le h, ← Matrix.mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

theorem det_sectionOrbitPoint {n r j : ℕ} (hr : r ≤ j) (hj : j < n) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) U p :
    (SectionOrbitPoint Q n r j a₁ a₂ U p).det = Ring.inverse a₁.det * a₂.det := by
  have h : r ≤ n := by omega
  rw [SectionOrbitPoint, det_mul, det_mul, det_nonsing_inv, det_mul, det_mul, det_upperLeftBlockEmbed₂ Q h, det_upperLeftBlockEmbed₂ Q h, det_mul, det_E Q h,
    det_factoredUnipotentSection Q hr hj, det_factoredUnipotentSection Q hr hj, det_lowerLeftUnipotent Q h]
  simp


theorem det_bd {m : ℕ} {A : Matrix (Fin m) (Fin m) Q.x.K} {R : ℝ} (h : EB A R) : ‖A.det‖ ≤ (m.factorial : ℝ) * R ^ m := by
  have := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : Q.x.K → ℝ)) (x := R) (A := A) (fun i j => h i j)
  simpa [nsmul_eq_mul, Fintype.card_fin] using this

theorem upperLeftBlockEmbed_one_of_le {n r : ℕ} (h : r ≤ n) : (upperLeftBlockEmbed n (1 : Matrix (Fin r) (Fin r) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K) = 1 := by
  rw [upperLeftBlockEmbed_eq_lowerBlockMatrix h, BB_identity_blocks]

theorem unit_det {r : ℕ} (a : Q.x.G r) : IsUnit a.val.det := Matrix.isUnits_det_units a

theorem eq_upperLeftBlockEmbed_mul_sectionOrbitPoint_mul {n r j : ℕ} (h : r ≤ n) (a₁ a₂ : Q.x.G r) U p :
    SplitOrbitPoint Q n r j U p = upperLeftBlockEmbed n a₁.val * SectionOrbitPoint Q n r j a₁.val a₂.val U p * upperLeftBlockEmbed n (a₂⁻¹).val := by
  have h1 : upperLeftBlockEmbed n a₁.val * (upperLeftBlockEmbed n a₁.val)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_upperLeftBlockEmbed₂ Q h]; exact unit_det Q a₁)
  have h2 : upperLeftBlockEmbed n a₂.val * upperLeftBlockEmbed n (a₂⁻¹).val = 1 := by rw [upperLeftBlockEmbed_mul_eq_of_le h, ← Units.val_mul, mul_inv_cancel, Units.val_one, upperLeftBlockEmbed_one_of_le Q h]
  rw [Mf_eq_ulG_inv_mul_Nm_mul_ulG Q h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]


theorem isUnit_det_sectionOrbitPoint {n r j : ℕ} (hr : r ≤ j) (hj : j < n) (a₁ a₂ : Q.x.G r) U p : IsUnit (SectionOrbitPoint Q n r j a₁.val a₂.val U p).det := by
  rw [det_sectionOrbitPoint Q hr hj]
  exact ((unit_det Q a₁).ringInverse).mul (unit_det Q a₂)

theorem upperLeftBlockEmbed_inv {n r : ℕ} (h : r ≤ n) (a : Q.x.G r) : (upperLeftBlockEmbed n a.val : Matrix (Fin n) (Fin n) Q.x.K)⁻¹ = upperLeftBlockEmbed n (a⁻¹).val :=
  inv_eq_right_inv (by rw [upperLeftBlockEmbed_mul_eq_of_le h, ← Units.val_mul, mul_inv_cancel, Units.val_one, upperLeftBlockEmbed_one_of_le Q h])

theorem Nm_inv_eq_ulG_mul_Mf_inv_mul_ulG {n r j : ℕ} (h : r ≤ n) (a₁ a₂ : Q.x.G r) U p :
    (SplitOrbitPoint Q n r j U p)⁻¹ = upperLeftBlockEmbed n a₂.val * (SectionOrbitPoint Q n r j a₁.val a₂.val U p)⁻¹ * upperLeftBlockEmbed n (a₁⁻¹).val := by
  rw [eq_upperLeftBlockEmbed_mul_sectionOrbitPoint_mul Q h a₁ a₂, Matrix.mul_inv_rev, Matrix.mul_inv_rev, upperLeftBlockEmbed_inv Q h, upperLeftBlockEmbed_inv Q h, inv_inv, Matrix.mul_assoc]

theorem supp {n r j : ℕ} (hr : r ≤ j) (hj : j < n) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (a₁ a₂ : Q.x.G r) :
    ∃ R : ℝ, ∀ U p, Φ (SectionOrbitPoint Q n r j a₁.val a₂.val U p) ≠ 0 → EB (SplitOrbitPoint Q n r j U p) R ∧ EB (SplitOrbitPoint Q n r j U p)⁻¹ R := by
  have h : r ≤ n := by omega
  have hn : n ≠ 0 := by omega
  obtain ⟨-, ⟨C, hC, hCd, hsupp⟩, -⟩ := hΦ
  obtain ⟨R₀, hR₀, hb₀⟩ := EB.of_cpt hC
  have hC' : IsCompact ((fun s : Matrix (Fin n) (Fin n) Q.x.K => s⁻¹) '' C) := by
    refine hC.image_of_continuousOn fun s hs => ContinuousAt.continuousWithinAt ?_
    refine continuousAt_matrix_inv _ ?_
    have := (hCd s hs).ne_zero
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ this
  obtain ⟨R₁, hR₁, hb₁⟩ := EB.of_cpt hC'
  obtain ⟨Ra, hRa, hba⟩ := EB.of_cpt (isCompact_singleton (x := (upperLeftBlockEmbed n a₁.val : Matrix (Fin n) (Fin n) Q.x.K)))
  obtain ⟨Rb, hRb, hbb⟩ := EB.of_cpt (isCompact_singleton (x := (upperLeftBlockEmbed n (a₂⁻¹).val : Matrix (Fin n) (Fin n) Q.x.K)))
  obtain ⟨Rc, hRc, hbc⟩ := EB.of_cpt (isCompact_singleton (x := (upperLeftBlockEmbed n a₂.val : Matrix (Fin n) (Fin n) Q.x.K)))
  obtain ⟨Rd, hRd, hbd⟩ := EB.of_cpt (isCompact_singleton (x := (upperLeftBlockEmbed n (a₁⁻¹).val : Matrix (Fin n) (Fin n) Q.x.K)))
  set κ : Q.x.K := Ring.inverse a₁.val.det * a₂.val.det with hκ
  have hκ0 : κ ≠ 0 := ((unit_det Q a₁).ringInverse.mul (unit_det Q a₂)).ne_zero
  have hκp : 0 < ‖κ‖ := norm_pos_iff.2 hκ0
  set t : ℝ := max 1 ((n.factorial : ℝ) * R₁ ^ n * ‖κ‖) with ht
  set t' : ℝ := max 1 ((n.factorial : ℝ) * R₀ ^ n * ‖κ‖⁻¹) with ht'
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht1' : 1 ≤ t' := le_max_left _ _
  refine ⟨max (Ra * (t * R₀ * Rb)) (Rc * (t' * R₁ * Rd)), fun U p hne => ?_⟩
  obtain ⟨-, z, hz⟩ := hsupp _ hne
  set M := SectionOrbitPoint Q n r j a₁.val a₂.val U p with hM
  have hMu : IsUnit M.det := isUnit_det_sectionOrbitPoint Q hr hj a₁ a₂ U p
  have hdM : M.det = κ := det_sectionOrbitPoint Q hr hj _ _ U p
  have hzM : EB ((z : Q.x.K) • M) R₀ := hb₀ _ hz
  have hinv : ((z : Q.x.K) • M)⁻¹ = (z⁻¹ : Q.x.Kˣ).val • M⁻¹ := inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, Matrix.mul_nonsing_inv _ hMu])
  have hzN : EB ((z⁻¹ : Q.x.Kˣ).val • M⁻¹) R₁ := hinv ▸ hb₁ _ ⟨_, hz, rfl⟩
  have hdet := det_bd Q hzN
  rw [det_smul, Fintype.card_fin, det_nonsing_inv, hdM, norm_mul, norm_pow] at hdet
  have hk : ‖Ring.inverse κ‖ = ‖κ‖⁻¹ := by rw [Ring.inverse_eq_inv', norm_inv]
  rw [hk] at hdet
  have hzp : ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ ^ n ≤ (n.factorial : ℝ) * R₁ ^ n * ‖κ‖ := by
    have := mul_le_mul_of_nonneg_right hdet hκp.le
    rwa [mul_assoc, inv_mul_cancel₀ hκp.ne', mul_one] at this
  have hz1 : ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ ≤ t := by
    rcases le_or_gt ‖((z⁻¹ : Q.x.Kˣ) : Q.x.K)‖ 1 with h1 | h1
    · exact h1.trans ht1
    · exact (le_self_pow₀ h1.le hn).trans (hzp.trans (le_max_right _ _))
  have hdet' := det_bd Q hzM
  rw [det_smul, Fintype.card_fin, hdM, norm_mul, norm_pow] at hdet'
  have hzp' : ‖(z : Q.x.K)‖ ^ n ≤ (n.factorial : ℝ) * R₀ ^ n * ‖κ‖⁻¹ := by
    have := mul_le_mul_of_nonneg_right hdet' (inv_nonneg.2 hκp.le)
    rwa [mul_assoc, mul_inv_cancel₀ hκp.ne', mul_one] at this
  have hz2 : ‖(z : Q.x.K)‖ ≤ t' := by
    rcases le_or_gt ‖(z : Q.x.K)‖ 1 with h1 | h1
    · exact h1.trans ht1'
    · exact (le_self_pow₀ h1.le hn).trans (hzp'.trans (le_max_right _ _))
  have bM : EB M (t * R₀) := fun i j => by
    have : M i j = ((z⁻¹ : Q.x.Kˣ) : Q.x.K) * ((z : Q.x.K) • M) i j := by simp [Matrix.smul_apply]
    rw [this, norm_mul]
    exact mul_le_mul hz1 (hzM i j) (norm_nonneg _) (zero_le_one.trans ht1)
  have bMi : EB M⁻¹ (t' * R₁) := fun i j => by
    have : M⁻¹ i j = (z : Q.x.K) * (((z⁻¹ : Q.x.Kˣ) : Q.x.K) • M⁻¹) i j := by simp [Matrix.smul_apply]
    rw [this, norm_mul]
    exact mul_le_mul hz2 (hzN i j) (norm_nonneg _) (zero_le_one.trans ht1')
  have h0 : (0 : ℝ) ≤ t * R₀ := mul_nonneg (zero_le_one.trans ht1) (zero_le_one.trans hR₀)
  have h0' : (0 : ℝ) ≤ t' * R₁ := mul_nonneg (zero_le_one.trans ht1') (zero_le_one.trans hR₁)
  constructor
  · rw [eq_upperLeftBlockEmbed_mul_sectionOrbitPoint_mul Q h a₁ a₂]
    have := ((hba _ rfl).mul bM (zero_le_one.trans hRa) h0).mul (hbb _ rfl) (mul_nonneg (zero_le_one.trans hRa) h0) (zero_le_one.trans hRb)
    exact (by simpa [mul_assoc] using this : EB _ _).mono (le_max_left _ _)
  · rw [Nm_inv_eq_ulG_mul_Mf_inv_mul_ulG Q h a₁ a₂]
    have := ((hbc _ rfl).mul bMi (zero_le_one.trans hRc) h0').mul (hbd _ rfl) (mul_nonneg (zero_le_one.trans hRc) h0') (zero_le_one.trans hRd)
    exact (by simpa [mul_assoc] using this : EB _ _).mono (le_max_right _ _)

theorem continuous_factoredUnipotentSection_fst {n r j : ℕ} : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j =>
    Q.factoredUnipotentSection n r j q.2.1 q.2.2.1 q.2.2.2.1.1 q.2.2.2.1.2 := by
  simp only [QS.factoredUnipotentSection]
  exact ((continuous_splitBlockSectionMatrix Q).comp (by fun_prop : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j =>
    (q.2.1, q.2.2.1, q.2.2.2.1.1))).matrix_mul ((continuous_upperRightUnipotent Q).comp (by fun_prop))

theorem continuous_factoredUnipotentSection_snd {n r j : ℕ} : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j =>
    Q.factoredUnipotentSection n r j 0 0 q.2.2.2.2.1 q.2.2.2.2.2 := by
  simp only [QS.factoredUnipotentSection]
  exact ((continuous_splitBlockSectionMatrix Q).comp (by fun_prop : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j =>
    ((0 : Fin (j - r) × Fin r → Q.x.K), (0 : QL.TYd n r j → Q.x.K), q.2.2.2.2.1))).matrix_mul ((continuous_upperRightUnipotent Q).comp (by fun_prop))

theorem continuous_sectionOrbitPoint {n r j : ℕ} (hr : r ≤ j) (hj : j < n) (a₁ a₂ : Q.x.G r) :
    Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j => SectionOrbitPoint Q n r j a₁.val a₂.val q.1 q.2 := by
  have h : r ≤ n := by omega
  have hA : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j =>
      Q.factoredUnipotentSection n r j q.2.1 q.2.2.1 q.2.2.2.1.1 q.2.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT q.1) * a₁.val) :=
    (continuous_factoredUnipotentSection_fst Q).matrix_mul ((continuous_upperLeftBlockEmbed Q).comp (((cont_upperLeftEmbed Q).comp ((continuous_unitriangular Q).comp continuous_fst)).matrix_mul continuous_const))
  have hI : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j =>
      (Q.factoredUnipotentSection n r j q.2.1 q.2.2.1 q.2.2.2.1.1 q.2.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT q.1) * a₁.val))⁻¹ := by
    refine continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (g := fun s : Matrix (Fin n) (Fin n) Q.x.K => s⁻¹) ?_ hA.continuousAt
    refine continuousAt_matrix_inv _ ?_
    have : (Q.factoredUnipotentSection n r j q.2.1 q.2.2.1 q.2.2.2.1.1 q.2.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT q.1) * a₁.val)).det ≠ 0 := by
      rw [det_mul, det_factoredUnipotentSection Q hr hj, det_upperLeftBlockEmbed₂ Q h, det_mul, det_E Q h, one_mul, one_mul]
      exact (unit_det Q a₁).ne_zero
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ this
  exact (hI.matrix_mul continuous_const).matrix_mul ((continuous_factoredUnipotentSection_snd Q).matrix_mul continuous_const)

theorem continuous_superdiagChar {n : ℕ} : Continuous fun u : Matrix (Fin n) (Fin n) Q.x.K => Q.splitOrbitalSuperdiagonalCharacter u := by
  have hψ := Q.D.cont
  unfold QS.splitOrbitalSuperdiagonalCharacter
  refine (continuous_subtype_val.comp hψ).comp ?_
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun c _ => ?_
  split_ifs
  · exact (continuous_apply c).comp (continuous_apply i)
  · exact continuous_const

theorem cont_f {n r j : ℕ} (hr : r ≤ j) (hj : j < n) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (a₁ a₂ : Q.x.G r) :
    Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j => Q.FactoredOrbitalIntegrand n r j Φ a₁.val a₂.val q.1 q.2 := by
  simp only [factoredOrbitalIntegrand_eq]
  have h1 : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j => Φ (SectionOrbitPoint Q n r j a₁.val a₂.val q.1 q.2) :=
    continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (g := Φ) (f := fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × PT Q.x.K n r j => SectionOrbitPoint Q n r j a₁.val a₂.val q.1 q.2)
        (phi_cont Q hΦ _ (isUnit_det_sectionOrbitPoint Q hr hj a₁ a₂ q.1 q.2)) (continuous_sectionOrbitPoint Q hr hj a₁ a₂).continuousAt
  exact (h1.mul (Complex.continuous_conj.comp ((continuous_superdiagChar Q).comp (continuous_factoredUnipotentSection_fst Q)))).mul ((continuous_superdiagChar Q).comp (continuous_factoredUnipotentSection_snd Q))

end ArtinGaloisProofs.SplitOrbitalConvergence
