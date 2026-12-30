import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse congruenceByInverse_mul normSq_det_mul_det_congruenceByInverse archimedeanHeight detF rationalToFiniteAdelic PosDefHermitianCell normalizedHeightGL actionNormalisingFactor)
open UnitaryCusps.UnitarySymmetricSpace₂.MajorantHeightValues (hermitianQuadraticValue₂ qv_congruenceByInverse qv_real_smul congruenceByInverse_smul congruenceByInverse_one_of_unitary congruenceByInverse_one_eq_diagonal posDef_diag qv_diagonal_single UTc det_eq_one_of_unitriangular inv_mulVec_single_zero_of_unitriangular det_congruenceByInverse_of_unitriangular)
open LocalHarmonicAnalysis.FlathNumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.t6_core
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
theorem posDefHermitianCell_eq {n : ℕ} (x y : PosDefHermitianCell E n) (c : ℝ) (hc : 0 < c) (h : ∀ w, x.1 w = (c : ℂ) • y.1 w) (hn : 0 < n) :
    x = y := by
  have hN : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) :=
    Fintype.card_pos_iff.2 ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩
  have e : (∏ w, (x.1 w).det) = (c : ℂ) ^ (n * Fintype.card (AutomorphicRepresentationsGL.CP E)) * ∏ w, (y.1 w).det := by
    simp only [h, det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_mul]
  rw [x.2.2, y.2.2, mul_one, ← Complex.ofReal_pow] at e
  have e' : c ^ (n * Fintype.card (AutomorphicRepresentationsGL.CP E)) = 1 := by exact_mod_cast e.symm
  have c1 : c = 1 := (pow_eq_one_iff_of_nonneg hc.le (Nat.mul_pos hn hN).ne').1 e'
  exact Subtype.ext (funext fun w => by rw [h w, c1, Complex.ofReal_one, one_smul])

variable {n : ℕ}

theorem glmap_cont {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : A →+* B) (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map f : GL ι A → GL ι B) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_map hf, Units.continuous_coe_inv.matrix_map hf⟩

theorem continuous_congruenceByInverse₂ {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι] {f : X → GL ι ℂ}
    {g : X → Matrix ι ι ℂ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => congruenceByInverse (f x) (g x) := by
  have h1 : Continuous fun x => ((f x)⁻¹).val := Units.continuous_coe_inv.comp hf
  exact (h1.matrix_conjTranspose.matrix_mul hg).matrix_mul h1

def av (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) (i : Fin n) : ℂ :=
  eC w ((d i)⁻¹).val * (Real.exp (-t i) : ℂ)

theorem inv_torus_eq_diagonal (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) :
    ((GeneralLinearGroup.map (eC w) (aT t * LocalHarmonicAnalysis.Red.dU d))⁻¹).val = diagonal (av d t w) := by
  rw [← map_inv, _root_.mul_inv_rev]
  show ((((LocalHarmonicAnalysis.Red.dU d)⁻¹).val * ((aT t)⁻¹).val).map (eC w)) = _
  show ((diagonal fun i => ((d i)⁻¹).val) * (diagonal fun i => (eA (-t i) : AdeleRingProduct E))).map (eC w) = _
  rw [diagonal_mul_diagonal, diagonal_map (map_zero _)]
  congr 1

theorem inverseDiagonalEntry_ne_zero (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) (i : Fin n) : av d t w i ≠ 0 :=
  mul_ne_zero (((d i)⁻¹).isUnit.map (eC w)).ne_zero (by exact_mod_cast (Real.exp_pos _).ne')

theorem continuous_inverseDiagonalEntry (w : AutomorphicRepresentationsGL.CP E) (i : Fin n) :
    Continuous fun p : (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ) => av p.1 p.2 w i := by
  unfold av
  have h1 : Continuous fun p : (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ) => eC w ((p.1 i)⁻¹).val :=
    (continuous_complexComponent w).comp (Units.continuous_coe_inv.comp ((continuous_apply i).comp continuous_fst))
  have h2 : Continuous fun p : (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ) => ((Real.exp (-p.2 i) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_apply i).comp continuous_snd).neg)
  exact h1.mul h2

theorem norm_sq_inverseDiagonalEntry_shift (d : Fin n → (AdeleRingProduct E)ˣ) (t t' : Fin n → ℝ) (m : ℝ) (ht : ∀ i, t' i = t i - m) (w : AutomorphicRepresentationsGL.CP E)
    (i : Fin n) : ‖av d t' w i‖ ^ 2 = Real.exp m ^ 2 * ‖av d t w i‖ ^ 2 := by
  rw [av, av, norm_mul, norm_mul, ht, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, neg_sub, Real.exp_sub, Real.exp_neg]
  field_simp

theorem norm_sq_inverseDiagonalEntry_eq_zero_mul_exp (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) (i : Fin n) :
    ‖av d t w i‖ ^ 2 = ‖av d 0 w i‖ ^ 2 * Real.exp (-t i) ^ 2 := by
  rw [av, av, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Pi.zero_apply, neg_zero, Real.exp_zero]
  ring

def UnnormalisedHermitianForm (p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ)) (w : AutomorphicRepresentationsGL.CP E) : Matrix (Fin n) (Fin n) ℂ :=
  congruenceByInverse (GeneralLinearGroup.map (eC w) p.1) (diagonal fun i => ((‖av p.2.1 p.2.2 w i‖ ^ 2 : ℝ) : ℂ))

theorem unnormalisedHermitianForm_posDef (p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ)) (w : AutomorphicRepresentationsGL.CP E) : (UnnormalisedHermitianForm p w).PosDef :=
  ArithmeticGroupCohomology.CMEmbeddingDeterminant.posDef_conj (posDef_diag fun i => pow_pos (norm_pos_iff.2 (inverseDiagonalEntry_ne_zero _ _ w i)) 2) _

theorem continuous_unnormalisedHermitianForm (w : AutomorphicRepresentationsGL.CP E) : Continuous fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ) => UnnormalisedHermitianForm p w :=
  continuous_congruenceByInverse₂ ((glmap_cont _ (continuous_complexComponent w)).comp continuous_fst) (Continuous.matrix_diagonal (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (((continuous_inverseDiagonalEntry w i).comp continuous_snd).norm.pow 2)))

theorem det_real {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ} (h : Q.PosDef) :
    Q.det = ((Q.det.re : ℝ) : ℂ) ∧ 0 < Q.det.re := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 h.det_pos
  exact ⟨Complex.ext rfl (by rw [Complex.ofReal_im]; exact h2.symm), h1⟩

abbrev Pt (E : Type) [Field E] [NumberField E] (n : ℕ) : Type := GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × (Fin n → ℝ)

theorem prod_det_unnormalisedHermitianForm_pos (p : Pt E n) : 0 < ∏ w, (UnnormalisedHermitianForm p w).det.re := Finset.prod_pos fun w _ => (det_real (unnormalisedHermitianForm_posDef p w)).2

def lam (p : Pt E n) : ℝ := (∏ w, (UnnormalisedHermitianForm p w).det.re) ^ (-((n * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℕ) : ℝ)⁻¹)

theorem lam_pos (p : Pt E n) : 0 < lam p := Real.rpow_pos_of_pos (prod_det_unnormalisedHermitianForm_pos p) _

theorem lam_cont : Continuous (lam (E := E) (n := n)) :=
  (continuous_finsetProd _ fun w _ => Complex.continuous_re.comp (continuous_unnormalisedHermitianForm w).matrix_det).rpow_const
    fun p => Or.inl (prod_det_unnormalisedHermitianForm_pos p).ne'

theorem card_pos : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) :=
  Fintype.card_pos_iff.2 ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩

theorem lam_pow (p : Pt E (n + 1)) :
    lam p ^ ((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E)) * ∏ w, (UnnormalisedHermitianForm p w).det.re = 1 := by
  have hK : (((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos n.succ_pos (card_pos (E := E))).ne'
  rw [lam, ← Real.rpow_mul_natCast (prod_det_unnormalisedHermitianForm_pos p).le, neg_mul, inv_mul_cancel₀ hK, Real.rpow_neg_one,
    inv_mul_cancel₀ (prod_det_unnormalisedHermitianForm_pos p).ne']

def Phi (p : Pt E (n + 1)) : PosDefHermitianCell E (n + 1) :=
  ⟨fun w => ((lam p : ℝ) : ℂ) • UnnormalisedHermitianForm p w, fun w => (unnormalisedHermitianForm_posDef p w).smul (Complex.zero_lt_real.2 (lam_pos p)), by
    simp only [det_smul, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [Finset.prod_congr rfl fun w _ => (det_real (unnormalisedHermitianForm_posDef p w)).1, ← Complex.ofReal_prod, ← pow_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, lam_pow, Complex.ofReal_one]⟩

theorem Phi_cont : Continuous (Phi (E := E) (n := n)) :=
  continuous_induced_rng.2 (continuous_pi fun w => (Complex.continuous_ofReal.comp lam_cont).smul (continuous_unnormalisedHermitianForm w))

theorem phi_eq (x : PosDefHermitianCell E (n + 1)) (p : Pt E (n + 1)) (c : ℝ) (hc : 0 < c) (h : ∀ w, x.1 w = (c : ℂ) • UnnormalisedHermitianForm p w) :
    x = Phi p :=
  posDefHermitianCell_eq x (Phi p) (c / lam p) (div_pos hc (lam_pos p)) (fun w => by
    rw [h w]
    show _ = _ • (((lam p : ℝ) : ℂ) • UnnormalisedHermitianForm p w)
    rw [smul_smul, Complex.ofReal_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (lam_pos p).ne')]) n.succ_pos

theorem unnormalisedHermitianForm_shift (u : GL (Fin n) (AdeleRingProduct E)) (d : Fin n → (AdeleRingProduct E)ˣ) (t t' : Fin n → ℝ) (m : ℝ) (ht : ∀ i, t' i = t i - m)
    (w : AutomorphicRepresentationsGL.CP E) : UnnormalisedHermitianForm (u, d, t') w = ((Real.exp m ^ 2 : ℝ) : ℂ) • UnnormalisedHermitianForm (u, d, t) w := by
  unfold UnnormalisedHermitianForm
  rw [← congruenceByInverse_smul]
  congr 1
  ext i j
  simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [norm_sq_inverseDiagonalEntry_shift d t t' m ht]
    push_cast
    ring
  · simp

theorem upperTriangular_complex_of_adelic {u : GL (Fin n) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (w : AutomorphicRepresentationsGL.CP E) : UTc (GeneralLinearGroup.map (eC w) u).val :=
  fun i j h => by
    show eC w (u.val i j) = _
    rw [hu i j h, one_apply, one_apply]
    split_ifs <;> simp

theorem det_unnormalisedHermitianForm {u : GL (Fin n) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (d : Fin n → (AdeleRingProduct E)ˣ) (t : Fin n → ℝ) (w : AutomorphicRepresentationsGL.CP E) :
    (UnnormalisedHermitianForm (u, d, t) w).det.re = ∏ i, ‖av d t w i‖ ^ 2 := by
  rw [UnnormalisedHermitianForm, det_congruenceByInverse_of_unitriangular (upperTriangular_complex_of_adelic hu w), det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]

theorem archimedeanHeight_e0 (Q : AutomorphicRepresentationsGL.CP E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    archimedeanHeight Q (Pi.single 0 1) = ∏ w, hermitianQuadraticValue₂ (Q w) (Pi.single 0 1) := by
  unfold archimedeanHeight hermitianQuadraticValue₂
  congr 1
  funext w
  have : (fun i => AutomorphicRepresentationsGL.coE w ((Pi.single 0 1 : Fin (n + 1) → E) i)) = Pi.single 0 1 := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  rw [this]

def normalisingFactorAtZero₂ (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) : ℝ :=
  (∏ w, ∏ i, ‖av d 0 w i‖ ^ 2) ^ (-(((n + 1) * Fintype.card (AutomorphicRepresentationsGL.CP E) : ℕ) : ℝ)⁻¹)
def Psi (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) : ℝ := normalisingFactorAtZero₂ d ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * ∏ w, ‖av d 0 w 0‖ ^ 2

theorem Psi_cont : Continuous (Psi (E := E) (n := n)) := by
  have h0 : ∀ (w : AutomorphicRepresentationsGL.CP E) (i : Fin (n + 1)), Continuous fun d : Fin (n + 1) → (AdeleRingProduct E)ˣ => ‖av d 0 w i‖ ^ 2 :=
    fun w i => ((continuous_inverseDiagonalEntry w i).comp (continuous_id.prodMk continuous_const)).norm.pow 2
  have hp : ∀ d : Fin (n + 1) → (AdeleRingProduct E)ˣ, 0 < ∏ w, ∏ i, ‖av d 0 w i‖ ^ 2 := fun d =>
    Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (inverseDiagonalEntry_ne_zero _ _ w i)) 2
  refine (((continuous_finsetProd _ fun w _ => continuous_finsetProd _ fun i _ => h0 w i).rpow_const
    fun d => Or.inl (hp d).ne').pow _).mul (continuous_finsetProd _ fun w _ => h0 w 0)

theorem lam_eq {u : GL (Fin (n + 1)) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) (t : Fin (n + 1) → ℝ)
    (ht : ∑ i, t i = 0) : lam (u, d, t) = normalisingFactorAtZero₂ d := by
  unfold lam normalisingFactorAtZero₂
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [det_unnormalisedHermitianForm hu]
  simp only [norm_sq_inverseDiagonalEntry_eq_zero_mul_exp d t w, Finset.prod_mul_distrib]
  have : ∏ i, Real.exp (-t i) ^ 2 = 1 := by
    rw [Finset.prod_pow, ← Real.exp_sum, Finset.sum_neg_distrib, ht, neg_zero, Real.exp_zero, one_pow]
  rw [this, mul_one]

theorem archimedeanHeight_iwasawaChart {u : GL (Fin (n + 1)) (AdeleRingProduct E)} (hu : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) (t : Fin (n + 1) → ℝ)
    (ht : ∑ i, t i = 0) :
    archimedeanHeight (Phi (u, d, t)).1 (Pi.single 0 1) = (Real.exp (-t 0) ^ 2) ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * Psi d := by
  rw [archimedeanHeight_e0]
  have : ∀ w, hermitianQuadraticValue₂ ((Phi (u, d, t)).1 w) (Pi.single 0 1) = normalisingFactorAtZero₂ d * (‖av d 0 w 0‖ ^ 2 * Real.exp (-t 0) ^ 2) := by
    intro w
    show hermitianQuadraticValue₂ (((lam (u, d, t) : ℝ) : ℂ) • UnnormalisedHermitianForm (u, d, t) w) _ = _
    rw [qv_real_smul, UnnormalisedHermitianForm, qv_congruenceByInverse, inv_mulVec_single_zero_of_unitriangular (upperTriangular_complex_of_adelic hu w), qv_diagonal_single, lam_eq hu d t ht, norm_sq_inverseDiagonalEntry_eq_zero_mul_exp]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Psi]
  ring

end ArtinGaloisProofs.t6_core
