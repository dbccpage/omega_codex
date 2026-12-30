import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Folding
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.ZetaIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceFold
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G) {n r : ℕ}

def pe : Q.x.K →+* Q.y.K := (ArtinGaloisProofs.a5_l5s.eqv Q.e Q.deg1).symm.toRingHom

theorem embedding_apply_preimage (a : Q.x.K) : Q.e.f (pe Q a) = a := (ArtinGaloisProofs.a5_l5s.eqv Q.e Q.deg1).apply_symm_apply a
theorem pe_apply_embedding (a : Q.y.K) : pe Q (Q.e.f a) = a := (ArtinGaloisProofs.a5_l5s.eqv Q.e Q.deg1).symm_apply_apply a
theorem norm_embeddingPreimage (a : Q.x.K) : ‖pe Q a‖ = ‖a‖ := by
  rw [← ArtinGaloisProofs.a5_l5s.norm_f Q.e Q.deg1 (pe Q a), embedding_apply_preimage]
theorem continuous_embeddingPreimage : Continuous (pe Q) := (AddMonoidHomClass.isometry_of_norm (pe Q) (norm_embeddingPreimage Q)).continuous

def pv (v : Fin r → Q.x.K) : Fin r → Q.y.K := fun i => pe Q (v i)
theorem continuous_embeddingPreimage_vector : Continuous (pv Q (r := r)) := continuous_pi fun i => (continuous_embeddingPreimage Q).comp (continuous_apply i)
def pG (g : Q.x.G r) : Q.y.G r := Matrix.GeneralLinearGroup.map (pe Q) g
theorem val_embeddingPreimage_matrix_apply (g : Q.x.G r) (i j : Fin r) : (pG Q g).val i j = pe Q (g.val i j) := rfl
theorem det_embeddingPreimage_matrix (g : Q.x.G r) : (pG Q g).val.det = pe Q g.val.det := ((pe Q).map_det g.val).symm
theorem inv_pG_eq_pG_inv (g : Q.x.G r) : (pG Q g)⁻¹ = pG Q g⁻¹ :=
  (map_inv (Matrix.GeneralLinearGroup.map (n := Fin r) (pe Q)) g).symm
theorem pv_vecMul_eq_vecMul_pG (v : Fin r → Q.x.K) (g : Q.x.G r) : pv Q (v ᵥ* g.val) = pv Q v ᵥ* (pG Q g).val := by
  funext j; simp [pv, vecMul, dotProduct, val_embeddingPreimage_matrix_apply, map_sum, map_mul]

theorem lowerRightUnitriangular_mul_upperLeftBlockEmbed_comm (u : QL.Tri (n - r) → Q.x.K) (a : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.lrU n r u * upperLeftBlockEmbed n a = upperLeftBlockEmbed n a * Q.lrU n r u := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · rw [Finset.sum_eq_single i (fun c _ hc => by simp [QS.lrU, Ne.symm hc, hi]) (by simp),
      Finset.sum_eq_single j (fun c _ hc => by simp [QS.lrU, hc, Nat.not_le.2 hj]) (by simp)]
    simp [QS.lrU]
  · rw [Finset.sum_eq_single i (fun c _ hc => by simp [QS.lrU, Ne.symm hc, hi]) (by simp),
      Finset.sum_eq_zero fun c _ => ?_]
    · simp [QS.lrU, upperLeftBlockEmbed, hi, hj, show i ≠ j from fun e => hj (e ▸ hi)]
    · by_cases hc : c.val < r
      · simp [QS.lrU, hc, show c ≠ j from fun e => hj (e ▸ hc)]
      · simp [upperLeftBlockEmbed, hi, hc, show i ≠ c from fun e => hc (e ▸ hi)]
  · rw [Finset.sum_eq_zero fun c _ => ?_, Finset.sum_eq_single j (fun c _ hc => by simp [QS.lrU, hc, Nat.not_le.2 hj]) (by simp)]
    · simp [QS.lrU, upperLeftBlockEmbed, hi, hj, show i ≠ j from fun e => hi (e ▸ hj)]
    · by_cases hc : c.val < r
      · simp [QS.lrU, hi, Nat.not_le.2 hc, show i ≠ c from fun e => hi (e ▸ hc)]
      · simp [upperLeftBlockEmbed, hj, hc, show c ≠ j from fun e => hc (e ▸ hj)]
  · rw [Finset.sum_eq_single j (fun c _ hc => by simp [upperLeftBlockEmbed, hj, hc]) (by simp),
      Finset.sum_eq_single i (fun c _ hc => by simp [upperLeftBlockEmbed, hi, Ne.symm hc]) (by simp)]
    simp [upperLeftBlockEmbed, hi, hj]

theorem orbitPoint_mul_upperLeftBlockEmbed (hr : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) (h : Q.x.G r) :
    Q.sX n r X * upperLeftBlockEmbed n h.val = upperLeftBlockEmbed n h.val * Q.sX n r (fun i => X i ᵥ* (pG Q h).val) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hi : i.val < r
  · rw [Finset.sum_eq_single i (fun c _ hc => by simp [QS.sX, Ne.symm hc, Nat.not_le.2 hi]) (by simp)]
    by_cases hj : j.val < r
    · rw [Finset.sum_eq_single j (fun c _ hc => ?_) (by simp)]
      · simp [QS.sX]
      · by_cases hcr : c.val < r
        · simp [QS.sX, hc, Nat.not_le.2 hcr]
        · simp [upperLeftBlockEmbed, hi, hcr, show i ≠ c from fun e => hcr (e ▸ hi)]
    · rw [Finset.sum_eq_zero fun c _ => ?_]
      · simp [QS.sX, upperLeftBlockEmbed, hi, hj, show i ≠ j from fun e => hj (e ▸ hi)]
      · by_cases hcr : c.val < r
        · simp [QS.sX, hj, show c ≠ j from fun e => hj (e ▸ hcr)]
        · simp [upperLeftBlockEmbed, hi, hcr, show i ≠ c from fun e => hcr (e ▸ hi)]
  · rw [Finset.sum_eq_single i (f := fun c => upperLeftBlockEmbed n h.val i c * _) (fun c _ hc => by simp [upperLeftBlockEmbed, hi, Ne.symm hc]) (by simp)]
    by_cases hj : j.val < r
    · have hij : i ≠ j := fun e => hi (e ▸ hj)
      refine Eq.trans (Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr)
        (fun c : Fin r => 2 * Q.dv * Q.e.f (X ⟨i.val - r, by omega⟩ c) * h.val c ⟨j.val, hj⟩) (fun c : Fin n => Q.sX n r X i c * upperLeftBlockEmbed n h.val c j) (fun c hc => ?_) fun c => ?_).symm ?_
      · have hcr : ¬ c.val < r := fun l => hc ⟨⟨c.val, l⟩, rfl⟩
        simp [upperLeftBlockEmbed, hcr, show c ≠ j from fun e => hcr (e ▸ hj)]
      · have : i ≠ Fin.castLE hr c := fun e => hi (e ▸ c.isLt)
        simp [QS.sX, upperLeftBlockEmbed, this, hj, Nat.le_of_not_lt hi]
      · simp [QS.sX, upperLeftBlockEmbed, hi, hij, hj, Nat.le_of_not_lt hi, vecMul, dotProduct, map_sum, map_mul, val_embeddingPreimage_matrix_apply, embedding_apply_preimage, Finset.mul_sum, mul_assoc]
    · rw [Finset.sum_eq_single j (fun c _ hc => by simp [upperLeftBlockEmbed, hj, hc]) (by simp)]
      simp [QS.sX, upperLeftBlockEmbed, hi, hj]

theorem upperLeftBlockEmbed_mul₅ (hr : r ≤ n) (a b : Matrix (Fin r) (Fin r) Q.x.K) : upperLeftBlockEmbed n (a * b) = upperLeftBlockEmbed n a * upperLeftBlockEmbed n b :=
  (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_mul₂ hr a b).symm

theorem isUnit_upperLeftBlockEmbed (hr : r ≤ n) (h : Q.x.G r) : IsUnit (upperLeftBlockEmbed n h.val) :=
  ⟨⟨upperLeftBlockEmbed n h.val, upperLeftBlockEmbed n (h⁻¹).val, by rw [← upperLeftBlockEmbed_mul₅ Q hr, Units.mul_inv, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂],
    by rw [← upperLeftBlockEmbed_mul₅ Q hr, Units.inv_mul, ArtinGaloisProofs.WhittakerUnipotentIntegral₂.upperLeftBlockEmbed_one₂]⟩, rfl⟩

theorem Fa_mul_left_eq_Fa_vecMul (hr : r < n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (h a₁ a₂ : Q.x.G r) (xr : Fin r → Q.y.K) :
    Q.SplitPartialOrbitalIntegral n r Φ (h * a₁).val (h * a₂).val xr = Q.SplitPartialOrbitalIntegral n r Φ a₁.val a₂.val (xr ᵥ* (pG Q h).val) := by
  have := Q.Dy.haar
  have := Q.D.haar
  have : SigmaFinite Q.splitQuotientMeasure := SMul.sigmaFinite (μ := Q.D.dx) (Real.toNNReal _)
  set l := n - r - 1 with hl
  have hd : 0 < ‖h.val.det‖ := norm_pos_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero h)
  have hA : ∀ (u : QL.Tri (n - r) → Q.x.K) (X : Fin (n - r) → Fin r → Q.y.K),
      (Q.lrU n r u * upperLeftBlockEmbed n (h * a₁).val)⁻¹ * Q.sX n r X * upperLeftBlockEmbed n (h * a₂).val =
        (Q.lrU n r u * upperLeftBlockEmbed n a₁.val)⁻¹ * Q.sX n r (fun i => X i ᵥ* (pG Q h).val) * upperLeftBlockEmbed n a₂.val := by
    intro u X
    rw [Units.val_mul, Units.val_mul, upperLeftBlockEmbed_mul₅ Q hr.le, upperLeftBlockEmbed_mul₅ Q hr.le, ← Matrix.mul_assoc (Q.lrU n r u), lowerRightUnitriangular_mul_upperLeftBlockEmbed_comm,
      Matrix.mul_assoc (upperLeftBlockEmbed n h.val), Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.sX n r X), orbitPoint_mul_upperLeftBlockEmbed Q hr.le, Matrix.mul_assoc (upperLeftBlockEmbed n h.val),
      Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_upperLeftBlockEmbed Q hr.le h))]
  unfold QS.SplitPartialOrbitalIntegral
  simp only [hA]
  set P := Measure.pi fun _ : QL.Tri (n - r) => Q.splitQuotientMeasure
  set M := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu Q.Dy (Fin l × Fin r)
  let H : (Fin l × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K) → ℂ := fun p =>
    Φ ((Q.lrU n r p.2 * upperLeftBlockEmbed n a₁.val)⁻¹ * Q.sX n r (fun i => if e : i.val < l then (fun c => p.1 (⟨i.val, e⟩, c)) else
        xr ᵥ* (pG Q h).val) * upperLeftBlockEmbed n a₂.val) *
      conj ((Q.D.ψ (∑ q : QL.Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
  let T := ArtinGaloisProofs.LocalRankinSelbergIntegrals.vecMulHomeomorph (ArtinGaloisProofs.LocalRankinSelbergIntegrals.rowBlockDiagonalGL l (pG Q h))
  have hT : ∀ X, T X = fun p => ((fun c => X (p.1, c)) ᵥ* (pG Q h).val) p.2 := fun X =>
    ArtinGaloisProofs.LocalRankinSelbergIntegrals.vecMul_rowBlockDiagonal l (pG Q h).val X
  let c : ℝ := (‖h.val.det‖ ^ l)⁻¹
  have hm : MeasurePreserving T M (ENNReal.ofReal c • M) := by
    refine ⟨T.continuous.measurable, (ArtinGaloisProofs.LocalRankinSelbergIntegrals.map_vecMul_idx Q.Dy (ArtinGaloisProofs.LocalRankinSelbergIntegrals.rowBlockDiagonalGL l (pG Q h))).trans ?_⟩
    simp [c, ArtinGaloisProofs.LocalRankinSelbergIntegrals.rowBlockDiagonalGL, Matrix.GeneralLinearGroup.mkOfDetNeZero, ArtinGaloisProofs.LocalRankinSelbergIntegrals.det_rowBlockDiagonal, det_embeddingPreimage_matrix, norm_embeddingPreimage, M]
  have : SFinite (ENNReal.ofReal c • M) := inferInstance
  have hmp := hm.prod (MeasurePreserving.id P)
  have key : ∫ p, H (T p.1, p.2) ∂M.prod P = (c : ℂ) * ∫ p, H p ∂M.prod P := by
    refine (hmp.integral_comp (T.measurableEmbedding.prodMap MeasurableEmbedding.id) H).trans ?_
    rw [Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have e : ∀ p : (Fin l × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K),
      (fun i : Fin (n - r) => (if e : i.val < l then (fun c => p.1 (⟨i.val, e⟩, c)) else xr) ᵥ* (pG Q h).val) =
        fun i => if e : i.val < l then (fun c => T p.1 (⟨i.val, e⟩, c)) else xr ᵥ* (pG Q h).val := fun p => by
    funext i
    split_ifs with e
    · funext c; simp [hT]
    · rfl
  simp only [hl] at e ⊢
  simp only [e]
  refine Eq.trans (congrArg _ key) ?_
  rw [← mul_assoc]
  congr 1
  have hp : (0 : ℝ) ≤ ‖a₁.val.det‖ * ‖a₂.val.det‖ := by positivity
  rw [show ‖(h * a₁).val.det‖ * ‖(h * a₂).val.det‖ = ‖h.val.det‖ * ‖h.val.det‖ * (‖a₁.val.det‖ * ‖a₂.val.det‖) by
    simp only [Units.val_mul, det_mul, norm_mul]; ring]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hp, Complex.ofReal_mul (‖h.val.det‖),
    Complex.mul_cpow_ofReal_nonneg hd.le hd.le, ← Complex.cpow_add _ _ (by exact_mod_cast hd.ne'), mul_right_comm]
  convert one_mul _ using 2
  have hl' : ((n : ℂ) - r - 1) / 2 + ((n : ℂ) - r - 1) / 2 = (l : ℂ) := by
    rw [hl, Nat.cast_sub (by omega), Nat.cast_sub hr.le]; push_cast; ring
  rw [hl', Complex.cpow_natCast]
  simp only [c, Complex.ofReal_inv, Complex.ofReal_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hd.ne'))

theorem hat_mul (h : Q.x.G r) (f : (Fin r → Q.y.K) → ℂ) (b : Fin r → Q.y.K) :
    LocalCorrespondence.hat Q.Dy (fun v => f (v ᵥ* (pG Q h).val)) b =
      ((‖h.val.det‖⁻¹ : ℝ) : ℂ) * LocalCorrespondence.hat Q.Dy f ((pG Q h⁻¹).val *ᵥ b) := by
  have := Q.Dy.haar
  have e := SymplecticTransfer.integral_of_map (ArtinGaloisProofs.LocalRankinSelbergIntegrals.vecMulHomeomorph (pG Q h)) (by positivity)
    (ArtinGaloisProofs.LocalRankinSelbergIntegrals.map_vecMul_idx Q.Dy (pG Q h)) fun v => f v * (Q.Dy.ψ (v ⬝ᵥ ((pG Q h⁻¹).val *ᵥ b)) : ℂ)
  rw [det_embeddingPreimage_matrix, norm_embeddingPreimage] at e
  refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_)) e
  show f (v ᵥ* (pG Q h).val) * _ = f (v ᵥ* (pG Q h).val) * (Q.Dy.ψ ((v ᵥ* (pG Q h).val) ⬝ᵥ _) : ℂ)
  rw [← dotProduct_mulVec, mulVec_mulVec, ← Units.val_mul, ← inv_pG_eq_pG_inv, mul_inv_cancel, Units.val_one, one_mulVec]

end ArtinGaloisProofs.SplitPlaceFold
