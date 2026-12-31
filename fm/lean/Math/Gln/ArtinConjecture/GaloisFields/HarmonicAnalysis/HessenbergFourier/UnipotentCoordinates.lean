import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.UnipotentInverse
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding
open scoped Classical NNReal
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
namespace ArtinGaloisProofs.HessenbergFourierIdentity
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev rN (n : ℕ) : ℕ := Fintype.card (UnipotentIndex n)
def eN (n : ℕ) : Fin (rN n) ≃ UnipotentIndex n := (Fintype.equivFin (UnipotentIndex n)).symm

def MatrixOfParts (p : (Fin (rN n) → x.K) × (HessenbergIndex n → x.K)) : Fin n → Fin n → x.K := fun i j =>
  if hij : i ≤ j then p.2 ⟨(i, j), hij⟩ else p.1 ((eN n).symm ⟨(j, i), lt_of_not_ge hij⟩)

theorem matrixOfParts_cont : Continuous (MatrixOfParts (x := x) (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold MatrixOfParts
  split_ifs
  · exact (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_fst

def lowEq (n : ℕ) : {p : Fin n × Fin n // ¬ p.1 ≤ p.2} ≃ Fin (rN n) where
  toFun p := (eN n).symm ⟨(p.1.2, p.1.1), lt_of_not_ge p.2⟩
  invFun k := ⟨((eN n k).1.2, (eN n k).1.1), not_le.2 (eN n k).2⟩
  left_inv p := by simp
  right_inv k := by simp

theorem prod_split (f : Fin n → Fin n → ENNReal) :
    ∏ i, ∏ j, f i j = (∏ k, f (eN n k).1.2 (eN n k).1.1) * ∏ s : HessenbergIndex n, f s.1.1 s.1.2 := by
  rw [← Fintype.prod_prod_type' (f := f), ← Fintype.prod_subtype_mul_prod_subtype (fun p : Fin n × Fin n => p.1 ≤ p.2), mul_comm]
  congr 1
  exact Fintype.prod_equiv (lowEq n) _ _ fun p => by simp [lowEq]

theorem matrixOfParts_mp (D : LocalCorrespondence.Ms x) :
    MeasurePreserving (MatrixOfParts (x := x) (n := n))
      ((ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin (rN n))).prod (Measure.pi fun _ : HessenbergIndex n => D.dx)) (muM D n) := by
  have := D.haar
  refine ⟨matrixOfParts_cont.measurable, ?_⟩
  refine (Measure.pi_eq_generateFrom (C := fun _ => Set.pi Set.univ '' Set.pi Set.univ fun _ => {s : Set x.K | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => D.dx.toFiniteSpanningSetsIn) ?_).symm
  intro s hs
  choose t ht hst using hs
  have hm : ∀ i j, MeasurableSet (t i j) := fun i j => ht i j (Set.mem_univ _)
  rw [Measure.map_apply matrixOfParts_cont.measurable (MeasurableSet.univ_pi fun i => hst i ▸ MeasurableSet.univ_pi (hm i))]
  have e : MatrixOfParts ⁻¹' Set.pi Set.univ s = (Set.pi Set.univ fun k => t (eN n k).1.2 (eN n k).1.1) ×ˢ
      (Set.pi Set.univ fun s : HessenbergIndex n => t s.1.1 s.1.2) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, ← hst]
    constructor
    · intro h
      refine ⟨fun k => ?_, fun s => ?_⟩
      · have := h (eN n k).1.2 (eN n k).1.1
        simp only [MatrixOfParts, not_le.2 (eN n k).2, dif_neg, not_false_eq_true] at this
        simpa using this
      · have := h s.1.1 s.1.2
        simpa [MatrixOfParts, s.2] using this
    · rintro ⟨h1, h2⟩ i j
      by_cases hij : i ≤ j
      · simpa [MatrixOfParts, hij] using h2 ⟨(i, j), hij⟩
      · have := h1 ((eN n).symm ⟨(j, i), lt_of_not_ge hij⟩)
        simpa [MatrixOfParts, hij] using this
  rw [e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp_rw [← hst, Measure.pi_pi]
  exact (prod_split (n := n) fun i j => D.dx (t i j)).symm

theorem sum_sum_dite_lt_eq_sum (f : UnipotentIndex n → x.K) :
    ∑ i : Fin n, ∑ j : Fin n, (if h : i < j then f ⟨(i, j), h⟩ else 0) = ∑ s : UnipotentIndex n, f s := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if h : i < j then f ⟨(i, j), h⟩ else 0),
    ← Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n => p.1 < p.2)]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {p : Fin n × Fin n // ¬ p.1 < p.2})) (fun p _ => dif_neg p.2), add_zero]
  exact Finset.sum_congr rfl fun s _ => dif_pos s.2

def hessenbergTrace (h : HessenbergIndex n → x.K) : x.K := ∑ i : Fin n, h ⟨(i, i), le_rfl⟩

theorem trace_matrixOfParts (w : UnipotentIndex n → x.K) (p : (Fin (rN n) → x.K) × (HessenbergIndex n → x.K)) :
    trace (unip w * Matrix.of (MatrixOfParts p)) = hessenbergTrace p.2 + ∑ k, w (eN n k) * p.1 k := by
  have t : ∀ i j : Fin n, unip w i j * MatrixOfParts p j i =
      (if i = j then p.2 ⟨(i, i), le_rfl⟩ else 0) + (if h : i < j then w ⟨(i, j), h⟩ * p.1 ((eN n).symm ⟨(i, j), h⟩) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [unip_lt _ h, if_neg (ne_of_lt h), dif_pos h, zero_add]
      simp [MatrixOfParts, not_le.2 h]
    · subst h; simp [unip_diag, MatrixOfParts]
    · rw [unip_gt _ h, zero_mul, if_neg (ne_of_gt h), dif_neg (not_lt_of_gt h)]; simp
  simp only [trace, diag, Matrix.mul_apply, Matrix.of_apply, t, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [sum_sum_dite_lt_eq_sum (fun s => w s * p.1 ((eN n).symm s))]
  congr 1
  exact (Equiv.sum_comp (eN n) (fun s => w s * p.1 ((eN n).symm s))).symm.trans (by simp)

def superdiagonalSum₇ (v : UnipotentIndex n → x.K) : x.K := ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then unip v i j else 0

theorem sdv_eq_sum_superdiagonal (v : UnipotentIndex n → x.K) :
    superdiagonalSum₇ v = ∑ s : UnipotentIndex n, if s.1.1.val + 1 = s.1.2.val then v s else 0 := by
  rw [← sum_sum_dite_lt_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val + 1 = j.val
  · have hl : i < j := by rw [Fin.lt_def]; omega
    rw [if_pos h, dif_pos hl, if_pos h, unip_lt _ hl]
  · rw [if_neg h]
    split_ifs <;> simp_all

theorem sdv_ivc_eq_neg (v : UnipotentIndex n → x.K) : superdiagonalSum₇ (unipotentInverseCoords v) = -superdiagonalSum₇ v := by
  rw [sdv_eq_sum_superdiagonal, sdv_eq_sum_superdiagonal, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · have hP : UnipotentInverseCorrection s v = 0 := Finset.sum_eq_zero fun k _ => by
      rw [if_neg]; rintro ⟨h1, h2⟩
      rw [Fin.lt_def] at h1 h2; omega
    have := unipotentInverseCoords_recursion v s
    rw [hP] at this; linear_combination this
  · simp

theorem superdiagonalSum_neg (v : UnipotentIndex n → x.K) : superdiagonalSum₇ (-v) = -superdiagonalSum₇ v := by
  rw [sdv_eq_sum_superdiagonal, sdv_eq_sum_superdiagonal, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

theorem sdv_comp_eN_symm_eq_dotProduct (z : Fin (rN n) → x.K) :
    superdiagonalSum₇ (fun s => z ((eN n).symm s)) =
      (fun k => if (eN n k).1.1.val + 1 = (eN n k).1.2.val then (1 : x.K) else 0) ⬝ᵥ z := by
  rw [sdv_eq_sum_superdiagonal, ← Equiv.sum_comp (eN n)]
  simp only [dotProduct, ite_mul, one_mul, zero_mul, Equiv.symm_apply_apply]

theorem matrixOfParts_hess (h : HessenbergIndex n → x.K) :
    MatrixOfParts ((fun k => if (eN n k).1.1.val + 1 = (eN n k).1.2.val then (1 : x.K) else 0), h) = hess h := by
  funext i j
  simp only [MatrixOfParts, hess, Matrix.of_apply]
  split_ifs with h1 h2 h3 h3 <;> simp_all

theorem trace_hess (h : HessenbergIndex n → x.K) : trace (hess h) = hessenbergTrace h := by
  simp [trace, hess, hessenbergTrace]

theorem norm_y_le (p : (Fin (rN n) → x.K) × (HessenbergIndex n → x.K)) : ‖p.1‖ ≤ ‖MatrixOfParts p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  have h1 := norm_le_pi_norm (MatrixOfParts p (eN n k).1.2) (eN n k).1.1
  have h2 := norm_le_pi_norm (MatrixOfParts p) (eN n k).1.2
  have : MatrixOfParts p (eN n k).1.2 (eN n k).1.1 = p.1 k := by simp [MatrixOfParts, not_le.2 (eN n k).2]
  rw [this] at h1; exact h1.trans h2

theorem norm_h_le (p : (Fin (rN n) → x.K) × (HessenbergIndex n → x.K)) : ‖p.2‖ ≤ ‖MatrixOfParts p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s => ?_
  have h1 := norm_le_pi_norm (MatrixOfParts p s.1.1) s.1.2
  have h2 := norm_le_pi_norm (MatrixOfParts p) s.1.1
  have : MatrixOfParts p s.1.1 s.1.2 = p.2 s := by simp [MatrixOfParts, s.2]
  rw [this] at h1; exact h1.trans h2

theorem norm_matrixOfParts_sub (y y0 : Fin (rN n) → x.K) (h : HessenbergIndex n → x.K) :
    ‖MatrixOfParts (y + y0, h) - MatrixOfParts (y, h)‖ ≤ ‖y0‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  simp only [Pi.sub_apply, MatrixOfParts]
  split_ifs
  · simp
  · simp only [Pi.add_apply, add_sub_cancel_left]; exact norm_le_pi_norm _ _

end ArtinGaloisProofs.HessenbergFourierIdentity
