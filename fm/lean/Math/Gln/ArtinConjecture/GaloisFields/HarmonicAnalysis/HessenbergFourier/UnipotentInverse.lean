import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.Unfolding
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.PartialFourierInversion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding
open scoped Classical NNReal
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
namespace ArtinGaloisProofs.HessenbergFourierIdentity
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem unip_lt (v : UnipotentIndex n → x.K) {i j : Fin n} (h : i < j) : unip v i j = v ⟨(i, j), h⟩ := by
  simp [unip, ne_of_lt h, h]

theorem unip_gt (v : UnipotentIndex n → x.K) {i j : Fin n} (h : j < i) : unip v i j = 0 := by
  simp [unip, ne_of_gt h, not_lt_of_gt h]

theorem unip_cont (i j : Fin n) : Continuous fun v : UnipotentIndex n → x.K => unip v i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [unip_lt _ h]; exact continuous_apply _
  · subst h; simp only [unip_diag]; exact continuous_const
  · simp only [unip_gt _ h]; exact continuous_const

def unipotentInverseCoords (v : UnipotentIndex n → x.K) : UnipotentIndex n → x.K := fun s => (unip v)⁻¹ s.1.1 s.1.2

theorem inv_eq_adj (v : UnipotentIndex n → x.K) : (unip v)⁻¹ = (unip v).adjugate := by
  rw [Matrix.inv_def, det_unip]; simp

theorem continuous_unipotentInverseCoords : Continuous (unipotentInverseCoords (x := x) (n := n)) := by
  refine continuous_pi fun s => ?_
  simp only [unipotentInverseCoords, inv_eq_adj]
  exact ((continuous_pi fun i => continuous_pi fun j => unip_cont (x := x) i j).matrix_adjugate.matrix_elem _ _)

theorem unip_inv_blockTriangular (v : UnipotentIndex n → x.K) : ((unip v)⁻¹).BlockTriangular id := by
  have : Invertible (unip v).det := by rw [det_unip]; exact invertibleOne
  have := Matrix.invertibleOfDetInvertible (unip v)
  exact Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_unip v)

theorem inv_diag (v : UnipotentIndex n → x.K) (i : Fin n) : (unip v)⁻¹ i i = 1 := by
  have hu : IsUnit (unip v).det := by rw [det_unip]; exact isUnit_one
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h
  · simpa [unip_diag] using h
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [unip_inv_blockTriangular v hk, zero_mul]
    · rw [unip_gt v hk, mul_zero]
  · simp

theorem unip_unipotentInverseCoords (v : UnipotentIndex n → x.K) : unip (unipotentInverseCoords v) = (unip v)⁻¹ := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · rw [unip_lt _ h]; rfl
  · subst h; rw [unip_diag, inv_diag]
  · rw [unip_gt _ h, unip_inv_blockTriangular v h]

theorem unip_coord (v : UnipotentIndex n → x.K) (s : UnipotentIndex n) : unip v s.1.1 s.1.2 = v s := by
  rw [unip_lt v s.2]

theorem ivc_involutive (v : UnipotentIndex n → x.K) : unipotentInverseCoords (unipotentInverseCoords v) = v := by
  funext s
  have hu : IsUnit (unip v).det := by rw [det_unip]; exact isUnit_one
  show (unip (unipotentInverseCoords v))⁻¹ s.1.1 s.1.2 = v s
  rw [unip_unipotentInverseCoords, Matrix.nonsing_inv_nonsing_inv _ hu, unip_coord]

def UnipotentInverseCorrection (s : UnipotentIndex n) (v : UnipotentIndex n → x.K) : x.K :=
  ∑ k : Fin n, if s.1.1 < k ∧ k < s.1.2 then unip v s.1.1 k * unip (unipotentInverseCoords v) k s.1.2 else 0

theorem term (v : UnipotentIndex n → x.K) {i j : Fin n} (hij : i < j) (k : Fin n) :
    unip v i k * unip (unipotentInverseCoords v) k j = (if k = i then unip (unipotentInverseCoords v) i j else 0) + (if k = j then unip v i j else 0) +
      (if i < k ∧ k < j then unip v i k * unip (unipotentInverseCoords v) k j else 0) := by
  rcases lt_trichotomy k i with h | h | h
  · rw [unip_gt v h, zero_mul, if_neg (ne_of_lt h), if_neg (ne_of_lt (h.trans hij)),
      if_neg (fun hh => absurd hh.1 (not_lt_of_gt h))]
    simp
  · subst h
    rw [unip_diag, one_mul, if_pos rfl, if_neg (ne_of_lt hij), if_neg (fun hh => lt_irrefl _ hh.1)]
    simp
  · rcases lt_trichotomy k j with h' | h' | h'
    · rw [if_neg (ne_of_gt h), if_neg (ne_of_lt h'), if_pos ⟨h, h'⟩]
      simp
    · subst h'
      rw [unip_diag (unipotentInverseCoords v), mul_one, if_neg (ne_of_gt h), if_pos rfl, if_neg (fun hh => lt_irrefl _ hh.2)]
      simp
    · rw [unip_gt _ h', mul_zero, if_neg (ne_of_gt (hij.trans h')), if_neg (ne_of_gt h'),
        if_neg (fun hh => absurd hh.2 (not_lt_of_gt h'))]
      simp

theorem unipotentInverseCoords_recursion (v : UnipotentIndex n → x.K) (s : UnipotentIndex n) : unipotentInverseCoords v s + v s + UnipotentInverseCorrection s v = 0 := by
  have hu : IsUnit (unip v).det := by rw [det_unip]; exact isUnit_one
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hu) s.1.1) s.1.2
  rw [← unip_unipotentInverseCoords, Matrix.mul_apply, Matrix.one_apply_ne (ne_of_lt s.2)] at h
  rw [Finset.sum_congr rfl (fun k _ => term v s.2 k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)] at h
  rw [unip_coord, unip_coord] at h
  exact h

def gap (s : UnipotentIndex n) : ℕ := s.1.2.val - s.1.1.val

theorem unipotentInverseCoords_congr_of_gap_le : ∀ (m : ℕ) (s : UnipotentIndex n), gap s = m → ∀ v v' : UnipotentIndex n → x.K,
    (∀ t, gap t ≤ m → v t = v' t) → unipotentInverseCoords v s = unipotentInverseCoords v' s := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hs v v' hv
    have e1 := unipotentInverseCoords_recursion v s
    have e2 := unipotentInverseCoords_recursion v' s
    have hP : UnipotentInverseCorrection s v = UnipotentInverseCorrection s v' := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [unip_lt v hk.1, unip_lt v' hk.1, unip_lt _ hk.2, unip_lt _ hk.2]
        congr 1
        · exact hv _ (by simp only [gap] at hs ⊢; have := s.2; omega)
        · exact ih (gap (⟨(k, s.1.2), hk.2⟩ : UnipotentIndex n)) (by simp only [gap] at hs ⊢; omega) _ rfl v v'
            fun t ht => hv t (by simp only [gap] at hs ht ⊢; omega)
      · rfl
    have := hv s (le_of_eq hs)
    linear_combination e1 - e2 - this - hP

theorem Pc_congr_of_gap_lt (s : UnipotentIndex n) (v v' : UnipotentIndex n → x.K) (hv : ∀ t, gap t < gap s → v t = v' t) : UnipotentInverseCorrection s v = UnipotentInverseCorrection s v' := by
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [unip_lt v hk.1, unip_lt v' hk.1, unip_lt _ hk.2, unip_lt _ hk.2]
    congr 1
    · exact hv _ (by simp only [gap]; have := s.2; omega)
    · exact unipotentInverseCoords_congr_of_gap_le _ _ rfl v v' fun t ht => hv t (by simp only [gap] at ht ⊢; omega)
  · rfl

theorem continuous_Pc (s : UnipotentIndex n) : Continuous (UnipotentInverseCorrection (x := x) s) := by
  refine continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact (unip_cont _ _).mul ((unip_cont _ _).comp continuous_unipotentInverseCoords)
  · exact continuous_const

def negInvCoordHomeomorph : (UnipotentIndex n → x.K) ≃ₜ (UnipotentIndex n → x.K) where
  toFun v := -unipotentInverseCoords v
  invFun w := unipotentInverseCoords (-w)
  left_inv v := by simp [ivc_involutive]
  right_inv w := by simp [ivc_involutive]
  continuous_toFun := continuous_unipotentInverseCoords.neg
  continuous_invFun := continuous_unipotentInverseCoords.comp continuous_neg

theorem negInvCoordHomeomorph_mp (D : LocalCorrespondence.Ms x) :
    MeasurePreserving (negInvCoordHomeomorph (x := x) (n := n)) (Measure.pi fun _ => D.dx) (Measure.pi fun _ => D.dx) := by
  have := D.haar
  have h := tri_mp D.dx (S := UnipotentIndex n) gap n (fun s v => UnipotentInverseCorrection s v) (fun s => (continuous_Pc s).measurable)
    (fun s v v' hv => Pc_congr_of_gap_lt s v v' hv) (fun s v hs => absurd hs (by simp only [gap, not_le]; omega))
  convert h using 1
  funext v s
  have := unipotentInverseCoords_recursion v s
  show -unipotentInverseCoords v s = v s + UnipotentInverseCorrection s v
  linear_combination -this

theorem integral_unipotentInverseCoords (D : LocalCorrespondence.Ms x) (G : (UnipotentIndex n → x.K) → ℂ) :
    ∫ v, G (unipotentInverseCoords v) ∂Measure.pi (fun _ => D.dx) = ∫ w, G (-w) ∂Measure.pi (fun _ => D.dx) := by
  have h := (negInvCoordHomeomorph_mp (n := n) D).integral_comp negInvCoordHomeomorph.measurableEmbedding (fun w => G (-w))
  simpa [negInvCoordHomeomorph] using h

end ArtinGaloisProofs.HessenbergFourierIdentity
