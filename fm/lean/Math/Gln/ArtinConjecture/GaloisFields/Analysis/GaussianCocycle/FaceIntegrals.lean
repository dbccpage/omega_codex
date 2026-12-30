import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianCocycle.DerivativeBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Matrix MeasureTheory ArtinSoluble.Z.K ArtinGalois.Z Filter Topology
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GaussianCocycleRelation
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

theorem Tf_insertNth_eq_add_smul {g : ℕ} (H : Fin (g + 1) → Matrix J J ℂ) (i : Fin (g + 1)) (x : ℝ) (t' : Fin g → ℝ) :
    CombinationAsFunction H (i.insertNth x t') = CombinationAsFunction H (i.insertNth 0 t') + (x : ℂ) • MatrixAsFunction H i := by
  simp only [CombinationAsFunction, MatrixAsFunction, T, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Complex.ofReal_zero, zero_smul, zero_add]
  exact add_comm _ _

theorem Bw_one_le_inv {r : ℝ} (hr : 1 ≤ r) : TwoSidedDecayWeight 1 r ≤ r⁻¹ := by
  unfold TwoSidedDecayWeight
  split_ifs with h
  · have : r = 1 := le_antisymm h hr
    simp [this]
  · simp

theorem fundamental_theorem_calculus_insertNth (h1 : T1a) (h2 : ThetaDecayAtZero) {α : Frac J} (hα : Good α) {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ)
    (hH : ∀ k, (H k : J → J → ℂ) ∈ Dom J) (i : Fin (g + 1)) (t' : Fin g → ℝ) (ht' : ∀ j, 0 < t' j)
    (hint : IntegrableOn (fun x => D α o H i (i.insertNth x t')) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, D α o H i (i.insertNth x t') = -theta α (CombinationAsFunction H (i.insertNth 0 t')) (FaceMatrixFamily o H i) := by
  have j0 : Fin g := o (Classical.arbitrary J)
  have pos : ∀ x : ℝ, 0 ≤ x → ∀ k, 0 ≤ (i.insertNth x t' : Fin (g + 1) → ℝ) k := fun x hx k => by
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simpa using hx
    · simpa using (ht' j).le
  have dom : ∀ x : ℝ, 0 ≤ x → CombinationAsFunction H (i.insertNth 0 t') + (x : ℂ) • MatrixAsFunction H i ∈ Dom J := fun x hx => by
    rw [← Tf_insertNth_eq_add_smul]
    exact Tf_mem_dom hH (pos x hx) (i.succAbove j0) (by simpa using ht' j0)
  set ψ : ℂ → ℂ := fun s => theta α (CombinationAsFunction H (i.insertNth 0 t') + s • MatrixAsFunction H i) (FaceMatrixFamily o H i) with hψ
  have hf : ∀ x : ℝ, theta α (CombinationAsFunction H (i.insertNth x t')) (FaceMatrixFamily o H i) = ψ x := fun x => by rw [Tf_insertNth_eq_add_smul]
  have hdiff : ∀ x : ℝ, 0 ≤ x → DifferentiableAt ℂ ψ x := fun x hx => theta_diffAt h1 hα (FaceMatrixFamily o H i) (dom x hx)
  have hD : ∀ x : ℝ, 0 ≤ x → D α o H i (i.insertNth x t') = deriv ψ x := fun x hx => by
    rw [D_eq]
    have : (fun s : ℂ => theta α (CombinationAsFunction H (i.insertNth x t') + s • MatrixAsFunction H i) (FaceMatrixFamily o H i)) = fun s => ψ (x + s) := by
      funext s; rw [Tf_insertNth_eq_add_smul]; simp only [hψ, add_smul, add_assoc]
    rw [this, deriv_comp_const_add ψ (x : ℂ) 0, add_zero]
  obtain ⟨c, c0, hc⟩ := orth_bound h1 h2 hα H hH 1
  have hlim : Tendsto (fun y : ℝ => ψ y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (c * ‖FaceMatrixFamily o H i‖ ^ Fintype.card J))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [← hf]
    have hp : ∀ k, 0 < (i.insertNth x t' : Fin (g + 1) → ℝ) k := fun k => by
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
      · simpa using (zero_lt_one.trans_le hx)
      · simpa using ht' j
    have hsum : x ≤ ∑ k, (i.insertNth x t' : Fin (g + 1) → ℝ) k := by
      rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (ht' j).le]
    refine (hc (FaceMatrixFamily o H i) _ hp).trans ?_
    have b1 := Bw_one_le_inv (hx.trans hsum)
    have b2 : (∑ k, (i.insertNth x t' : Fin (g + 1) → ℝ) k)⁻¹ ≤ x⁻¹ := inv_anti₀ (by linarith) hsum
    gcongr
    exact b1.trans b2
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun y : ℝ => ψ y) (a := 0) (m := 0)
    (f' := fun x => D α o H i (i.insertNth x t'))
    ((hdiff 0 le_rfl).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    (fun x hx => by rw [hD x (le_of_lt hx)]; exact (hdiff x (le_of_lt hx)).hasDerivAt.comp_ofReal) hint hlim
  rw [key]
  simp [hψ]

theorem face_eq {α : Frac J} {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ) (i : Fin (g + 1)) :
    gauss (fun j => H (i.succAbove (o j))) α =
      ∫ t', theta α (CombinationAsFunction H (i.insertNth 0 t')) (FaceMatrixFamily o H i) ∂ArtinSoluble.L.Op.Th.orth (Fin g) := by
  rw [gauss, ArtinSoluble.L.Op.Th.orth_eq,
    ← (measurePreserving_piCongrLeft (fun _ => volume.restrict (Set.Ioi (0 : ℝ))) o).symm.integral_comp']
  refine congrArg (integral _) (funext fun y => ?_)
  rw [gaussAt_eq]
  congr 1
  simp only [CombinationAsFunction, T, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Complex.ofReal_zero, zero_smul, zero_add]
  rw [← o.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  rfl

theorem part2 (h1 : T1a) (h2 : ThetaDecayAtZero) {α : Frac J} (hα : Good α) {g : ℕ} (o : J ≃ Fin g) (H : Fin (g + 1) → Matrix J J ℂ)
    (hH : ∀ i, (H i : J → J → ℂ) ∈ Dom J) :
    ∑ i : Fin (g + 1), (-1) ^ (i : ℕ) * gauss (fun j => H (i.succAbove (o j))) α = 0 := by
  have fub : ∀ i, ∫ t, D α o H i t ∂ArtinSoluble.L.Op.Th.orth (Fin (g + 1)) = -gauss (fun j => H (i.succAbove (o j))) α := fun i => by
    have mp := (measurePreserving_piFinSuccAbove (fun _ => volume.restrict (Set.Ioi (0 : ℝ))) i).symm
    have hi := mp.integrable_comp_of_integrable (D_integrable h1 h2 hα o H hH i)
    rw [← mp.integral_comp', integral_prod_symm (fun p => D α o H i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm p)) hi, face_eq o H i, ← integral_neg]
    refine integral_congr_ae ((ArtinSoluble.L.Op.Th.ae_orth.and hi.prod_left_ae).mono fun t' ht' => ?_)
    exact fundamental_theorem_calculus_insertNth h1 h2 hα o H hH i t' ht'.1 ht'.2
  have hsum : ∫ t, ∑ i : Fin (g + 1), (-1 : ℂ) ^ (i : ℕ) * D α o H i t ∂ArtinSoluble.L.Op.Th.orth (Fin (g + 1)) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℂ)) (ArtinSoluble.L.Op.Th.ae_orth.mono fun t ht => cramer_sum h1 hα o H hH t ht)]
    simp
  rw [integral_finsetSum _ fun i _ => (D_integrable h1 h2 hα o H hH i).const_mul _] at hsum
  simp only [integral_const_mul, fub, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at hsum
  exact hsum

end ArtinGaloisProofs.GaussianCocycleRelation
