import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.RightInvariance
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

def mvE {m : ℕ} (u : GL (Fin m) x.K) : (Fin m → x.K) ≃+ (Fin m → x.K) where
  toFun w := u.val *ᵥ w
  invFun w := (u⁻¹).val *ᵥ w
  left_inv w := by simp [mulVec_mulVec]
  right_inv w := by simp [mulVec_mulVec]
  map_add' a b := mulVec_add _ a b

theorem mv_cont {m : ℕ} (M : Matrix (Fin m) (Fin m) x.K) : Continuous fun w : Fin m → x.K => M *ᵥ w :=
  continuous_pi fun i => by
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)

def geometricBox (m : ℕ) (R : ℝ) : Set (Fin m → x.K) := {w | ∀ i : Fin m, ‖w i‖ ≤ R ^ (m - i.val)}

theorem mv_box {m : ℕ} {u : GL (Fin m) x.K} (h : UniT u) {R : ℝ} (R1 : 1 ≤ R) (hu : ∀ i j, ‖u.val i j‖ ≤ R)
    {w : Fin m → x.K} (hw : w ∈ geometricBox (x := x) m R) : u.val *ᵥ w ∈ geometricBox (x := x) m R := fun i => by
  refine norm_sum_le_of_le_local _ _ (pow_nonneg (zero_le_one.trans R1) _) fun k _ => ?_
  show ‖u.val i k * w k‖ ≤ _
  rcases lt_trichotomy k i with a | rfl | a
  · rw [h i k a.le, one_apply_ne a.ne']; simpa using pow_nonneg (zero_le_one.trans R1) _
  · rw [h k k le_rfl, one_apply_eq, one_mul]; exact hw k
  · rw [norm_mul]
    refine (mul_le_mul (hu i k) (hw k) (norm_nonneg _) (zero_le_one.trans R1)).trans ?_
    rw [← pow_succ']
    have a' : i.val < k.val := a
    have := k.isLt
    exact pow_le_pow_right₀ R1 (by omega)

theorem mv_pres (D : Ms x) {m : ℕ} {u : GL (Fin m) x.K} (h : UniT u) :
    MeasurePreserving (fun w : Fin m → x.K => u.val *ᵥ w) (Measure.pi fun _ => D.dx) (Measure.pi fun _ => D.dx) := by
  have := D.haar
  let μ : Measure (Fin m → x.K) := Measure.pi fun _ => D.dx
  let R : ℝ := 1 + ∑ i, ∑ j, (‖u.val i j‖ + ‖(u⁻¹).val i j‖)
  have R1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR : ∀ i j, ‖u.val i j‖ + ‖(u⁻¹).val i j‖ ≤ R := fun i j => by
    have a := Finset.single_le_sum (f := fun j => ‖u.val i j‖ + ‖(u⁻¹).val i j‖) (fun _ _ => by positivity) (Finset.mem_univ j)
    have b := Finset.single_le_sum (f := fun i => ∑ j, (‖u.val i j‖ + ‖(u⁻¹).val i j‖)) (fun _ _ => by positivity) (Finset.mem_univ i)
    simp only [R] at *; linarith
  have p0 : ∀ i : Fin m, 0 < R ^ (m - i.val) := fun i => pow_pos (zero_lt_one.trans_le R1) _
  have bx : geometricBox (x := x) m R = Set.univ.pi fun i => Metric.closedBall 0 (R ^ (m - i.val)) := by
    ext b; simp [geometricBox]
  have c1 : IsCompact (geometricBox (x := x) m R) := bx ▸ isCompact_univ_pi fun i => isCompact_closedBall _ _
  have c2 : μ (geometricBox m R) ≠ 0 := by
    rw [bx]
    simp only [μ, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (Metric.measure_closedBall_pos _ _ (p0 i)).ne'
  have := (mvE u).isAddHaarMeasure_map μ (mv_cont u.val) (mv_cont (u⁻¹).val)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ.map (mvE u) = c • μ := ⟨_, Measure.isAddLeftInvariant_eq_smul (μ.map (mvE u)) μ⟩
  have pre : (mvE u) ⁻¹' geometricBox m R = geometricBox m R := by
    ext b
    refine ⟨fun hb => ?_, fun hb => mv_box h R1 (fun i j => le_of_add_le_of_nonneg_left (hR i j) (norm_nonneg _)) hb⟩
    have := mv_box (UniT.inv h) R1 (fun i j => le_of_add_le_of_nonneg_right (hR i j) (norm_nonneg _)) hb
    rwa [show (u⁻¹).val *ᵥ (mvE u b) = b from (mvE u).left_inv b] at this
  have e := congrArg (fun ν : Measure _ => ν (geometricBox m R)) hc
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at e
  rw [Measure.map_apply (show Measurable (mvE u) from (mv_cont u.val).measurable) c1.measurableSet, pre] at e
  have c_one : (c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj c2 c1.measure_lt_top.ne).1 (by rw [one_mul]; exact e.symm)
  refine ⟨(mv_cont u.val).measurable, ?_⟩
  change μ.map (mvE u) = μ
  rw [hc, ENNReal.coe_eq_one.1 c_one, one_smul]

theorem nilpotentMatrix_add₂ {m : ℕ} (b₁ b₂ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) :
    ArtinGaloisProofs.SupercuspidalFixedPlace.nM (b₁ + b₂) = ArtinGaloisProofs.SupercuspidalFixedPlace.nM b₁ + ArtinGaloisProofs.SupercuspidalFixedPlace.nM b₂ :=
  Matrix.ext fun i j => by by_cases l : i < j <;> simp [ArtinGaloisProofs.SupercuspidalFixedPlace.nM, l]

theorem uM_add_of_nM_mul_eq_zero {m : ℕ} (b₁ b₂ : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K)
    (h : ArtinGaloisProofs.SupercuspidalFixedPlace.nM b₁ * ArtinGaloisProofs.SupercuspidalFixedPlace.nM b₂ = 0) : uM (b₁ + b₂) = uM b₁ * uM b₂ := Units.ext <| by
  rw [Units.val_mul, unipotentChart_val₂, unipotentChart_val₂, unipotentChart_val₂, nilpotentMatrix_add₂, add_mul, mul_add, mul_add, h]
  simp only [one_mul, mul_one, add_zero]
  abel

theorem nu_coord (D : Ms x) : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ φ : GL (Fin n) x.K → ℝ≥0∞, Measurable φ →
    ∫⁻ u, φ u.1 ∂nu x n = c * ∫⁻ b, φ (uM b) ∂Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx := by
  obtain ⟨c, c0, h⟩ := nu_eq D (nu x n)
  refine ⟨c, c0, fun φ hφ => ?_⟩
  rw [h, lintegral_smul_measure, lintegral_map (f := fun u : WhittakerFunctionals.UpperUnipotentGroup n x.v => φ u.1) (hφ.comp measurable_subtype_coe)
    (continuous_uM_subtype_NU (x := x) (n := n)).measurable]
  rfl

end ArtinGaloisProofs.z6swap
