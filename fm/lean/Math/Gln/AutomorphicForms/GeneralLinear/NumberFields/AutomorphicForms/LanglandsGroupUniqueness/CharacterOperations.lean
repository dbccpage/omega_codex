import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality

open Matrix Function MeasureTheory ComplexConjugate
open ModelCorollaries.Statement (Rep)
open GaussianFoundations.Zeros (matrixIntegral₂ matrixIntegral_apply mul_matrixIntegral matrixIntegral_mul trace_matrixIntegral)
open scoped Classical Kronecker

noncomputable section
namespace GeneralLinearForms.Unique.OpsP
open _root_.GeneralLinearForms.Unique.CharP

section
variable {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} {f f' : G → ℂ} {H : Subgroup G}

theorem mul (h : IsUnitaryRepCharacter f) (h' : IsUnitaryRepCharacter f') : IsUnitaryRepCharacter (f * f') := by
  obtain ⟨d, ρ, rfl⟩ := h
  obtain ⟨e, σ, rfl⟩ := h'
  have := isUnitaryCharacter_trace (G := G) ⟨⟨fun g => (ρ g).1 ⊗ₖ (σ g).1, by simp⟩, fun a b => by simp [mul_kronecker_mul]⟩
    (continuous_matrix fun _ _ => ((continuous_mats ρ).matrix_elem ..).mul ((continuous_mats σ).matrix_elem ..)) fun g => by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, val_inv, star_eq_conjTranspose, conjTranspose_kronecker]
  convert this using 2 with g
  simp [tr, trace_kronecker]

theorem bar (h : IsUnitaryRepCharacter f) : IsUnitaryRepCharacter (star f) := by
  obtain ⟨d, ρ, rfl⟩ := h
  have := isUnitaryCharacter_trace ((starRingEnd ℂ).mapMatrix.toMonoidHom.comp (mats ρ)) ((continuous_mats ρ).matrix_map Complex.continuous_conj) fun g => by
    ext i j; simp
  convert this using 2 with g
  simp [tr, trace]

def ex (ρ : Rep H d) (x : G) : Mat d := if h : x ∈ H then (ρ ⟨x, h⟩).1 else 0
variable (ρ : Rep H d) {x y : G}
theorem ex_of_not (h : x ∉ H) : ex ρ x = 0 := dite_eq_right h
theorem ex_of (h : x ∈ H) : ex ρ x = (ρ ⟨x, h⟩).1 := dite_eq_left h
theorem ex_mul (h : x ∈ H) : ex ρ x * ex ρ y = ex ρ (x * y) := by
  by_cases k : y ∈ H
  · rw [ex_of ρ h, ex_of ρ k, ex_of ρ (mul_mem h k), ← val_mul]; rfl
  · rw [ex_of_not ρ k, mul_zero, ex_of_not ρ ((H.mul_mem_cancel_left h).not.2 k)]
theorem ex_inv : ex ρ x⁻¹ = (ex ρ x)ᴴ := by
  by_cases k : x ∈ H
  · rw [ex_of ρ k, ex_of ρ (inv_mem k), ← val_inv]; rfl
  · rw [ex_of_not ρ k, ex_of_not ρ (inv_mem_iff.not.2 k), conjTranspose_zero]
theorem sum_ex [Fintype (G ⧸ H)] : ∑ c : G ⧸ H, ex ρ (x * c.out) * ex ρ (c.out⁻¹ * y) = ex ρ (x * y) := by
  have e (c : G ⧸ H) : x * c.out ∈ H ↔ c = QuotientGroup.mk x⁻¹ := by
    rw [eq_comm, ← c.out_eq, Quotient.out_eq]; nth_rw 2 [← c.out_eq]; exact (QuotientGroup.eq.trans (by simp)).symm
  rw [Finset.sum_eq_single (QuotientGroup.mk x⁻¹) (fun c _ n => by rw [ex_of_not ρ ((e c).not.2 n), zero_mul]) (by simp), ex_mul ρ ((e _).2 rfl)]
  simp [mul_assoc]
theorem continuous_ex [IsTopologicalGroup G] (o : IsOpen (H : Set G)) : Continuous (ex ρ) := continuous_iff_continuousAt.2 fun x => by
  by_cases k : x ∈ H
  · exact ((continuousOn_iff_continuous_domRestrict (f := ex ρ)).2 ((continuous_mats ρ).congr fun y => (ex_of ρ y.2).symm)).continuousAt (o.mem_nhds k)
  · exact (continuousOn_const.congr fun y m => ex_of_not ρ m).continuousAt ((H.isClosed_of_isOpen o).isOpen_compl.mem_nhds k)

theorem induce [IsTopologicalGroup G] [CompactSpace G] (o : IsOpen (H : Set G)) (h : IsCharacterOn₂ H f) : IsUnitaryRepCharacter (ind H f) := by
  obtain ⟨d, ρ, e⟩ := h
  have := Subgroup.quotient_finite_of_isOpen H o
  have := Fintype.ofFinite (G ⧸ H)
  let π : G →* Matrix (G ⧸ H) (G ⧸ H) (Mat d) := ⟨⟨fun g => .of fun a b => ex ρ (a.out⁻¹ * g * b.out), by
    refine Matrix.ext fun a b => ?_
    by_cases q : a = b
    · subst q; simp [ex_of ρ H.one_mem]; exact map_one ρ
    · rw [of_apply, one_apply_ne q, mul_one, ex_of_not ρ (QuotientGroup.eq.not.1 (by simpa))]⟩, fun g h => by
    refine Matrix.ext fun a b => ?_
    simpa only [mul_apply, of_apply, mul_assoc] using (sum_ex ρ (x := a.out⁻¹ * g) (y := h * b.out)).symm⟩
  have := isUnitaryCharacter_trace ((compRingEquiv _ _ ℂ).toMonoidHom.comp π)
    (continuous_matrix fun a b => ((continuous_ex ρ o).comp (by fun_prop : Continuous fun g => a.1.out⁻¹ * g * b.1.out)).matrix_elem a.2 b.2) fun g => by
      ext a b
      show (ex ρ (b.1.out⁻¹ * g * a.1.out))ᴴ a.2 b.2 = ex ρ (a.1.out⁻¹ * g⁻¹ * b.1.out) a.2 b.2
      rw [← ex_inv]; simp [mul_assoc]
  convert this using 2 with g
  rw [ind, finsum_eq_sum_of_fintype, trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  show _ = (ex ρ (c.out⁻¹ * g * c.out)).trace
  split_ifs with k
  · rw [ex_of ρ k]; exact (congrFun e ⟨_, k⟩).symm
  · rw [ex_of_not ρ k, trace_zero]
end

variable {G : Cpt} {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] [CompactSpace H]

theorem mean_irr (n : H.Normal) {d : ℕ} {ρ : Rep G d} (h : IrrOn Set.univ ρ) : IsUnitaryRepCharacter fun g => ∫ m : H, tr ρ (m * g) ∂μ := by
  have i {f : H → Mat d} (c : Continuous f) (a b) : Integrable (f · a b) μ := (c.matrix_elem a b).integrable_of_hasCompactSupport (.of_compactSpace _)
  have c : Continuous fun m : H => (ρ m).1 := (continuous_mats ρ).comp continuous_subtype_val
  have left (x : H) : (ρ x).1 * matrixIntegral₂ μ (fun m : H => (ρ m).1) = matrixIntegral₂ μ fun m : H => (ρ m).1 := by
    ext a b; simpa [mul_matrixIntegral (i c), matrixIntegral_apply] using integral_mul_left_eq_self (μ := μ) (fun m : H => (ρ m).1 a b) x
  have sq := matrixIntegral_mul (i c) (matrixIntegral₂ μ fun m : H => (ρ m).1)
  have t (g : G) : ∫ m : H, tr ρ (m * g) ∂μ = (matrixIntegral₂ μ (fun m : H => (ρ m).1) * (ρ g).1).trace := by
    rw [matrixIntegral_mul (i c), trace_matrixIntegral (i (by fun_prop))]; simp only [tr, val_mul]
  obtain ⟨a, e⟩ := h.2 (matrixIntegral₂ μ fun m : H => (ρ m).1) fun g _ => by
    have k : Continuous (MulAut.conjNormal (H := H) g) := Continuous.subtype_mk (by fun_prop : Continuous fun m : H => g * m * g⁻¹) _
    rw [commute_iff_eq, matrixIntegral_mul (i c), mul_matrixIntegral (i c)]
    ext a b
    refine (((MulAut.conjNormal g).toMonoidHom.measurePreserving (μ := μ) (ν := μ) k (MulEquiv.surjective _) rfl).integral_comp
      (k.isClosedEmbedding (MulEquiv.injective _)).measurableEmbedding fun m : H => ((ρ m).1 * (ρ g).1) a b).symm.trans ?_
    simp only [matrixIntegral_apply, ← val_mul]; simp [-map_mul]
  simp only [left] at sq
  have : a * a = a := by simpa [e, matrixIntegral_apply] using congrFun₂ sq ⟨0, h.1⟩ ⟨0, h.1⟩
  rcases (IsIdempotentElem.iff_eq_zero_or_one.1 this) with rfl | rfl
  · simpa [t, e] using! isUnitaryCharacter_zero
  · simpa [t, e] using! isCh_tr_rep ρ

theorem mean (n : H.Normal) {f : G → ℂ} (h : IsUnitaryRepCharacter f) : IsUnitaryRepCharacter fun g => ∫ m : H, f (m * g) ∂μ := by
  obtain ⟨κ, _, _, σ, i, rfl⟩ := sum_irr h
  convert isCh_finset_sum .univ fun k _ => mean_irr μ n (i k) using 2 with g
  simp only [Finset.sum_apply]
  exact integral_finsetSum _ fun k _ => ((isCh_tr_rep (σ k)).continuous.comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)

end OpsP
open OpsP

theorem s_ops : St_ops := fun _ _ _ => ⟨fun _ h h' => ⟨mul h h', bar h⟩, induce, fun n c h _ _ μ _ _ =>
  have := isCompact_iff_compactSpace.1 c.isCompact
  mean μ n h⟩

end GeneralLinearForms.Unique
