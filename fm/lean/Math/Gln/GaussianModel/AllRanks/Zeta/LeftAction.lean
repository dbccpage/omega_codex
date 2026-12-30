import Gln.GaussianModel.AllRanks.TestFunctions.Defs

noncomputable section

namespace Grand.Zeta

open 𝔸 MeasureTheory Matrix Filter Topology
open scoped ENNReal

variable {n k : ℕ} {γ : GL (Fin n) 𝔸}

instance (priority := high) : MeasurableSpace (GL (Fin n) 𝔸) := borel _
instance (priority := high) : BorelSpace (GL (Fin n) 𝔸) := ⟨rfl⟩

instance : SecondCountableTopology (GL (Fin n) 𝔸) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝔸) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝔸))
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) 𝔸)).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

def leftScalarRay (u : ℝ) : GL (Fin n) 𝔸 := ⟨diagonal fun _ => (Real.exp (u / n), 1), diagonal fun _ => (Real.exp (-u / n), 1),
  by simp [neg_div, Real.exp_neg, Prod.mk_one_one], by simp [neg_div, Real.exp_neg, Prod.mk_one_one]⟩

def lsize (γ : GL (Fin n) 𝔸) : ℝ := 1 + ∑ i, ∑ j, (|(γ.1 i j).1| + |(γ⁻¹.1 i j).1|)

theorem coe_leftScalarRay (u : ℝ) : (leftScalarRay u : GL (Fin n) 𝔸).1 = diagonal fun _ => (Real.exp (u / n), 1) := rfl
theorem leftScalarRay_add (u v : ℝ) : (leftScalarRay (u + v) : GL (Fin n) 𝔸) = leftScalarRay u * leftScalarRay v := Units.ext (by simp [coe_leftScalarRay, add_div, Real.exp_add])
@[simp] theorem leftScalarRay_zero : (leftScalarRay 0 : GL (Fin n) 𝔸) = 1 := by simpa using leftScalarRay_add (n := n) 0 0
theorem leftScalarRay_neg (u : ℝ) : (leftScalarRay (-u) : GL (Fin n) 𝔸) = (leftScalarRay u)⁻¹ := Units.ext rfl
theorem leftScalarRay_comm (u : ℝ) (γ : GL (Fin n) 𝔸) : Commute (leftScalarRay u) γ := Units.ext (Matrix.ext fun i j => by simp [coe_leftScalarRay, mul_comm])
theorem leftScalarRay_mul_apply (u : ℝ) (γ : GL (Fin n) 𝔸) (i j) : (leftScalarRay u * γ).1 i j = (Real.exp (u / n) * (γ.1 i j).1, (γ.1 i j).2) := by ext <;> simp [coe_leftScalarRay]

@[fun_prop] theorem continuous_leftScalarRay : Continuous (leftScalarRay (n := n)) :=
  Units.continuous_iff.2 ⟨.matrix_diagonal (by fun_prop), .matrix_diagonal (by fun_prop)⟩

@[simp] theorem finiteGL_leftScalarRay (u : ℝ) : finiteGL (leftScalarRay u : GL (Fin n) 𝔸) = 1 := by
  ext i j; change ((leftScalarRay u).1 i j).2 = _; by_cases h : i = j <;> simp [coe_leftScalarRay, h]

@[simp] theorem absDet_leftScalarRay [NeZero n] (u : ℝ) : absDet (leftScalarRay u : GL (Fin n) 𝔸) = Real.exp u := by
  have : leftScalarRay u = joinGL (GeneralLinearGroup.scalar (Fin n) (.mk0 _ (Real.exp_ne_zero (u / n)))) 1 :=
    Units.ext (Matrix.ext fun i j => by by_cases h : i = j <;> simp [coe_leftScalarRay, joinGL, h, Prod.mk_zero_zero])
  rw [this, absDet_joinGL _ (one_mem _)]
  simp [← Real.exp_nat_mul, mul_div_cancel₀, NeZero.ne]

theorem one_le_leftSize (γ : GL (Fin n) 𝔸) : 1 ≤ lsize γ := le_add_of_nonneg_right (by positivity)
theorem leftSize_pos (γ : GL (Fin n) 𝔸) : 0 < lsize γ := one_pos.trans_le (one_le_leftSize γ)
@[simp] theorem leftSize_inv (γ : GL (Fin n) 𝔸) : lsize γ⁻¹ = lsize γ := by simp only [lsize, inv_inv]; congr! 3; exact add_comm ..

theorem abs_entry_le_leftSize (γ : GL (Fin n) 𝔸) (i j) : |(γ.1 i j).1| ≤ lsize γ := le_add_of_nonneg_of_le zero_le_one <| by
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j))
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem leftSize_le {R : ℝ} (h : ∀ i j, |(γ.1 i j).1| ≤ R ∧ |(γ⁻¹.1 i j).1| ≤ R) : lsize γ ≤ 1 + n * (n * (R + R)) := by
  simpa [lsize, mul_add] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => add_le_add (h i j).1 (h i j).2

@[fun_prop] theorem continuous_leftSize : Continuous (lsize (n := n)) := continuous_const.add <| continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
  (Units.continuous_val.matrix_elem i j).fst.abs.add (Units.continuous_coe_inv.matrix_elem i j).fst.abs

theorem abs_leftScalarRay_mul_le (u : ℝ) (γ : GL (Fin n) 𝔸) (i j) : |((leftScalarRay u * γ).1 i j).1| ≤ Real.exp (u / n) * lsize γ := by
  rw [leftScalarRay_mul_apply, abs_mul, Real.abs_exp]; grw [abs_entry_le_leftSize]

theorem leftSize_leftScalarRay_mul_le (T : ℝ) : ∃ C ≥ 0, ∀ u, |u| ≤ T → ∀ γ : GL (Fin n) 𝔸, lsize (leftScalarRay u * γ) ≤ C * lsize γ := by
  refine ⟨1 + n * (n * (2 * Real.exp (T / n))), by positivity, fun u l γ => ?_⟩
  have := leftSize_pos γ
  grw [leftSize_le (R := Real.exp (T / n) * lsize γ) fun i j => ⟨?_, ?_⟩]
  · linarith [one_le_leftSize γ]
  · grw [abs_leftScalarRay_mul_le, ← (le_abs_self u).trans l]
  · rw [(leftScalarRay_comm u γ).eq, _root_.mul_inv_rev, ← leftScalarRay_neg]; grw [abs_leftScalarRay_mul_le, leftSize_inv, ← (neg_le_abs u).trans l]

theorem integral_iff {γ : GL (Fin k) 𝔸} : finiteGL γ ∈ integralGL _ ↔ ∀ i j, (γ.1 i j).2 ∈ Zhat ∧ (γ⁻¹.1 i j).2 ∈ Zhat := by
  refine ⟨fun ⟨δ, e⟩ i j => ⟨?_, ?_⟩, fun h => ?_⟩
  · exact congr($(e).1 i j ∈ Zhat).mp (δ.1 i j).2
  · exact congr($(e)⁻¹.1 i j ∈ Zhat).mp (δ⁻¹.1 i j).2
  have inj := Matrix.map_injective (m := Fin k) (n := Fin k) Zhat.subtype_injective
  refine ⟨⟨of fun i j => ⟨_, (h i j).1⟩, of fun i j => ⟨_, (h i j).2⟩, inj ?_, inj ?_⟩, Units.ext rfl⟩ <;> dsimp only <;>
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  exacts [(finiteGL γ).mul_inv, (finiteGL γ).inv_mul]

theorem isOpen_integral : IsOpen {γ : GL (Fin k) 𝔸 | finiteGL γ ∈ integralGL _} := by
  simp only [integral_iff, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_Zhat.preimage (Units.continuous_val.matrix_elem i j).snd).inter (isOpen_Zhat.preimage (Units.continuous_coe_inv.matrix_elem i j).snd)

end Grand.Zeta
