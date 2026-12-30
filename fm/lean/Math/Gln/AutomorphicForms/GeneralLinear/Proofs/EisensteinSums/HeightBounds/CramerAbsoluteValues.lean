import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.ZeroTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CramerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

section
variable {K : Type} [CommRing K] {i l n : ℕ} (nr : K →* ℝ) (θ : ℕ → ℝ)
def HasSumBound : Prop := (∀ x, 0 ≤ nr x) ∧ (∀ x, nr (-x) = nr x) ∧ (∀ m, 0 ≤ θ m) ∧
  ∀ (ι : Type) (s : Finset ι) (f : ι → K) (c : ℝ), 0 ≤ c → (∀ j ∈ s, nr (f j) ≤ c) → nr (∑ j ∈ s, f j) ≤ θ s.card * c
variable {nr θ}
theorem mul_bd (h : HasSumBound nr θ) (A B : Matrix (Fin n) (Fin n) K) (α β : ℝ) (h0 : 0 ≤ α) (h1 : 0 ≤ β) (hA : ∀ r c, nr (A r c) ≤ α) (hB : ∀ r c, nr (B r c) ≤ β) (r c : Fin n) :
    nr ((A * B) r c) ≤ θ n * (α * β) := by
  rw [Matrix.mul_apply]
  have := h.2.2.2 _ Finset.univ (fun j => A r j * B j c) (α * β) (mul_nonneg h0 h1) fun j _ => by
    rw [map_mul]; exact mul_le_mul (hA _ _) (hB _ _) (h.1 _) h0
  simpa using this
theorem det_bd (h : HasSumBound nr θ) (A : Matrix (Fin l) (Fin l) K) (c : ℝ) (h0 : 0 ≤ c) (hA : ∀ r s, nr (A r s) ≤ c) :
    nr A.det ≤ θ (Finset.univ : Finset (Equiv.Perm (Fin l))).card * c ^ l := by
  rw [Matrix.det_apply]
  refine h.2.2.2 _ _ _ _ (pow_nonneg h0 l) fun σ _ => ?_
  have e : nr (Equiv.Perm.sign σ • ∏ j, A (σ j) j) = nr (∏ j, A (σ j) j) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · simp
    · simp [h.2.1]
  rw [e, map_prod]
  calc ∏ j, nr (A (σ j) j) ≤ ∏ _j : Fin l, c := Finset.prod_le_prod₀ (fun j _ => h.1 _) fun j _ => hA _ _
    _ = c ^ l := by simp
def mu (θ : ℕ → ℝ) (i l : ℕ) (c1 γ : ℝ) : ℝ := θ (Finset.univ : Finset (Equiv.Perm (Fin l))).card * (θ (i + l) * (θ (i + l) * (c1 * γ) * 1)) ^ l
theorem loc (h : HasSumBound nr θ) (hmin : EisensteinSums.St_min) (u : Blk (i + l) i → K) (a : GL (Fin i) K) (d : GL (Fin l) K) (k1 g k2 : GL (Fin (i + l)) K) (c1 γ : ℝ) (h0 : 0 ≤ c1) (h0' : 0 ≤ γ)
    (h1 : ∀ r c, nr (k1.val r c) ≤ c1) (hg : ∀ r c, nr (g.val r c) ≤ γ) (h2 : ∀ r c, nr (k2.val r c) ≤ 1) (ξ : Blk (i + l) l → K)
    (he : uni u * bl a d * wb i l * uni (0 : Blk (i + l) l → K) * (k1 * g * k2) = wb i l * uni ξ) :
    1 ≤ nr d.val.det * mu θ i l c1 γ ∧ ∀ p, nr (ξ p) ≤ nr d.val.det * mu θ i l c1 γ := by
  have e1 : ∀ r c, nr ((k1 * g).val r c) ≤ θ (i + l) * (c1 * γ) := mul_bd h _ _ _ _ h0 h0' h1 hg
  have p1 : 0 ≤ θ (i + l) * (c1 * γ) := mul_nonneg (h.2.2.1 _) (mul_nonneg h0 h0')
  have e2 : ∀ r c, nr ((k1 * g * k2).val r c) ≤ θ (i + l) * (θ (i + l) * (c1 * γ) * 1) := mul_bd h _ _ _ _ p1 zero_le_one e1 h2
  have p2 : 0 ≤ θ (i + l) * (θ (i + l) * (c1 * γ) * 1) := mul_nonneg (h.2.2.1 _) (mul_nonneg p1 zero_le_one)
  obtain ⟨m1, m2⟩ := hmin _ i l d.val (xm ξ) _ (EisensteinFiniteSeries.bottom u a d _ ξ he)
  constructor
  · have := congrArg nr m1
    rw [map_one, map_mul] at this
    rw [this]
    exact mul_le_mul_of_nonneg_left (det_bd h _ _ p2 fun r s => e2 _ _) (h.1 _)
  · intro p
    obtain ⟨r, s, e⟩ := EisensteinFiniteSeries.exists_apply_eq_xm ξ p
    rw [e, m2 r s, map_mul]
    exact mul_le_mul_of_nonneg_left (det_bd h _ _ p2 fun r s => e2 _ _) (h.1 _)
theorem permMatrix_inv_entry_le_one (h : HasSumBound nr θ) (σ : Equiv.Perm (Fin n)) (r c : Fin n) : nr ((pm σ : GL (Fin n) K)⁻¹.val r c) ≤ 1 := by
  show nr ((1 : Matrix _ _ K).submatrix (Equiv.refl _) σ r c) ≤ 1
  simp only [submatrix_apply, Matrix.one_apply]
  split_ifs
  · simp
  · have := h.2.2.2 _ (∅ : Finset ℕ) (fun _ => (0 : K)) 0 le_rfl (by simp)
    simp only [Finset.sum_empty, mul_zero] at this
    linarith
end

end GeneralLinearForms.Proofs₂.CramerBound
