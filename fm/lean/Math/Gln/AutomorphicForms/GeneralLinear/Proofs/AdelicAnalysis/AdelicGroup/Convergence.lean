import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.ElementFromComponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicGroupComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem infinitePart_one_matrix_apply (a b : Fin n) : pinf ((1 : Matrix (Fin n) (Fin n) (Ad k)) a b) = (1 : Matrix (Fin n) (Fin n) (EE k)) a b := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
theorem localPart_one_matrix_apply (v : Pl k) (a b : Fin n) :
    pv v ((1 : Matrix (Fin n) (Fin n) (Ad k)) a b) = (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem entry_le (A : Matrix (Fin n) (Fin n) (EE k)) (a b : Fin n) : ‖A a b‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A a b‖₊ ≤ ∑ j, ‖A a j‖₊ := Finset.single_le_sum (f := fun j => ‖A a j‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)
  have h2 : ∑ j, ‖A a j‖₊ ≤ (Finset.univ).sup fun i => ∑ j, ‖A i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ a)
  exact_mod_cast h1.trans h2

theorem inv_le (g : GL (Fin n) (EE k)) {δ : ℝ} (h : ‖g.val - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    ‖g.inv - 1‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ * δ := by
  have e : g.inv - 1 = -(g.inv * (g.val - 1)) := by rw [Matrix.mul_sub, g.inv_val, Matrix.mul_one]; abel
  have h0 : 0 ≤ δ := (norm_nonneg _).trans h
  have h1 : ‖g.inv - 1‖ ≤ ‖g.inv‖ * δ := by
    rw [e, norm_neg]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have h2 : ‖g.inv‖ ≤ ‖g.inv - 1‖ + ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ := by
    have := norm_add_le (g.inv - 1) 1; rwa [sub_add_cancel] at this
  have := norm_nonneg (1 : Matrix (Fin n) (Fin n) (EE k))
  nlinarith [mul_le_mul_of_nonneg_right h2 h0, norm_nonneg (g.inv - 1)]

theorem norm_natCast_le_one₃ (v : Pl k) (m : ℕ) : ‖(m : v.adicCompletion k)‖ ≤ 1 :=
  isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance m

theorem small (B : AdeleComponentProperties k) {N : ℕ} (hN : N ≠ 0) {ε : ℝ} (x : Ad k)
    (h0 : ‖pinf x‖ * ‖pinf (algebraMap k (Ad k) (N : k)⁻¹)‖ ≤ ε)
    (hv : ∀ v, ‖pv v x‖ * ‖algebraMap k (v.adicCompletion k) (N : k)⁻¹‖ ≤ 1) :
    ∃ d ∈ box ε, (N : Ad k) * d = x := by
  refine ⟨x * algebraMap k (Ad k) (N : k)⁻¹, ⟨?_, fun v => ?_⟩, ?_⟩
  · rw [map_mul]; exact (norm_mul_le _ _).trans h0
  · rw [map_mul, (B.alg _).2.1 v, norm_mul]; exact hv v
  · have hk : (N : k) ≠ 0 := Nat.cast_ne_zero.2 hN
    rw [mul_left_comm, ← map_natCast (algebraMap k (Ad k)), ← map_mul, mul_inv_cancel₀ hk, map_one, mul_one]

theorem tend_ad (B : AdeleComponentProperties k) {ι : Type} {L : Filter ι} {x : ι → Ad k} {x0 : Ad k}
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, N ≠ 0 → ∀ᶠ i in L, ∃ d ∈ box ε, (N : Ad k) * d = x i - x0) :
    Tendsto x L (𝓝 x0) := by
  rw [← tendsto_sub_nhds_zero_iff]
  intro W hW
  obtain ⟨ε, N, hε, hN, hsub⟩ := B.nhd W hW
  have := h ε hε N hN
  refine Filter.mem_map.2 (this.mono fun i ⟨d, hd, e⟩ => ?_)
  show x i - x0 ∈ W
  rw [← e]; exact hsub d hd

theorem tend_G {ι : Type} {L : Filter ι} {g : ι → G k n} {g0 : G k n}
    (hv : ∀ a b, Tendsto (fun i => (g i).val a b) L (𝓝 (g0.val a b)))
    (hi : ∀ a b, Tendsto (fun i => (g i).inv a b) L (𝓝 (g0.inv a b))) : Tendsto g L (𝓝 g0) := by
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds ?_ ?_
  · exact tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hv a b
  · exact MulOpposite.continuous_op.continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hi a b)

end GeneralLinearForms.Proofs₂.AdelicGroupComponents
