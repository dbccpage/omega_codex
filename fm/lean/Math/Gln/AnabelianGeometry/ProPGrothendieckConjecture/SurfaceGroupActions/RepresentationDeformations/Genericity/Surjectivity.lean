import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Genericity.ContinuousLift

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Filter Matrix Topology
section
variable {K n ι : Type} [NontriviallyNormedField K] [Fintype n] [DecidableEq n] [Fintype ι]
def c1F (A : ι → Matrix n n K) : (ι → Matrix n n K) × K →ₗ[K] Matrix n n K where
  toFun x := ∑ i, (A i * x.1 i - x.1 i * A i) + x.2 • 1
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp [Finset.smul_sum, smul_sub, smul_smul]
variable [CharZero K] [Nonempty n] [DecidableEq ι]
theorem c1_onto (A : ι → Matrix n n K) (h : ∀ Z, (∀ i, Z * A i = A i * Z) → ∃ s, Z = scalar n s) : Function.Surjective (c1F A) := by
  rw [← LinearMap.range_eq_top]
  by_contra e
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 e)
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix n n K, ∀ M, f M = (Z * M).trace := ⟨of fun i j => f (single j i 1), fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, trace, diag, mul_apply, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
  have k x : (Z * c1F A x).trace = 0 := (hZ _).symm.trans (hf ⟨x, rfl⟩)
  obtain ⟨s, rfl⟩ := h Z fun i => by
    rw [ext_iff_trace_mul_right]
    intro M
    have := k (Pi.single i M, 0)
    simp only [c1F, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero] at this
    rw [Finset.sum_eq_single i (fun j _ e => by simp [e]) (by simp), Pi.single_eq_same, mul_sub, trace_sub, sub_eq_zero] at this
    rw [mul_assoc, this, mul_assoc, trace_mul_comm (A i), mul_assoc]
  have := k (0, 1)
  simp [c1F] at this
  exact f0 (LinearMap.ext fun M => by simp [hZ, this])
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem c1_near [CompleteSpace K] (A B : ι → Matrix n n K) (h : ∀ Z, (∀ i, Z * A i = A i * Z) → ∃ s, Z = scalar n s) (k : ∑ i, (A i * B i - B i * A i) = 0) :
    ∃ y : _ → ι → Matrix n n K, Tendsto y (𝓝 A) (𝓝 B) ∧ ∀ᶠ A' in 𝓝 A, ∑ i, (A' i * y A' i - y A' i * A' i) = 0 := by
  obtain ⟨y, y1, y2⟩ := c1_lift (K := K) c1F (fun x => by
    simp only [c1F, LinearMap.coe_mk, AddHom.coe_mk]
    exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).matrix_mul continuous_const).sub (continuous_const.matrix_mul (continuous_apply i))).add continuous_const)
    A (B, 0) (c1_onto A h) (by simp only [c1F, LinearMap.coe_mk, AddHom.coe_mk, k, zero_smul, add_zero])
  refine ⟨fun t => (y t).1, (continuous_fst.tendsto _).comp y1, y2.mono fun t ht => ?_⟩
  simp only [c1F, LinearMap.coe_mk, AddHom.coe_mk] at ht
  have := congrArg trace ht
  simp only [trace_add, trace_sum, trace_sub, trace_mul_comm (t _), sub_self, Finset.sum_const_zero, zero_add] at this
  simp at this
  simpa only [this, zero_smul, add_zero] using ht
end
theorem c1_pick {E T : Type} [TopologicalSpace E] [TopologicalSpace T] {D : Set E} (d : Dense D) {f : E → T} (c : Continuous f) {U : Set T} (u : IsOpen U) (x : E) (h : f x ∈ U) :
    ∃ y, f y ∈ U ∧ y ∈ D := d.inter_open_nonempty _ (u.preimage c) ⟨x, h⟩
theorem c1_gen {K n : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsAlgClosed K] [Fintype n] [DecidableEq n] {g m : ℕ} (g2 : 2 ≤ g) (m1 : 1 ≤ m) (m2 : Even m)
    (n3 : 3 ≤ Fintype.card n) (A B : Fin g → Matrix n n K) (h : ∀ Z, (∀ i, Z * A i = A i * Z) → ∃ s, Z = scalar n s) (k : ∑ i, (A i * B i - B i * A i) = 0)
    (U : Set ((Fin g → Matrix n n K) × (Fin g → Matrix n n K))) (u : IsOpen U) (hU : (A, B) ∈ U) : ∃ A' B', (A', B') ∈ U ∧ ∑ i, (A' i * B' i - B' i * A' i) = 0 ∧
      (∀ Z, (∀ i, Z * A' i = A' i * Z) → ∃ s, Z = scalar n s) ∧ MatrixTupleGeneralPosition m (Sum.elim A' B') ∧ ∃ i, (A' i).trace ≠ 0 := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have := c1_baire (K := K) (n := n)
  obtain ⟨o, o', oo⟩ : ∃ o o' : Fin g, o ≠ o' := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  obtain ⟨y, y1, y2⟩ := c1_near A B h k
  obtain ⟨W, w1, w2, w3⟩ := eventually_nhds_iff.1 (y2.and ((tendsto_id.prodMk_nhds y1).eventually_mem (u.mem_nhds hU)))
  obtain ⟨M, w4, P, a₀, hP⟩ := c1_pick (dense_diagonalizable_matrices (K := K) (n := n)) (f := Function.update A o) (continuous_const.update o continuous_id) w2 (A o) (by simpa using w3)
  obtain ⟨a, w5, a1, a2⟩ := c1_pick (dense_of_mem_residual (eventually_residual_pow_differences_distinct (K := K) (n := n) m1)) (f := fun a => Function.update A o (P.1 * diagonal a * P⁻¹.1))
    (continuous_const.update o ((continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const)) w2 a₀ (by
      simpa only [← hP, Units.mul_inv_cancel_right] using w4)
  have a3 i j (ij : i ≠ j) : a i ≠ a j := fun e => ij (by simpa [eq_comm] using a2 i j ij i i (by simp [e]))
  obtain ⟨V, w6, v1, v2⟩ := c1_pick (dense_of_mem_residual (generic_imp_exists_eq_sub_potential a a3 fun i j k ij ik e => by
      have := a2 i k ik j k (by rw [e, m2.neg_pow])
      rw [Sym2.eq_iff] at this
      grind)) (f := fun V => Function.update (Function.update A o (P.1 * diagonal a * P⁻¹.1)) o' (P.1 * V * P⁻¹.1))
    (continuous_const.update o' ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)) w2
    (P⁻¹.1 * Function.update A o (P.1 * diagonal a * P⁻¹.1) o' * P.1) (by
      rw [← mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv_cancel_right, Function.update_eq_self]
      exact w5)
  obtain ⟨A', w7, e1, e2⟩ : ∃ A' ∈ W, A' o = P.1 * diagonal a * P⁻¹.1 ∧ A' o' = P.1 * V * P⁻¹.1 := ⟨_, w6, by simp [oo], by simp⟩
  obtain ⟨b1, b2⟩ := w1 A' w7
  obtain ⟨β, γ, c1, c2⟩ := c1_ker n3 a V a3 v1
  obtain ⟨W₀, hW⟩ : ∃ W₀, y A' o' * P = P * W₀ := ⟨P⁻¹.1 * (y A' o' * P), by rw [Units.mul_inv_cancel_left]⟩
  obtain ⟨Δ, d1, d2⟩ : ∃ Δ : Fin g → Matrix n n K, ∑ i, (A' i * Δ i - Δ i * A' i) = 0 ∧ Δ o' * P = P * β := by
    refine ⟨Pi.single o (P.1 * γ * P⁻¹.1) + Pi.single o' (P.1 * β * P⁻¹.1), ?_, ?_⟩
    · rw [Finset.sum_eq_add o o' oo (fun c _ e => by simp [e.1, e.2]) (by simp) (by simp)]
      have := congrArg (fun x => P.1 * x * P⁻¹.1) c1
      simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne oo, Pi.single_eq_of_ne oo.symm, add_zero, zero_add, e1, e2, mul_assoc,
        Units.inv_mul_cancel_left, mul_add, add_mul, mul_sub, sub_mul, mul_zero, zero_mul] using this
    · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne oo.symm, zero_add, Units.inv_mul_cancel_right]
  have r : ∀ᶠ s in residual K, ∀ i j, i ≠ j → V i j * W₀ j i - V j i * W₀ i j + s * (V i j * β j i - V j i * β i j) ≠ 0 := by
    simp only [eventually_all]
    intro i j ij
    refine ((continuousPolynomialOnLines.const _).add (continuousPolynomialOnLines.id.mul (.const _))).res ((1 - (V i j * W₀ j i - V j i * W₀ i j)) / (V i j * β j i - V j i * β i j)) ?_
    simp [div_mul_cancel₀ _ (c2 i j ij)]
  obtain ⟨s, s1, s2⟩ := c1_pick (dense_of_mem_residual r) (f := fun s : K => (A', y A' + s • Δ)) (by fun_prop) u 0 (by simpa using b2)
  have p1 : A' o * P = P * diagonal a := by rw [e1, Units.inv_mul_cancel_right]
  have p2 : A' o' * P = P * V := by rw [e2, Units.inv_mul_cancel_right]
  refine ⟨A', _, s1, ?_, fun Z hZ => ?_, ⟨o, o', P, a, V, W₀ + s • β, oo, p1, p2, ?_, fun i j ij => ⟨a3 i j ij, fun e => s2 i j ij ?_, a2 i j ij⟩, v2⟩, o, ?_⟩
  · have : ∑ i, (A' i * y A' i - y A' i * A' i) + s • ∑ i, (A' i * Δ i - Δ i * A' i) = 0 := by rw [b1, d1]; simp
    rw [← this, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, smul_sub, mul_smul_comm, smul_mul_assoc]
    abel
  · have q i (D : Matrix n n K) (e : A' i = P.1 * D * P⁻¹.1) : P⁻¹.1 * Z * P.1 * D = D * (P⁻¹.1 * Z * P.1) := by
      have := congrArg (fun x => P⁻¹.1 * x * P.1) (hZ i)
      simpa only [e, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this
    obtain ⟨c, hc⟩ := c1_sc a V _ a3 v1 (q o _ e1) (q o' _ e2)
    refine ⟨c, ?_⟩
    have := congrArg (fun x => P.1 * x * P⁻¹.1) hc
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at this
    rw [this, (scalar_commute c (fun _ => Commute.all _ _) _).eq, Units.mul_inv_cancel_left]
  · simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hW, d2]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
    linear_combination e
  · rwa [e1, trace_units_conj, trace_diagonal]
theorem c1_main : C1 := fun p _ X n _ _ m Y m1 m2 n3 hY η h => by
  obtain ⟨A, B, u, a, b, c, i, d⟩ := c1_gen X.sf.1 m1 m2 n3 (Y ∘ .inl) (Y ∘ .inr) hY.2 hY.1 {x | ∀ k l m, ‖Sum.elim x.1 x.2 k l m - Y k l m‖ < η} (by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun m => isOpen_lt (Continuous.norm (.sub ?_ continuous_const)) continuous_const
    rcases k with k | k
    · exact ((continuous_apply k).comp continuous_fst).matrix_elem l m
    · exact ((continuous_apply k).comp continuous_snd).matrix_elem l m) (by simpa using fun _ _ _ => h)
  exact ⟨Sum.elim A B, ⟨a, b⟩, c, ⟨.inl i, d⟩, fun k l m => (u k l m).le⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
