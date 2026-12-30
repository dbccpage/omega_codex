import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.ComponentAtMovingPoint

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open TensorProduct

section
variable {k S F : Type} [Field k] [CommRing S] [Algebra k S] [Field F] [Algebra k F]

def tensorComponent (ε : S →ₗ[k] k) : S ⊗[k] F →ₗ[k] F := (TensorProduct.lid k F).toLinearMap ∘ₗ ε.rTensor F

theorem cp_tmul₂ (ε : S →ₗ[k] k) (s : S) (a : F) : tensorComponent ε (s ⊗ₜ[k] a) = ε s • a := by simp [tensorComponent]

theorem cp_smul₂ (ε : S →ₗ[k] k) (s : S) (z : S ⊗[k] F) :
    tensorComponent ε (s • z) = tensorComponent (ε ∘ₗ LinearMap.mulLeft k s) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t a => rw [TensorProduct.smul_tmul', cp_tmul₂, cp_tmul₂]; rfl
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]

theorem eq_sum_basis_tmul_tensorComponent {ι : Type} [Fintype ι] (b : Module.Basis ι k S) (z : S ⊗[k] F) :
    z = ∑ a, b a ⊗ₜ[k] tensorComponent (b.coord a) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s a =>
    simp only [cp_tmul₂]
    conv_lhs => rw [← b.sum_repr s]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul]; rfl
  | add x y hx hy =>
    simp only [map_add, tmul_add, Finset.sum_add_distrib]
    rw [← hx, ← hy]

theorem mem_baseChange_iff_forall_cp [Module.Finite k S] (W : Submodule k F) (z : S ⊗[k] F) :
    z ∈ W.baseChange S ↔ ∀ ε, tensorComponent ε z ∈ W := by
  constructor
  · intro h
    rw [Submodule.baseChange_eq_span] at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      intro ε
      rw [TensorProduct.mk_apply, cp_tmul₂]
      exact W.smul_mem _ hw
    | zero => intro ε; rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => intro ε; rw [map_add]; exact W.add_mem (hx ε) (hy ε)
    | smul s x _ hx => intro ε; rw [cp_smul₂]; exact hx _
  · intro h
    rw [eq_sum_basis_tmul_tensorComponent (Module.finBasis k S) z]
    exact Submodule.sum_mem _ fun a _ => Submodule.tmul_mem_baseChange_of_mem _ (h _)

theorem mul_mem_baseChange₂ [Module.Finite k S] {W1 W2 W3 : Submodule k F} (h : ∀ a ∈ W1, ∀ b ∈ W2, a * b ∈ W3)
    {z w : S ⊗[k] F} (hz : z ∈ W1.baseChange S) (hw : w ∈ W2.baseChange S) : z * w ∈ W3.baseChange S := by
  rw [eq_sum_basis_tmul_tensorComponent (Module.finBasis k S) z, eq_sum_basis_tmul_tensorComponent (Module.finBasis k S) w, Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact Submodule.tmul_mem_baseChange_of_mem _ (h _ ((mem_baseChange_iff_forall_cp W1 z).1 hz _) _ ((mem_baseChange_iff_forall_cp W2 w).1 hw _))

theorem cf_tmul₂ (φ : F →ₗ[k] k) (s : S) (a : F) : cf S φ (s ⊗ₜ[k] a) = φ a • s := by simp [cf]

theorem cf_zero₂ (φ : F →ₗ[k] k) : cf S φ 0 = 0 := by simp [cf]

theorem cf_add₂ (φ : F →ₗ[k] k) (x y : S ⊗[k] F) : cf S φ (x + y) = cf S φ x + cf S φ y := by simp [cf]

theorem cf_smul₂ (φ : F →ₗ[k] k) (s : S) (z : S ⊗[k] F) : cf S φ (s • z) = s * cf S φ z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, cf_zero₂, mul_zero]
  | tmul t a => rw [TensorProduct.smul_tmul', cf_tmul₂, cf_tmul₂, smul_eq_mul, mul_smul_comm]
  | add x y hx hy => rw [smul_add, cf_add₂, cf_add₂, hx, hy, mul_add]

theorem apply_cf_eq_apply_cp (φ : F →ₗ[k] k) (ε : S →ₗ[k] k) (z : S ⊗[k] F) : ε (cf S φ z) = φ (tensorComponent ε z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [cf_zero₂, map_zero, map_zero, map_zero]
  | tmul t a => rw [cf_tmul₂, cp_tmul₂, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  | add x y hx hy => rw [cf_add₂, map_add, map_add, map_add, hx, hy]

def closedPointFibreHom (e : S →ₐ[k] k) : S ⊗[k] F →ₐ[k] F :=
  Algebra.TensorProduct.lift ((Algebra.ofId k F).comp e) (AlgHom.id k F) (fun _ _ => Commute.all _ _)

theorem rh_tmul (e : S →ₐ[k] k) (s : S) (a : F) : closedPointFibreHom e (s ⊗ₜ[k] a) = e s • a := by
  rw [closedPointFibreHom, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]; rfl

theorem rh_eq_cp (e : S →ₐ[k] k) (z : S ⊗[k] F) : closedPointFibreHom e z = tensorComponent e.toLinearMap z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul t a => rw [rh_tmul, cp_tmul₂]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem eq_sum_basis_of_rh_eq_zero {ι : Type} [Fintype ι] (b : Module.Basis ι k S) (e : S →ₐ[k] k) {z : S ⊗[k] F} (h0 : closedPointFibreHom e z = 0) :
    z = ∑ a, (b a - algebraMap k S (e (b a))) • ((1 : S) ⊗ₜ[k] tensorComponent (b.coord a) z) := by
  have h2 : ∑ a, (algebraMap k S (e (b a))) • ((1 : S) ⊗ₜ[k] tensorComponent (b.coord a) z) = 0 := by
    have h3 : closedPointFibreHom e z = ∑ a, e (b a) • tensorComponent (b.coord a) z := by
      conv_lhs => rw [eq_sum_basis_tmul_tensorComponent b z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => rh_tmul e _ _
    have h4 : ∀ a, (algebraMap k S (e (b a))) • ((1 : S) ⊗ₜ[k] tensorComponent (b.coord a) z) =
        (1 : S) ⊗ₜ[k] (e (b a) • tensorComponent (b.coord a) z) := fun a => by
      rw [algebraMap_smul, TensorProduct.tmul_smul]
    simp only [h4]
    rw [← TensorProduct.tmul_sum, ← h3, h0, TensorProduct.tmul_zero]
  simp only [sub_smul, Finset.sum_sub_distrib]
  rw [h2, sub_zero]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact eq_sum_basis_tmul_tensorComponent b z

theorem derivation_lTensor_tmul (d : Derivation k F F) (s : S) (a : F) :
    (d : F →ₗ[k] F).lTensor S (s ⊗ₜ[k] a) = s ⊗ₜ[k] d a := rfl

theorem cp_derivation_lTensor (d : Derivation k F F) (ε : S →ₗ[k] k) (z : S ⊗[k] F) :
    tensorComponent ε ((d : F →ₗ[k] F).lTensor S z) = d (tensorComponent ε z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t a => rw [derivation_lTensor_tmul, cp_tmul₂, cp_tmul₂, Derivation.map_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem derivation_lTensor_mul (d : Derivation k F F) (z w : S ⊗[k] F) :
    (d : F →ₗ[k] F).lTensor S (z * w) = (d : F →ₗ[k] F).lTensor S z * w + z * (d : F →ₗ[k] F).lTensor S w := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s a =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul t c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, derivation_lTensor_tmul, derivation_lTensor_tmul, derivation_lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.tmul_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        add_comm, mul_comm c]
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add, mul_add]; abel
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul, add_mul]; abel

variable [IsLocalRing S] [Module.Finite k S]

theorem mem_maximalIdeal_smul_baseChange (e : S →ₐ[k] k) (he : ∀ s, e s = 0 → s ∈ IsLocalRing.maximalIdeal S) {W : Submodule k F}
    {z : S ⊗[k] F} (hz : z ∈ W.baseChange S) (h0 : closedPointFibreHom e z = 0) :
    z ∈ IsLocalRing.maximalIdeal S • W.baseChange S := by
  rw [eq_sum_basis_of_rh_eq_zero (Module.finBasis k S) e h0]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul (he _ ?_)
    (Submodule.tmul_mem_baseChange_of_mem _ ((mem_baseChange_iff_forall_cp W z).1 hz _))
  rw [map_sub, AlgHom.commutes, sub_eq_zero]; rfl

theorem pow_eq_zero_of_rh_eq_zero (e : S →ₐ[k] k) (he : ∀ s, e s = 0 → s ∈ IsLocalRing.maximalIdeal S) {N : ℕ}
    (hN : IsLocalRing.maximalIdeal S ^ N = ⊥) {z : S ⊗[k] F} (h0 : closedPointFibreHom e z = 0) : z ^ N = 0 := by
  have h1 : z ∈ (IsLocalRing.maximalIdeal S).map (algebraMap S (S ⊗[k] F)) := by
    rw [eq_sum_basis_of_rh_eq_zero (Module.finBasis k S) e h0]
    refine Ideal.sum_mem _ fun a _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (he _ ?_))
    rw [map_sub, AlgHom.commutes, sub_eq_zero]; rfl
  have h2 := Ideal.pow_mem_pow h1 N
  rwa [← Ideal.map_pow, hN, Ideal.map_bot, Ideal.mem_bot] at h2

theorem exists_inv_mem_baseChange (e : S →ₐ[k] k) (he : ∀ s, e s = 0 → s ∈ IsLocalRing.maximalIdeal S) {N : ℕ}
    (hN : IsLocalRing.maximalIdeal S ^ N = ⊥) {W : Submodule k F} (h1 : (1 : F) ∈ W)
    (hm : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ W) {z : S ⊗[k] F} (hz : z ∈ W.baseChange S) (hr : closedPointFibreHom e z = 1) :
    ∃ z', z * z' = 1 ∧ z' ∈ W.baseChange S := by
  have h1' : (1 : S ⊗[k] F) ∈ W.baseChange S := Submodule.tmul_mem_baseChange_of_mem 1 h1
  have hx : (1 - z) ^ N = 0 := pow_eq_zero_of_rh_eq_zero e he hN (by rw [map_sub, map_one, hr, sub_self])
  have hp : ∀ i : ℕ, (1 - z) ^ i ∈ W.baseChange S := fun i => by
    induction i with
    | zero => rw [pow_zero]; exact h1'
    | succ i ih => rw [pow_succ]; exact mul_mem_baseChange₂ hm ih (Submodule.sub_mem _ h1' hz)
  refine ⟨∑ i ∈ Finset.range N, (1 - z) ^ i, ?_, Submodule.sum_mem _ fun i _ => hp i⟩
  have := mul_neg_geom_sum (1 - z) N
  rwa [sub_sub_cancel, hx, sub_zero] at this
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
