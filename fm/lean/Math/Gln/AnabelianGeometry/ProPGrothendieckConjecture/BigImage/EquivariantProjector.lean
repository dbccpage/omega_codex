import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraStatements

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K Finset Module
section
variable {R S m : Type} [CommRing R] [CommRing S] [Fintype m] [DecidableEq m]
def swapMiddleSlots (s : Fin 4 → m) : Fin 4 → m := ![s 0, s 2, s 1, s 3]
theorem swapMiddleSlots_swapMiddleSlots (s : Fin 4 → m) : swapMiddleSlots (swapMiddleSlots s) = s := funext fun i => by fin_cases i <;> rfl
def swapMiddleSlotsEquiv : (Fin 4 → m) ≃ (Fin 4 → m) := ⟨swapMiddleSlots, swapMiddleSlots, swapMiddleSlots_swapMiddleSlots, swapMiddleSlots_swapMiddleSlots⟩
theorem comp_swapMiddleSlots_comp_swapMiddleSlots (D : (Fin 4 → m) → R) : (D ∘ swapMiddleSlots) ∘ swapMiddleSlots = D := funext fun s => congrArg D (swapMiddleSlots_swapMiddleSlots s)
def tensorOfMatrixMap (f : Matrix m m R →ₗ[R] Matrix m m R) : (Fin 4 → m) → R := fun s => f (single (s 3) (s 2) 1) (s 0) (s 1)
theorem matrix_map_of_tensorOfMatrixMap (f : Matrix m m R →ₗ[R] Matrix m m R) : pr (tensorOfMatrixMap f) = f :=
  (Matrix.stdBasis R m m).ext fun s => by ext i j; rw [stdBasis_eq_single, projector_single]; rfl
theorem tensor_eq_of_matrix_map_eq {D D' : (Fin 4 → m) → R} (h : pr D = pr D') : D = D' := funext fun s => by
  rw [show s = ![s 0, s 1, s 2, s 3] from funext fun i => by fin_cases i <;> rfl, ← projector_single D, ← projector_single D', h]
theorem single_one_map_ringHom (φ : R →+* S) (i j : m) : (single i j (1 : R)).map φ = single i j 1 := by
  ext a b; simp only [map_apply, single_apply]; split_ifs <;> simp
theorem comp_tensorOfMatrixMap (φ : R →+* S) (f : Matrix m m R →ₗ[R] Matrix m m R) (f' : Matrix m m S →ₗ[S] Matrix m m S) (h : ∀ b, (f b).map φ = f' (b.map φ)) : φ ∘ tensorOfMatrixMap f = tensorOfMatrixMap f' := funext fun s => by
  have := congrFun₂ (h (single (s 3) (s 2) 1)) (s 0) (s 1)
  rw [single_one_map_ringHom] at this; exact this
theorem tensor_mulVec_comp_swapMiddleSlots (A B C E : Matrix m m R) (D : (Fin 4 → m) → R) : (tn ![A, B, C, E] *ᵥ D) ∘ swapMiddleSlots = tn ![A, C, B, E] *ᵥ (D ∘ swapMiddleSlots) := funext fun s => by
  have entry (M : Fin 4 → Matrix m m R) (s t : Fin 4 → m) : tn M s t = M 0 (s 0) (t 0) * M 1 (s 1) (t 1) * M 2 (s 2) (t 2) * M 3 (s 3) (t 3) :=
    Fin.prod_univ_four fun j => M j (s j) (t j)
  refine (swapMiddleSlotsEquiv.sum_comp fun t => tn ![A, B, C, E] (swapMiddleSlots s) t * D t).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
  show tn ![A, B, C, E] (swapMiddleSlots s) (swapMiddleSlots t) * D (swapMiddleSlots t) = tn ![A, C, B, E] s t * D (swapMiddleSlots t)
  rw [entry, entry]
  exact congrArg (· * E (s 3) (t 3) * D (swapMiddleSlots t)) (mul_right_comm (A (s 0) (t 0)) (B (s 2) (t 2)) (C (s 1) (t 1)))
theorem matrix_stdBasis_repr_apply (X : Matrix m m R) (i j : m) : (Matrix.stdBasis R m m).repr X (i, j) = X i j :=
  (Matrix.stdBasis R m m).repr_apply_eq (fun X s => X s.1 s.2) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ⟨a, b⟩ => funext fun ⟨c, d⟩ => by simp [stdBasis_eq_single, Matrix.single_apply, Finsupp.single_apply]) X (i, j)
def fourTensorTrace (E : (Fin 4 → m) → R) : R := ∑ i, ∑ l, E ![i, l, l, i]
theorem trace_matrix_map_eq_fourTensorTrace (E : (Fin 4 → m) → R) : LinearMap.trace R _ (pr E) = fourTensorTrace E := by
  rw [LinearMap.trace_eq_matrix_trace R (Matrix.stdBasis R m m), Matrix.trace, Fintype.sum_prod_type]
  simp only [diag_apply, LinearMap.toMatrix_apply, stdBasis_eq_single, matrix_stdBasis_repr_apply, projector_single, fourTensorTrace]
theorem map_fourTensorTrace (φ : R →+* S) (E : (Fin 4 → m) → R) : φ (fourTensorTrace E) = fourTensorTrace (φ ∘ E) := by simp [fourTensorTrace, map_sum]
end
section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m]
def actionOnBilinearForms (g : RingAut K × GL m K) (X : Matrix m m K) : Matrix m m K := g.2.1 * X.map g.1 * g.2.1ᵀ
theorem inv_mul_conj_mul_cancel₂ (g : RingAut K × GL m K) (Y : Matrix m m K) : g.2⁻¹.1 * (g.2.1 * Y * g.2⁻¹.1) * g.2.1 = Y := by
  simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]
theorem inv_mul_congruence_mul_inv_transpose_cancel (g : RingAut K × GL m K) (Y : Matrix m m K) : g.2⁻¹.1 * (g.2.1 * Y * g.2.1ᵀ) * g.2⁻¹.1ᵀ = Y := by
  have t : g.2.1ᵀ * g.2⁻¹.1ᵀ = 1 := by rw [← transpose_mul, Units.inv_mul, transpose_one]
  simp only [Matrix.mul_assoc, t, Matrix.mul_one, Units.inv_mul_cancel_left]
theorem tensor_invariant_iff_conj_equivariant (g : RingAut K × GL m K) (D : (Fin 4 → m) → K) : tn ![g.2.1, g.2⁻¹.1ᵀ, g.2.1, g.2⁻¹.1ᵀ] *ᵥ (g.1 ∘ D) = D ↔ ∀ X, pr D (cj g X) = cj g (pr D X) := by
  have key (X) : pr (tn ![g.2.1, g.2⁻¹.1ᵀ, g.2.1, g.2⁻¹.1ᵀ] *ᵥ (g.1 ∘ D)) (cj g X) = cj g (pr D X) := by
    rw [pr_tn_mulVec_eq_mul, semilinearConj_apply, semilinearConj_apply, inv_mul_conj_mul_cancel₂]
    exact congrArg (fun x => g.2.1 * x * g.2⁻¹.1) (projector_map₂ g.1.toRingHom D X).symm
  refine ⟨fun h X => by have := key X; rwa [h] at this, fun h => tensor_eq_of_matrix_map_eq (LinearMap.ext fun b => ?_)⟩
  obtain ⟨X, rfl⟩ := (cj g).surjective b
  rw [key, h]
theorem actionOnBilinearForms_surjective (g : RingAut K × GL m K) (b : Matrix m m K) : ∃ X, actionOnBilinearForms g X = b :=
  ⟨(g.2⁻¹.1 * b * g.2⁻¹.1ᵀ).map g.1.symm, by
    rw [actionOnBilinearForms, Matrix.map_map, show (⇑g.1 ∘ ⇑g.1.symm) = id from funext g.1.apply_symm_apply, Matrix.map_id]
    have t : g.2⁻¹.1ᵀ * g.2.1ᵀ = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]
    simp only [Matrix.mul_assoc, t, Matrix.mul_one, Units.mul_inv_cancel_left]⟩
theorem tensor_invariant_iff_form_equivariant (g : RingAut K × GL m K) (D : (Fin 4 → m) → K) : tn ![g.2.1, g.2⁻¹.1ᵀ, g.2.1, g.2⁻¹.1ᵀ] *ᵥ (g.1 ∘ D) = D ↔ ∀ X, pr (D ∘ swapMiddleSlots) (actionOnBilinearForms g X) = actionOnBilinearForms g (pr (D ∘ swapMiddleSlots) X) := by
  have key (X) : pr ((tn ![g.2.1, g.2⁻¹.1ᵀ, g.2.1, g.2⁻¹.1ᵀ] *ᵥ (g.1 ∘ D)) ∘ swapMiddleSlots) (actionOnBilinearForms g X) = actionOnBilinearForms g (pr (D ∘ swapMiddleSlots) X) := by
    rw [tensor_mulVec_comp_swapMiddleSlots, show (![g.2.1, g.2.1, g.2⁻¹.1ᵀ, g.2⁻¹.1ᵀ] : Fin 4 → Matrix m m K) = ![g.2.1, g.2.1ᵀᵀ, g.2⁻¹.1ᵀ, g.2⁻¹.1ᵀ] from by rw [transpose_transpose], pr_tn_mulVec_eq_mul, actionOnBilinearForms, actionOnBilinearForms, inv_mul_congruence_mul_inv_transpose_cancel]
    exact congrArg (fun x => g.2.1 * x * g.2.1ᵀ) (projector_map₂ g.1.toRingHom (D ∘ swapMiddleSlots) X).symm
  refine ⟨fun h X => by have := key X; rwa [h] at this, fun h => ?_⟩
  have e : (tn ![g.2.1, g.2⁻¹.1ᵀ, g.2.1, g.2⁻¹.1ᵀ] *ᵥ (g.1 ∘ D)) ∘ swapMiddleSlots = D ∘ swapMiddleSlots := tensor_eq_of_matrix_map_eq (LinearMap.ext fun b => by obtain ⟨X, rfl⟩ := actionOnBilinearForms_surjective g b; rw [key, h])
  exact (comp_swapMiddleSlots_comp_swapMiddleSlots _).symm.trans (by rw [e, comp_swapMiddleSlots_comp_swapMiddleSlots])
theorem exists_equivariant_projector_tensor (G : Set (RingAut K × GL m K)) (M : Submodule K (Matrix m m K)) (nm : ∀ g ∈ G, ∀ a, cj g a ∈ M ↔ a ∈ M) (nd : ∀ a ∈ M, (∀ b ∈ M, (a * b).trace = 0) → a = 0) : ∃ D : (Fin 4 → m) → K, (∀ b, pr D b ∈ M) ∧ (∀ a ∈ M, pr D a = a) ∧ ∀ g ∈ G, ∀ X, pr D (cj g X) = cj g (pr D X) := by
  let B := ((LinearMap.mul K (Matrix m m K)).compr₂ (traceLinearMap m K K)).compl₂ M.subtype
  choose c hc using fun i j => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B ∘ₗ M.subtype) Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun a z => Subtype.ext (nd _ a.2 fun b j => DFunLike.congr_fun z ⟨b, j⟩)) (B (single i j 1))
  obtain ⟨D, e⟩ : ∃ D, ∀ i j, pr D (single i j 1) = c i j := ⟨fun s => (c (s 3) (s 2)).1 (s 0) (s 1), fun _ _ => Matrix.ext fun _ _ => projector_single ..⟩
  have p1 : LinearMap.range (pr D) ≤ M := by
    rw [LinearMap.range_eq_map, ← (stdBasis K m m).span_eq, Submodule.map_span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [stdBasis_eq_single, e]; exact (c i j).2
  have p0 (b) : pr D b ∈ M := p1 ⟨b, rfl⟩
  have p2 (b a) (i : a ∈ M) : (pr D b * a).trace = (b * a).trace := DFunLike.congr_fun (DFunLike.congr_fun ((stdBasis K m m).ext (f₁ := B ∘ₗ pr D) (f₂ := B) fun ⟨i, j⟩ => by rw [stdBasis_eq_single, LinearMap.comp_apply, e]; exact hc i j) b) ⟨a, i⟩
  have u (b x) (i : x ∈ M) (h : ∀ a ∈ M, (b * a).trace = (x * a).trace) : pr D b = x := sub_eq_zero.1 (nd _ (sub_mem (p0 b) i) fun a j => by rw [sub_mul, trace_sub, p2 _ _ j, h a j, sub_self])
  have tc (g : RingAut K × GL m K) (b) : (cj g b).trace = g.1 b.trace := by rw [semilinearConj_apply, trace_units_conj, AddMonoidHom.map_trace]
  exact ⟨D, p0, fun a i => u a a i fun _ _ => rfl, fun g o X => u _ _ ((nm g o _).2 (p0 X)) ((cj g).surjective.forall.2 fun a j => by rw [← map_mul, ← map_mul, tc, tc, p2 _ _ ((nm g o _).1 j)])⟩
end
end ProPGrothendieck.BigImage₂
