import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.HermitianCone
noncomputable section
open NumberField Matrix Filter Topology
namespace ArtinAllFields.Ch.PD.HermitianFamily
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Q Q' : HermitianFamily K N}

theorem finrank_eq : Module.finrank ℝ (HermitianFamily K N) = Fintype.card (InfinitePlace K) * N * N := by
  let e : HermitianFamily K N ≃ₗ[ℝ] (InfinitePlace K × Fin N × Fin N → ℝ) := {
    toFun Q p := (Q.mat p.1 p.2.1 p.2.2).re + (Q.mat p.1 p.2.1 p.2.2).im
    map_add' _ _ := by ext; simp; ring
    map_smul' _ _ := by ext; simp; ring
    invFun A := mk (fun w => of fun i j => ⟨(A (w, i, j) + A (w, j, i)) / 2, (A (w, i, j) - A (w, j, i)) / 2⟩) fun w => by
      ext i j; apply Complex.ext <;> simp <;> ring
    left_inv Q := by ext w i j; show Complex.mk _ _ = _; apply Complex.ext <;> simp [← (Q.herm w).apply j i] <;> ring
    right_inv A := by ext ⟨w, i, j⟩; show (A (w, i, j) + A (w, j, i)) / 2 + (A (w, i, j) - A (w, j, i)) / 2 = _; ring }
  simp [e.finrank_eq, mul_assoc]

@[simp] theorem evalComplex_zero : evC 0 Q = 0 := by simp [evC_apply]

theorem evalComplex_smul (c : ℝ) (z) : evC (c • z) Q = c * (c * evC z Q) := by simp [evC_apply, mulVec_smul, Finset.mul_sum]

theorem evalComplex_nonneg_of_mem_pos (h : Q ∈ pos K N) (z) : 0 ≤ evC z Q := (eq_or_ne z 0).elim (fun e => by simp [e]) fun n => (h z n).le

@[fun_prop] theorem continuous_mat (w) : Continuous fun Q : HermitianFamily K N => Q.mat w :=
  LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) ⟨⟨fun Q : HermitianFamily K N => Q.mat w, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem continuous_evalComplex : Continuous fun p : HermitianFamily K N × _ => evC p.2 p.1 := by simp only [evC_apply]; fun_prop

theorem evalComplex_one (z) : evC z (1 : HermitianFamily K N) = ∑ p : InfinitePlace K × Fin N, ‖z p.1 p.2‖ ^ 2 := by
  simp [evC_apply, dotProduct, Fintype.sum_prod_type, Complex.sq_norm, Complex.normSq_apply]

theorem norm_sq_le_evalComplex_one (z : InfinitePlace K → Fin N → ℂ) (w i) : ‖z w i‖ ^ 2 ≤ evC z 1 := by
  rw [evalComplex_one]; exact Finset.single_le_sum (f := fun p : _ × _ => ‖z p.1 p.2‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (w, i))

theorem one_mem_pos : 1 ∈ pos K N := fun z n => by
  obtain ⟨w, n⟩ := Function.ne_iff.1 n
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  exact (pow_pos (norm_pos_iff.2 n) 2).trans_le (norm_sq_le_evalComplex_one z w i)

theorem isOpen_pos : IsOpen (pos K N) := isOpen_iff_mem_nhds.2 fun Q h => by
  filter_upwards [(isCompact_sphere (0 : InfinitePlace K → Fin N → ℂ) 1).eventually_forall_of_forall_eventually (x₀ := Q) (P := fun Q z => 0 < evC z Q)
    fun z m => (continuous_evalComplex.tendsto (Q, z)).eventually_const_lt (h z (by rintro rfl; simp at m))] with P k z n
  simpa [evalComplex_smul, n] using k (‖z‖⁻¹ • z) (by simp [norm_smul, n])

theorem convex_pos : Convex ℝ (pos K N) := convex_iff_forall_pos.2 fun Q h Q' h' a b a0 b0 _ z n => by
  rw [map_add, map_smul, map_smul]; exact add_pos (mul_pos a0 (h z n)) (mul_pos b0 (h' z n))

theorem near (t : ℝ) (l : t > 1) (P : pos K N) : ∃ U ∈ 𝓝 P, ∀ Q ∈ U, ∀ Q' ∈ U, ∀ x, ev x Q.1 ≤ t * ev x Q'.1 := by
  have := (isOpen_pos.preimage (f := fun p : pos K N × pos K N => t • p.2.1 - p.1.1) (by fun_prop)).mem_nhds (x := (P, P)) fun z n => by
    simpa using lt_mul_left (P.2 z n) l
  rw [nhds_prod_eq, mem_prod_self_iff] at this
  exact this.imp fun U h => ⟨h.1, fun Q m Q' m' x => by simpa [ev] using evalComplex_nonneg_of_mem_pos (h.2 (Set.mk_mem_prod m m')) (emb x)⟩

theorem compare {B : Set (pos K N)} (h : IsCompact B) : ∃ c > 0, ∀ Q ∈ B, ∀ x, c * ev x 1 ≤ ev x Q.1 ∧ ev x Q.1 ≤ ev x 1 / c := by
  have h := h.insert ⟨1, one_mem_pos⟩
  obtain ⟨c, c0, k⟩ := ((h.prod h).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun c p => p.2.1 - c • p.1.1 ∈ pos K N) fun p _ =>
    (isOpen_pos.preimage (f := fun q : ℝ × pos K N × pos K N => q.2.2.1 - q.1 • q.2.1.1) (by fun_prop)).mem_nhds (by simp)).exists_gt
  exact ⟨c, c0, fun Q m x => ⟨by simpa [ev] using evalComplex_nonneg_of_mem_pos (k (⟨1, one_mem_pos⟩, Q) ⟨.inl rfl, .inr m⟩) (emb x),
    (le_div_iff₀' c0).2 (by simpa [ev] using evalComplex_nonneg_of_mem_pos (k (Q, ⟨1, one_mem_pos⟩) ⟨.inr m, .inl rfl⟩) (emb x))⟩⟩

theorem eq_zero (h : ∀ z, evC z Q = 0) : Q = 0 := ext fun w => by
  classical
  have k (x) : (star x ⬝ᵥ Q.mat w *ᵥ x).re = 0 := by
    rw [← h (Pi.single w x), evC_apply, Fintype.sum_eq_single w fun u n => by simp [n]]; simp
  exact (Q.herm w).eigenvalues_eq_zero_iff.1 (funext fun i => ((Q.herm w).eigenvalues_eq i).trans (k _))

theorem hom_eq_one (f : InfinitePlaceGeneralLinear K N →* ℤ) : f = 1 := by
  classical
  suffices ∀ (f : GL (Fin N) ℂ →* ℤ) g, f g = 1 from MonoidHom.pi_ext fun w => this (f.comp (.mulSingle (fun _ => GL (Fin N) ℂ) w))
  intro f g
  have sq (u : GL (Fin N) ℂ) (A) (e : A * A = u.1) : f u = 1 := by
    obtain ⟨a, rfl⟩ : IsUnit A := isUnit_mul_self_iff.1 (e ▸ u.isUnit)
    rw [← (Units.ext e : a * a = u), f.map_mul]; exact Int.isUnit_mul_self ((Group.isUnit a).map f)
  refine diagonal_transvection_induction_of_det_ne_zero (fun A => ∀ u : GL (Fin N) ℂ, A = u.1 → f u = 1) g.1 g.det_ne_zero
    (fun D _ u e => ?_) (fun t u e => ?_) (fun A B a b ha hb u e => ?_) g rfl
  · choose d hd using fun i => IsAlgClosed.exists_eq_mul_self (D i)
    exact sq u (diagonal d) (by simp [← e, hd])
  · exact sq u (transvection t.i t.j (t.c / 2)) (by rw [transvection_mul_transvection_same _ _ t.hij, add_halves]; exact e)
  · rw [← (Units.ext e : GeneralLinearGroup.mkOfDetNeZero A a * GeneralLinearGroup.mkOfDetNeZero B b = u), f.map_mul, ha _ rfl, hb _ rfl, one_mul]

variable [IsTotallyComplex K]

open InfinitePlace.Completion in
theorem dense_emb : DenseRange (emb (K := K) (N := N)) := by
  have a (w : InfinitePlace K) : DenseRange fun x : WithAbs w.1 => w.embedding (WithAbs.equiv w.1 x) := by
    simpa only [Function.comp_def, extensionEmbedding_coe] using
      (surjective_extensionEmbedding_of_isComplex (IsTotallyComplex.isComplex w)).denseRange.comp (denseRange_coe w) (isometry_extensionEmbedding w).continuous
  have b : DenseRange fun (x : K) (w : InfinitePlace K) => w.embedding x :=
    (DenseRange.piMap a).comp (InfinitePlace.denseRange_algebraMap_pi K) (.piMap fun w => w.isometry_embedding.continuous)
  exact DenseRange.comp (g := fun (z : Fin N → InfinitePlace K → ℂ) w i => z i w) Function.swap_bijective.2.denseRange (.piMap fun _ => b) (by fun_prop)

theorem evalComplex_nonneg_of_eval_nonneg (h : ∀ x, 0 ≤ ev x Q) (z) : 0 ≤ evC z Q :=
  dense_emb.induction_on (p := (0 ≤ evC · Q)) z (isClosed_le continuous_const (by simp only [evC_apply]; fun_prop)) h

theorem ev_ext (Q Q' : HermitianFamily K N) (h : ∀ x, ev x Q = ev x Q') : Q = Q' := sub_eq_zero.1 <| eq_zero fun z =>
  le_antisymm (by simpa using evalComplex_nonneg_of_eval_nonneg (Q := Q' - Q) (by simp [h]) z) (evalComplex_nonneg_of_eval_nonneg (by simp [h]) z)

end ArtinAllFields.Ch.PD.HermitianFamily
