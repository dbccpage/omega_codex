import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.DualNumberPolynomial

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {C n : Type} [Field C] [Fintype n] [DecidableEq n] {g : ℕ}
theorem c3_anti (x y : Fin g ⊕ Fin g → Matrix n n C) : (mu x y).trace = -(mu y x).trace := by
  simp only [mu, trace_sum, trace_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [trace_mul_comm (x _), trace_mul_comm (x (.inr i))]; ring
theorem trace_mu_commutator_eq (Z : Matrix n n C) (Y ζ : Fin g ⊕ Fin g → Matrix n n C) :
    (mu (fun k => Z * Y k - Y k * Z) ζ).trace = (Z * (mu Y ζ + mu ζ Y)).trace := by
  simp only [mu, trace_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_mul, mul_sub, mul_add, trace_sub, trace_add, mul_assoc]
  rw [trace_mul_comm (Y _), trace_mul_comm (Y (.inr i)), mul_assoc, mul_assoc]; ring
theorem c3_dual (f : (Fin g ⊕ Fin g → Matrix n n C) →ₗ[C] C) : ∃ ζ, ∀ ξ, f ξ = (mu ξ ζ).trace := by
  have h : ∀ φ : Matrix n n C →ₗ[C] C, ∃ B, ∀ A, φ A = (A * B).trace := fun φ => ⟨.of fun j i => φ (single i j 1), fun A => by
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, trace, diag, mul_apply, of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
  choose B hB using fun k => h (f ∘ₗ LinearMap.single C (fun _ => Matrix n n C) k)
  refine ⟨Sum.elim (fun i => -B (.inr i)) fun i => B (.inl i), fun ξ => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single ξ]
  simp only [LinearMap.comp_apply, LinearMap.coe_single] at hB
  simp [map_sum, hB, mu, trace_sum, Finset.sum_add_distrib]
theorem scalar_eq_zero_of_trace_sq_snd_eq_zero [CharZero C] {K : Type} [Field K] [Algebra K C] (Y : Fin g ⊕ Fin g → Matrix n n C) (Z : Matrix n n C) (s : Fin g ⊕ Fin g → C)
    (hY : ∃ k, (Y k).trace ≠ 0) (ξ) (hξ : ∀ k, ξ k = Z * Y k - Y k * Z + scalar n (s k))
    (h : ∀ u : _ → K, ((∑ k, u k • du Y ξ k) * ∑ k, u k • du Y ξ k).trace.snd = 0) (k) : s k = 0 := by
  obtain ⟨j, hj⟩ := hY
  have e : ∀ (A : Matrix n n C) (t : C), (A * (Z * A - A * Z + scalar n t) + (Z * A - A * Z + scalar n t) * A).trace = 2 * (t * A.trace) := fun A t => by
    rw [trace_add, trace_mul_comm _ A, mul_add, mul_sub, trace_add, trace_sub, trace_mul_comm A (A * Z), mul_assoc, sub_self,
      scalar_apply, ← smul_eq_mul_diagonal, trace_smul, smul_eq_mul]; ring
  have h1 : ∀ k, s k * (Y k).trace = 0 := fun k => by
    have := h (Pi.single k 1)
    rw [sum_smul_eq_dualNumberMatrixOfPair, dualNumberMatrixOfPair_mul, dualNumberMatrixOfPair_trace_snd] at this
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [hξ, e] at this
    simpa using this
  have h2 : (s j + s k) * (Y j + Y k).trace = 0 := by
    have := h (Pi.single j 1 + Pi.single k 1)
    rw [sum_smul_eq_dualNumberMatrixOfPair, dualNumberMatrixOfPair_mul, dualNumberMatrixOfPair_trace_snd] at this
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    rw [show ξ j + ξ k = Z * (Y j + Y k) - (Y j + Y k) * Z + scalar n (s j + s k) by rw [hξ, hξ, map_add]; noncomm_ring, e] at this
    simpa [-trace_add] using this
  have h3 := (mul_eq_zero.1 (h1 j)).resolve_right hj
  rw [h3, zero_add, trace_add, mul_add, h1, add_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_right hj
end

theorem c3_sz (sz : NeighbourhoodOrbitsDense) {p : ℕ} [Fact p.Prime] {g : ℕ} {n : Type} [Fintype n] [DecidableEq n] (o : Fin g) {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : N ≠ 0)
    (Y : Fin g ⊕ Fin g → Matrix n n (DualNumber ℂ_[p]))
    (h : ∀ S ∈ symplecticGroup (Fin g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ v : Fin g ⊕ Fin g → ℚ_[p], v (.inl o) = 0 → v (.inr o) = 0 →
      (fq N (matrixActOnFamily S Y (.inl o)) (symplecticContract v (matrixActOnFamily S Y))).snd = 0) (x u : Fin g ⊕ Fin g → ℂ_[p]) (hx : mu x u = 0) :
    (fq N (∑ k, x k • Y k) (∑ k, u k • Y k)).snd = 0 := by
  obtain ⟨P, hP⟩ := c3_pol N Y
  rw [← hP]
  refine sz p g o η P hη (fun S hS hn u hu => ?_) x u hx
  obtain ⟨v, hv, hv'⟩ := exists_J_mulVec_eq (u - Pi.single (.inl o) (u (.inl o)))
  have := h Sᵀ (SymplecticGroup.transpose_mem hS) (fun i k => by simpa [one_apply, eq_comm] using hn k i) v
    (hv' _ (by simpa using hu)) (hv' _ (by simp))
  rw [← fq_add_of_lie_eq_zero N hN _ _ (u (.inl o) • matrixActOnFamily Sᵀ Y (.inl o)) (by simp [Ring.lie_def])] at this
  rw [Sum.comp_elim, hP]
  simp only [Function.comp, algebraMap_smul]
  convert this using 3
  · rfl
  have e := c3_sum Sᵀ u Y
  rw [transpose_transpose] at e
  rw [symplecticContract, hv, ← e]
  simp [sub_smul, Pi.single_apply, ite_smul]

theorem c3_main (gr : WordGrading) (n1 : N1) (sz : NeighbourhoodOrbitsDense) (sp : HandleSymplecticLieAlgebra) : C3 := by
  intro p _ X
  obtain ⟨m, m1, m2, o, η, hη, hn⟩ := n1 p X
  obtain ⟨e, he⟩ := gr p X
  have tsp : ∀ v : X.I → ℚ_[p], tv v ∈ LieAlgebra.Symplectic.sp (Fin X.g) ℚ_[p] := fun v =>
    (((sp ℚ_[p] X.g fun _ => True).1 v).1 fun _ _ => trivial).1
  have lin : ∀ w : X.I → ℚ_[p], ∃ δ : X.I → GeneratorFreeAlgebra X, IsHomogeneousLeadingTerm 0 δ ∧ ∀ (A : Type) [Ring A] [Algebra ℚ_[p] A] (Y : X.I → A),
      FreeAlgebra.lift ℚ_[p] Y ∘ δ = fun i => w i • symplecticContract w Y := fun w =>
    ⟨_, (he _ fun _ => rfl).2.2.1 _ (tsp w), fun A _ _ Y => by funext i; rw [← sum_tv_smul_eq_smul_symplecticContract]; simp⟩
  have key : ∀ S ∈ symplecticGroup (Fin X.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ l ≥ 1, ∀ v : X.I → ℚ_[p], v (.inl o) = 0 → v (.inr o) = 0 →
      ∃ δ : X.I → GeneratorFreeAlgebra X, IsHomogeneousLeadingTerm (m * l) δ ∧ ∀ (A : Type) [Ring A] [Algebra ℚ_[p] A] (Y : X.I → A) a u, a = matrixActOnFamily S Y (.inl o) → u = symplecticContract v (matrixActOnFamily S Y) →
        matrixActOnFamily S (FreeAlgebra.lift ℚ_[p] Y ∘ δ) =
          (fun i => v i • (fun t => ⁅a, t⁆)^[m * l] u) + Pi.single (.inr o) (-(2⁻¹ : ℚ_[p]) • c3H a u (m * l) u) := by
    intro S hS hs l hl v v1 v2
    obtain ⟨δ, d1, d2, d3, d4⟩ := hn S hS hs _ (fun _ => rfl) l hl _ (tsp v)
      (((sp ℚ_[p] X.g fun i => i ≠ o).1 v).1 (by rintro (i | i) hi rfl <;> contradiction)).2
    exact ⟨δ, d1, fun A _ _ Y a u ha hu => c3_key hS o v v2 (m2.mul_right l) δ _ rfl d2 d3 d4 Y a u ha hu⟩
  clear hn he
  refine ⟨m, m1, m2, fun n _ _ i Y hM hG hY => ⟨hM, fun ξ hξ => ⟨fun h => ?_, ?_⟩⟩⟩
  · refine Exists.elim (hG 1 ξ hξ fun x u hx l hl => c3_sz sz o hη (by positivity) _ (fun S hS hs v v1 v2 => ?_) x u hx) fun Z ⟨s, hs⟩ => ?_
    rotate_left
    · have := scalar_eq_zero_of_trace_sq_snd_eq_zero (K := ℚ_[p]) Y Z s hY ξ hs fun u => ?_
      · exact ⟨Z, fun k => by simp [hs, this]⟩
      obtain ⟨v, rfl, -⟩ := exists_J_mulVec_eq u
      refine c3_bil v (fun w => (symplecticContract v (du Y ξ) * symplecticContract w (du Y ξ)).trace.snd) (fun x y => by simp [symplecticContract_add_left, mul_add]) fun w _ hw => ?_
      obtain ⟨δ, d1, d2⟩ := lin v
      obtain ⟨δ', d1', d2'⟩ := lin w
      have := h _ _ _ _ d1 d1'
      rw [d2, d2', mu_smul_eq_neg_symplecticContract_mul, symplecticContract_smul] at this
      simpa [hw] using this
    · obtain ⟨δ, d1, d2⟩ := key S hS hs l hl v v1 v2
      refine c3_bil v (fun w => ((fun t => ⁅matrixActOnFamily S (du Y ξ) (.inl o), t⁆)^[m * l] (symplecticContract v (matrixActOnFamily S (du Y ξ))) * symplecticContract w (matrixActOnFamily S (du Y ξ))).trace.snd)
        (fun x y => by simp [symplecticContract_add_left, mul_add]) fun w w0 hw => ?_
      obtain ⟨δ', d1', d2'⟩ := lin (S⁻¹ *ᵥ w)
      have := h _ _ _ _ d1 d1'
      rw [d2', mu_smul_eq_neg_symplecticContract_mul, ← symplecticContract_symplectic_invariant hS, ← symplecticContract_symplectic_invariant hS _ (du Y ξ), mulVec_mulVec, mul_nonsing_inv _ (SymplecticGroup.symplectic_det hS), one_mulVec,
        d2 _ _ _ _ rfl rfl, symplecticContract_add_right, symplecticContract_smul, symplecticContract_single_inr, w0 _ v1 v2] at this
      simpa [hw] using this
  · rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro f hf
    rw [Submodule.mem_dualAnnihilator] at hf
    obtain ⟨ζ, hζ⟩ := c3_dual f
    have hf := fun w hw => (hζ w).symm.trans (hf w (Submodule.subset_span hw))
    have t1 : mu Y ζ + mu ζ Y = 0 := ext_iff_trace_mul_left.2 fun Z => by
      rw [← trace_mu_commutator_eq, hf _ (.inl ⟨Z, fun _ => rfl⟩)]; simp
    have t2 : ∀ k, (ζ k).trace = 0 := fun k => by
      obtain ⟨v, hv, -⟩ := exists_J_mulVec_eq (Pi.single k (1 : ℂ_[p]))
      have := hf (fun i => v i • 1) (.inr (.inl fun k => ⟨v k, by simp [smul_one_eq_diagonal]⟩))
      rw [c3_mul, symplecticContract, hv] at this
      simpa [Pi.single_apply, ite_smul] using this
    refine Exists.elim (hG (i + 1) ζ t1 fun x u hx l hl =>
      c3_sz sz o hη (Nat.mul_ne_zero (by omega) (by omega)) _ (fun S hS hs v v1 v2 => ?_) x u hx) fun Z ⟨s, hs⟩ => ?_
    rotate_left
    · have : ζ = fun k => Z * Y k - Y k * Z := funext fun k => by
        have := t2 k
        obtain ⟨j, hj⟩ := hY
        have ne : Nonempty n := by
          by_contra hc
          rw [not_nonempty_iff] at hc
          exact hj (by simp [trace])
        rw [hs, trace_add, trace_sub, trace_mul_comm, sub_self] at this
        have : s k = 0 := by simpa using this
        simp [hs, this]
      rw [hζ, c3_anti, this, trace_mu_commutator_eq, hξ]; simp
    · obtain ⟨δ, d1, d2⟩ := key S hS hs l (by omega) v v1 v2
      have := hf _ (.inr (.inr ⟨m * l, by nlinarith, δ, d1, rfl⟩))
      rw [← mu_symplectic_invariant hS, d2 _ _ _ _ rfl rfl, mu_add_left, c3_mul, mu_single_inr_left] at this
      have e1 : matrixActOnFamily S (du Y ζ) = du (matrixActOnFamily S Y) (matrixActOnFamily S ζ) := funext fun k => sum_smul_eq_dualNumberMatrixOfPair _ _ _
      have e2 : symplecticContract v (du (matrixActOnFamily S Y) (matrixActOnFamily S ζ)) = dualNumberMatrixOfPair (symplecticContract v (matrixActOnFamily S Y)) (symplecticContract v (matrixActOnFamily S ζ)) := sum_smul_eq_dualNumberMatrixOfPair _ _ _
      rw [e1, e2]
      refine (c3_der _ _ _ _ _ _ _).trans ?_
      rw [neg_smul, neg_mul, neg_neg, smul_mul_assoc, trace_add, trace_smul, Algebra.smul_def, map_inv₀, map_ofNat] at this
      rw [(m2.mul_right l).neg_one_pow]
      linear_combination 2 * this
end ProPGrothendieck.SurfaceGroupOuterActions.A
