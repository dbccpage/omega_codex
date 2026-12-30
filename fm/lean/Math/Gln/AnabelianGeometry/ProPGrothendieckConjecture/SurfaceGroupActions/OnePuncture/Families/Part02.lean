import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LeadingTermStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.Antisymmetry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A hiding TangentKernelIsTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

theorem onePunctureFamily_C5 : LeadingTermCalculusVariant → N1 → C5 := by
  intro sk n1 p _ X M
  have sp := sp_holds₃
  have sz := sz_main sp
  obtain ⟨m, m1, m2, o, η, hη, hn⟩ := n1 p X M
  obtain ⟨-, he, -, -, hm, -⟩ := sk p X M
  have tsp : ∀ v : M.C.I → ℚ_[p], tv v ∈ LieAlgebra.Symplectic.sp (Fin M.C.g) ℚ_[p] := fun v =>
    (((sp ℚ_[p] M.C.g fun _ => True).1 v).1 fun _ _ => trivial).1
  have lin : ∀ w : M.C.I → ℚ_[p], ∃ δ : X.I → GeneratorFreeAlgebra₂ X, IsHomogeneousLeadingTerm₂ 0 δ ∧ ∀ (A : Type) [Ring A] [Algebra ℚ_[p] A] (Y : X.I → A),
      FreeAlgebra.lift ℚ_[p] Y ∘ δ ∘ M.e = fun i => w i • symplecticContract w (Y ∘ M.e) := fun w =>
    ⟨fun j => ∑ k, tv w (M.e.symm j) k • M.ι k, he _ (tsp w) _ fun i => by simp, fun A _ _ Y => by funext i; rw [← sum_tv_smul_eq_smul_symplecticContract]; simp⟩
  have key : ∀ S ∈ symplecticGroup (Fin M.C.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ l ≥ 1, ∀ v : M.C.I → ℚ_[p], v (.inl o) = 0 → v (.inr o) = 0 →
      ∃ δ : X.I → GeneratorFreeAlgebra₂ X, IsHomogeneousLeadingTerm₂ (m * l) δ ∧ ∀ (A : Type) [Ring A] [Algebra ℚ_[p] A] (Y : X.I → A) a u, a = matrixActOnFamily S (Y ∘ M.e) (.inl o) → u = symplecticContract v (matrixActOnFamily S (Y ∘ M.e)) →
        matrixActOnFamily S (FreeAlgebra.lift ℚ_[p] Y ∘ δ ∘ M.e) =
          (fun i => v i • (fun t => ⁅a, t⁆)^[m * l] u) + Pi.single (.inr o) (-(2⁻¹ : ℚ_[p]) • c3H a u (m * l) u) := by
    intro S hS hs l hl v v1 v2
    obtain ⟨δ, d1, d2, d4⟩ := hn S hS hs _ (fun _ => rfl) l hl _ (tsp v)
      (((sp ℚ_[p] M.C.g fun i => i ≠ o).1 v).1 (by rintro (i | i) hi rfl <;> contradiction)).2
    refine ⟨δ, d1, fun A _ _ Y a u ha hu => ?_⟩
    let θ : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] FreeAlgebra ℚ_[p] M.C.I := FreeAlgebra.lift ℚ_[p] (FreeAlgebra.ι ℚ_[p] ∘ M.e.symm)
    have t0 : ∀ k, θ (FreeAlgebra.ι ℚ_[p] (M.e k)) = FreeAlgebra.ι ℚ_[p] k := fun k => by simp [θ]
    have t1 : (FreeAlgebra.lift ℚ_[p] (Y ∘ M.e)).comp θ = FreeAlgebra.lift ℚ_[p] Y := by ext i; simp [θ]
    rw [← t1]
    refine c3_key hS o v v2 (m2.mul_right l) (θ ∘ δ ∘ M.e) _ rfl (fun i hi => ?_) ?_ (fun φ i => d4 (φ.comp θ) _) _ a u ha hu
    · have := congrArg θ (d2 i hi)
      rw [map_iterate_lie] at this
      simpa only [map_sum, map_smul, t0, matrixActOnFamily, Function.comp_apply] using this
    · have := congrArg θ (hm _ δ d1)
      simpa only [mu, map_add, map_sum, map_sub, map_mul, map_zero, t0, Function.comp_apply] using this
  clear hn he hm
  refine ⟨m, m1, m2, fun n _ _ i Y ⟨hM, hC, hY, hG⟩ => ⟨hM, fun Z h => hC Z fun k => h _, fun ξ => ⟨fun h => ?_, fun hξ => ?_⟩⟩⟩
  · have ed : du Y ξ ∘ M.e = du (Y ∘ M.e) (ξ ∘ M.e) := rfl
    refine Exists.elim (hG 1 (ξ ∘ M.e) fun x u hx l hl => c3_sz sz o hη (by positivity) _ (fun S hS hs v v1 v2 => ?_) x u hx) fun Z ⟨s, hs⟩ => ?_
    rotate_left
    · have := scalar_eq_zero_of_trace_sq_snd_eq_zero (K := ℚ_[p]) _ Z s hY _ hs fun u => ?_
      · exact ⟨Z, fun k => by simpa [this] using hs (M.e.symm k)⟩
      obtain ⟨v, rfl, -⟩ := exists_J_mulVec_eq u
      rw [← ed]
      refine c3_bil v (fun w => (symplecticContract v (du Y ξ ∘ M.e) * symplecticContract w (du Y ξ ∘ M.e)).trace.snd) (fun x y => by simp [symplecticContract_add_left, mul_add]) fun w _ hw => ?_
      obtain ⟨δ, d1, d2⟩ := lin v
      obtain ⟨δ', d1', d2'⟩ := lin w
      have := h _ _ _ _ d1 d1'
      rw [d2, d2', mu_smul_eq_neg_symplecticContract_mul, symplecticContract_smul] at this
      simpa [hw] using this
    · obtain ⟨δ, d1, d2⟩ := key S hS hs l hl v v1 v2
      rw [← ed]
      refine c3_bil v (fun w => ((fun t => ⁅matrixActOnFamily S (du Y ξ ∘ M.e) (.inl o), t⁆)^[m * l] (symplecticContract v (matrixActOnFamily S (du Y ξ ∘ M.e))) * symplecticContract w (matrixActOnFamily S (du Y ξ ∘ M.e))).trace.snd)
        (fun x y => by simp [symplecticContract_add_left, mul_add]) fun w w0 hw => ?_
      obtain ⟨δ', d1', d2'⟩ := lin (S⁻¹ *ᵥ w)
      have := h _ _ _ _ d1 d1'
      rw [d2', mu_smul_eq_neg_symplecticContract_mul, ← symplecticContract_symplectic_invariant hS, ← symplecticContract_symplectic_invariant hS _ (du Y ξ ∘ M.e), mulVec_mulVec, mul_nonsing_inv _ (SymplecticGroup.symplectic_det hS), one_mulVec,
        d2 _ _ _ _ rfl rfl, symplecticContract_add_right, symplecticContract_smul, symplecticContract_single_inr, w0 _ v1 v2] at this
      simpa [hw] using this
  · rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro f hf
    rw [Submodule.mem_dualAnnihilator] at hf
    obtain ⟨ζ, hζ⟩ := c3_dual (f ∘ₗ LinearMap.funLeft ℂ_[p] _ M.e.symm)
    replace hζ : ∀ w, f w = (mu (w ∘ M.e) ζ).trace := fun w => by
      rw [← hζ, LinearMap.comp_apply]; congr 1; funext k; simp [LinearMap.funLeft_apply]
    have hf := fun w hw => (hζ w).symm.trans (hf w (Submodule.subset_span hw))
    have t2 : ∀ k, (ζ k).trace = 0 := fun k => by
      obtain ⟨v, hv, -⟩ := exists_J_mulVec_eq (Pi.single k (1 : ℂ_[p]))
      have := hf (fun i => v (M.e.symm i) • 1) (.inl fun k => ⟨v (M.e.symm k), by simp [smul_one_eq_diagonal]⟩)
      simp only [Function.comp_def, Equiv.symm_apply_apply] at this
      rw [c3_mul, symplecticContract, hv] at this
      simpa [Pi.single_apply, ite_smul] using this
    refine Exists.elim (hG (i + 1) ζ fun x u hx l hl =>
      c3_sz sz o hη (Nat.mul_ne_zero (by omega) (by omega)) _ (fun S hS hs v v1 v2 => ?_) x u hx) fun Z ⟨s, hs⟩ => ?_
    rotate_left
    · have : ζ = fun k => Z * (Y ∘ M.e) k - (Y ∘ M.e) k * Z := funext fun k => by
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
      have := hf _ (.inr ⟨m * l, by nlinarith, δ, d1, rfl⟩)
      rw [Function.comp_assoc, ← mu_symplectic_invariant hS, d2 _ _ _ _ rfl rfl, mu_add_left, c3_mul, mu_single_inr_left] at this
      have e1 : matrixActOnFamily S (du (Y ∘ M.e) ζ) = du (matrixActOnFamily S (Y ∘ M.e)) (matrixActOnFamily S ζ) := funext fun k => sum_smul_eq_dualNumberMatrixOfPair _ _ _
      have e2 : symplecticContract v (du (matrixActOnFamily S (Y ∘ M.e)) (matrixActOnFamily S ζ)) = dualNumberMatrixOfPair (symplecticContract v (matrixActOnFamily S (Y ∘ M.e))) (symplecticContract v (matrixActOnFamily S ζ)) := sum_smul_eq_dualNumberMatrixOfPair _ _ _
      rw [e1, e2]
      refine (c3_der _ _ _ _ _ _ _).trans ?_
      rw [neg_smul, neg_mul, neg_neg, smul_mul_assoc, trace_add, trace_smul, Algebra.smul_def, map_inv₀, map_ofNat] at this
      rw [(m2.mul_right l).neg_one_pow]
      linear_combination 2 * this
end ProPGrothendieck.SurfaceGroupOuterActions.K
