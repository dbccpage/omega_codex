import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.GeneralPosition.FirstOrderVanishingLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A hiding TangentKernelIsTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

theorem le_C5 : LeadingTermCalculus → SymplecticMovesLeadingTerms → N1 → C5 := by
  intro sk sm n1 p _ X M
  have sp := sp_holds₃
  obtain ⟨η, hη, hn⟩ := sm p X M
  obtain ⟨-, he, -, -, hm, -⟩ := sk p X M
  have tsp : ∀ v : Fin 1 ⊕ Fin 1 → ℚ_[p], tv v ∈ LieAlgebra.Symplectic.sp (Fin 1) ℚ_[p] := fun v =>
    (((sp ℚ_[p] 1 fun _ => True).1 v).1 fun _ _ => trivial).1
  have lin : ∀ w : Fin 1 ⊕ Fin 1 → ℚ_[p], ∃ δ : X.I → GeneratorFreeAlgebra₂ X, IsHomogeneousLeadingTerm₂ 0 δ ∧ ∀ (A : Type) [Ring A] [Algebra ℚ_[p] A] (Y : X.I → A),
      FreeAlgebra.lift ℚ_[p] Y ∘ δ ∘ M.e = fun i => w i • symplecticContract w (Y ∘ M.e) := fun w =>
    ⟨fun j => ∑ k, tv w (M.e.symm j) k • M.ι k, he _ (tsp w) _ fun i => by simp, fun A _ _ Y => by funext i; rw [← sum_tv_smul_eq_smul_symplecticContract]; simp⟩
  set T := {m | Even m ∧ ∃ δ : X.I → GeneratorFreeAlgebra₂ X, IsHomogeneousLeadingTerm₂ m δ ∧ δ (M.e (.inl 0)) = (fun t => ⁅M.ι (.inl 0), t⁆)^[m] (M.ι (.inr 0)) ∧
    ∀ (φ : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] ℚ_[p]) i, φ (δ i) = 0} with hT
  have key : ∀ S ∈ symplecticGroup (Fin 1) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ m ∈ T,
      ∃ δ : X.I → GeneratorFreeAlgebra₂ X, IsHomogeneousLeadingTerm₂ m δ ∧ ∀ (A : Type) [Ring A] [Algebra ℚ_[p] A] (Y : X.I → A) a u, a = matrixActOnFamily S (Y ∘ M.e) (.inl 0) → u = matrixActOnFamily S (Y ∘ M.e) (.inr 0) →
        matrixActOnFamily S (FreeAlgebra.lift ℚ_[p] Y ∘ δ ∘ M.e) = Sum.elim (fun _ => (fun t => ⁅a, t⁆)^[m] u) fun _ => -(2⁻¹ : ℚ_[p]) • c3H a u m u := by
    rintro S hS hs m ⟨m2, δ, d1, d2, d4⟩
    have hi' : S * S⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det hS)
    let τ : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] GeneratorFreeAlgebra₂ X := FreeAlgebra.lift ℚ_[p] (fun j => ∑ k, S (M.e.symm j) k • M.ι k)
    have e0 : matrixActOnFamily S ((matrixActOnFamily S⁻¹ (τ ∘ δ ∘ M.e) ∘ M.e.symm) ∘ M.e) = τ ∘ δ ∘ M.e := by
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, matrixActOnFamily_mul, hi', matrixActOnFamily_one]
    refine ⟨matrixActOnFamily S⁻¹ (τ ∘ δ ∘ M.e) ∘ M.e.symm, hn S hS hs m δ _ d1 (congrFun e0), fun A _ _ Y a u ha hu => ?_⟩
    let θ : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] FreeAlgebra ℚ_[p] (Fin 1 ⊕ Fin 1) := FreeAlgebra.lift ℚ_[p] (FreeAlgebra.ι ℚ_[p] ∘ M.e.symm)
    have t0 : ∀ k, θ (FreeAlgebra.ι ℚ_[p] (M.e k)) = FreeAlgebra.ι ℚ_[p] k := fun k => by simp [θ]
    have t1 : (FreeAlgebra.lift ℚ_[p] (matrixActOnFamily S (Y ∘ M.e))).comp θ = (FreeAlgebra.lift ℚ_[p] Y).comp τ := by
      ext i; simp [θ, τ, matrixActOnFamily]
    have := c3_key (one_mem (symplecticGroup (Fin 1) ℚ_[p])) 0 (Pi.single (.inl 0) 1) (by simp) m2 (θ ∘ δ ∘ M.e) _ (matrixActOnFamily_one _).symm
      (fun i hi => ?_) ?_ (fun φ i => d4 (φ.comp θ) _) (matrixActOnFamily S (Y ∘ M.e)) a u (by rw [matrixActOnFamily_one, ha]) (by simp [matrixActOnFamily_one, hu, symplecticContract_eq_sum])
    · rw [matrixActOnFamily_one] at this
      funext i
      rw [← map_matrixActOnFamily, e0]
      refine (DFunLike.congr_fun t1 _).symm.trans ((congrFun this i).trans ?_)
      rcases i with i | i <;> simp [Subsingleton.elim i 0]
    · obtain rfl : i = .inl 0 := by
        rcases i with i | i
        · rw [Subsingleton.elim i 0]
        · exact absurd (by rw [Subsingleton.elim i 0]) hi
      have := congrArg θ d2
      rw [map_iterate_lie] at this
      rw [sum_tv_smul_eq_smul_symplecticContract]
      simpa [t0, symplecticContract_eq_sum, one_apply] using this
    · have := congrArg θ (hm _ δ d1)
      simpa only [mu, map_add, map_sum, map_sub, map_mul, map_zero, t0, Function.comp_apply] using this
  have inf : T.Infinite := n1 p X M
  have ev : ∀ m ∈ T, Even m := fun m h => h.1
  clear_value T
  clear hn he hm hT
  refine ⟨T \ Set.Iic 2, inf.diff (Set.finite_Iic 2), fun m h => ev m h.1,
    fun n _ _ i Y ⟨hC, hY, hG⟩ => ⟨fun Z h => hC Z fun k => h _, fun ξ => ⟨fun h => ?_, fun hξ => ?_⟩⟩⟩
  · have ed : du Y ξ ∘ M.e = du (Y ∘ M.e) (ξ ∘ M.e) := rfl
    refine Exists.elim (hG 1 (ξ ∘ M.e) fun x u m hl _ => snd_form_sum_smul_eq_zero hη (by omega) _ (fun S hS hs => ?_) x u) fun Z ⟨s, hs⟩ => ?_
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
    · obtain ⟨δ, d1, d2⟩ := key S hS hs m hl.1
      rw [← ed]
      have q : ∀ w : Fin 1 ⊕ Fin 1 → ℚ_[p], (symplecticContract w (matrixActOnFamily S (FreeAlgebra.lift ℚ_[p] (du Y ξ) ∘ δ ∘ M.e)) * symplecticContract w (matrixActOnFamily S (du Y ξ ∘ M.e))).trace.snd = 0 := fun w => by
        obtain ⟨δ', d1', d2'⟩ := lin (S⁻¹ *ᵥ w)
        have := h _ _ _ _ d1 d1'
        rw [d2', mu_smul_eq_neg_symplecticContract_mul, ← symplecticContract_symplectic_invariant hS, ← symplecticContract_symplectic_invariant hS _ (du Y ξ ∘ M.e), mulVec_mulVec, mul_nonsing_inv _ (SymplecticGroup.symplectic_det hS), one_mulVec] at this
        simpa using this
      rw [d2 _ _ _ _ rfl rfl] at q
      have q1 := q fun _ => 1
      have q2 := q (Sum.elim (fun _ => 1) fun _ => -1)
      have q3 := congrArg TrivSqZeroExt.snd (trace_mul_eq_mul_trace_iterate_lie (matrixActOnFamily S (du Y ξ ∘ M.e) (.inl 0)) (matrixActOnFamily S (du Y ξ ∘ M.e) (.inr 0)) m (matrixActOnFamily S (du Y ξ ∘ M.e) (.inr 0)))
      rw [← nsmul_eq_mul, TrivSqZeroExt.snd_smul, nsmul_eq_mul] at q3
      simp only [symplecticContract_eq_sum, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, one_smul, neg_smul, sub_neg_eq_add, sub_mul, mul_sub, add_mul, mul_add,
        neg_mul, smul_mul_assoc, trace_sub, trace_add, trace_neg, trace_smul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_smul] at q1 q2
      simp only [Algebra.smul_def, map_inv₀, map_ofNat] at q1 q2
      have m2 : (2 - m : ℂ_[p]) ≠ 0 := by
        have : m ≠ 2 := fun e => hl.2 e.le
        exact sub_ne_zero.2 (by exact_mod_cast this.symm)
      refine mul_left_cancel₀ m2 ?_
      rw [fq]
      linear_combination q2 - q1 + q3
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
      simpa [Pi.single_apply, ite_smul, -Fintype.sum_sum_type] using this
    refine Exists.elim (hG (i + 1) ζ fun x u m hl _ => snd_form_sum_smul_eq_zero hη (by omega) _ (fun S hS hs => ?_) x u) fun Z ⟨s, hs⟩ => ?_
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
    · obtain ⟨δ, d1, d2⟩ := key S hS hs m hl.1
      have := hf _ (.inr ⟨m, by omega, δ, d1, rfl⟩)
      rw [Function.comp_assoc, ← mu_symplectic_invariant hS, d2 _ _ _ _ rfl rfl, mu, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr] at this
      have e1 : matrixActOnFamily S (du (Y ∘ M.e) ζ) = du (matrixActOnFamily S (Y ∘ M.e)) (matrixActOnFamily S ζ) := funext fun k => sum_smul_eq_dualNumberMatrixOfPair _ _ _
      rw [e1]
      refine (c3_der _ _ _ _ _ _ _).trans ?_
      rw [neg_smul, neg_mul, sub_neg_eq_add, smul_mul_assoc, trace_add, trace_smul, Algebra.smul_def, map_inv₀, map_ofNat] at this
      rw [(ev m hl.1).neg_one_pow]
      linear_combination 2 * this
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
