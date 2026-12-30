import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.LogarithmicDifferential
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Function
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGalois.RayForm
set_option linter.unusedSectionVars false

section core
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem dotProduct_mulVec_sum_smul (Q : Matrix X.δ X.δ ℂ) (v' : X.δ → ℂ) {T : Type} [Fintype T] (c : T → ℝ) (w : T → X.δ → ℂ) :
    v' ⬝ᵥ Q *ᵥ (∑ k, c k • w k) = ∑ k, (c k : ℂ) * (v' ⬝ᵥ Q *ᵥ w k) := by
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, Complex.real_smul]

theorem map_update_sum_smul (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (g : Fin X.q → X.H) (j : Fin X.q) {T : Type} [Fintype T]
    (c : T → ℝ) (f : T → X.H) : β (update g j (∑ k, c k • f k)) = ∑ k, c k • β (update g j (f k)) := by
  have hl : ∀ v : X.H, β (update g j v) = (β.toContinuousMultilinearMap.toMultilinearMap.toLinearMap g j) v :=
    fun v => rfl
  rw [hl, map_sum]
  simp only [map_smul]
  rfl

theorem core (η : X.ValuedDifferentialForm X.q) (hη : X.Closed false η) {x' : X.H} (hx' : x' ∈ X.cone) (a' : FiniteAdelicGeneralLinear₂ K N) (x y : X.H)
    (l : GL (Fin N) K) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (e' : Fin X.q → X.H) (v' : X.δ → ℂ) :
    ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog x' (fb X (τ (.inl ()))) *
        (DifferentialDeterminant X x y l b e' x' (fun u => fb X (τ (.inr (.inl u)))) * PairedFormValue X η x' a' x y l v' (fun j => fb X (τ (.inr (.inr j))))) =
    ((Equiv.Perm.sign (cQ b X.b₀) : ℤ) : ℂ) * kk X * ((((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((Matrix.of fun i j => dd X x y l (CombinedFrameVectors X e' (σ (.inl i))) j).det *
          PairedFormValue X η x' a' x y l v' (fun j => (CombinedFrameVectors X e' (σ (.inr j))).2))) := by
  set ρr : (Unit ⊕ Fin X.q' ⊕ Fin X.q) → ℝ := fun k => x' (X.b₀ k).1 (X.b₀ k).2.1 (X.b₀ k).2.2 with hρr
  have hexp : x' = ∑ k, ρr k • fb X k := expand X x'
  have hα : X.dlog x' x' = ∑ k, (ρr k : ℂ) * X.dlog x' (fb X k) := by
    calc X.dlog x' x' = dlogLinear X x' (∑ k, ρr k • fb X k) := by rw [← hexp]; rfl
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, Complex.real_smul]; rfl
  have hB0 : ∀ yU, DifferentialDeterminant X x y l b e' x' yU = ∑ k, (ρr k : ℂ) * DifferentialDeterminant X x y l b e' (fb X k) yU := by
    intro yU
    conv_lhs => rw [hexp]
    exact Bk_sum_smul_radial X x y l b e' yU _ ρr (fb X)
  have hBu : ∀ y₀ yU u, DifferentialDeterminant X x y l b e' y₀ (update yU u x') =
      ∑ k, (ρr k : ℂ) * DifferentialDeterminant X x y l b e' y₀ (update yU u (fb X k)) := by
    intro y₀ yU u
    conv_lhs => rw [hexp]
    exact Bk_update_sum_smul X x y l b e' y₀ yU u _ ρr (fb X)
  have hE : ∀ g j, ∑ k, (ρr k : ℂ) * PairedFormValue X η x' a' x y l v' (update g j (fb X k)) = 0 := by
    intro g j
    have h1 : PairedFormValue X η x' a' x y l v' (update g j x') = 0 := by
      unfold PairedFormValue
      rw [hη.basic x' hx' a' _ j (update_self _ _ _), Matrix.mulVec_zero, dotProduct_zero]
    rw [← h1]
    unfold PairedFormValue
    have h2 : update g j x' = update g j (∑ k, ρr k • fb X k) := by rw [← hexp]
    rw [h2, map_update_sum_smul X (η x' a') g j ρr (fb X), dotProduct_mulVec_sum_smul]
  have hsw : ∀ y₀ y₁ yU u, DifferentialDeterminant X x y l b e' y₀ (update yU u y₁) = -DifferentialDeterminant X x y l b e' y₁ (update yU u y₀) :=
    fun y₀ y₁ yU u => Bk_swap_eq_neg X x y l b e' y₀ y₁ yU u
  have hEu := euler (X.dlog x') (DifferentialDeterminant X x y l b e') (PairedFormValue X η x' a' x y l v') (fb X) (fun k => (ρr k : ℂ)) x'
    hα hB0 hBu hE hsw
  have hDet : ∀ (g : X.ι → X.H × X.H) (p : Equiv.Perm X.ι),
      (Matrix.of fun i j => dd X x y l (g (p i)) j).det = ((Equiv.Perm.sign p : ℤ) : ℂ) *
        (Matrix.of fun i j => dd X x y l (g i) j).det := by
    intro g p
    have := Matrix.det_permute p (Matrix.of fun i j => dd X x y l (g i) j)
    rw [← this]; rfl
  have hEF : ∀ g : Fin X.q → X.ι ⊕ Fin X.q, (∃ j j', g j = .inr j') →
      PairedFormValue X η x' a' x y l v' (fun j => (CombinedFrameVectors X e' (g j)).2) = 0 := by
    rintro g ⟨j, j', hj⟩
    unfold PairedFormValue
    rw [(η x' a').map_coord_zero j (by simp only [hj]; rfl), Matrix.mulVec_zero, dotProduct_zero]
  have hSh := shuffle2 b X.b₀ (CombinedFrameVectors X e') (fun g => (Matrix.of fun i j => dd X x y l (g i) j).det)
    (fun g => PairedFormValue X η x' a' x y l v' (fun j => (g j).2)) hDet hEF
  have hev : ∀ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q),
      (Matrix.of fun i j => dd X x y l (CombinedFrameVectors X e' (cQ b X.b₀ (hT b τ (.inl i)))) j).det *
        PairedFormValue X η x' a' x y l v' (fun j => (CombinedFrameVectors X e' (cQ b X.b₀ (hT b τ (.inr j)))).2) =
      M3 (DifferentialDeterminant X x y l b e') (PairedFormValue X η x' a' x y l v') (fun t => fb X (τ t)) := by
    intro τ
    have hrow : (fun i => CombinedFrameVectors X e' (cQ b X.b₀ (hT b τ (.inl i)))) =
        fun i => wS X e' (fb X (τ (.inl ()))) (fun u => fb X (τ (.inr (.inl u)))) (b i) := by
      funext i
      rcases hb : b i with j | u | u₀
      · have e1 : (Sum.inl i : X.ι ⊕ Fin X.q) = D0 b (.inr j) := by rw [D0_e, ← hb, Equiv.symm_apply_apply]
        rw [e1, hT_e, cQ_D0_inr]; rfl
      · have e1 : (Sum.inl i : X.ι ⊕ Fin X.q) = D0 b (.inl (.inr (.inl u))) := by
          rw [D0_u, ← hb, Equiv.symm_apply_apply]
        rw [e1, hT_pos, cQ_D0_inl]; rfl
      · have e1 : (Sum.inl i : X.ι ⊕ Fin X.q) = D0 b (.inl (.inl u₀)) := by
          rw [D0_r, ← hb, Equiv.symm_apply_apply]
        rw [e1, hT_pos, cQ_D0_inl]; cases u₀; rfl
    have hcol : (fun j => (CombinedFrameVectors X e' (cQ b X.b₀ (hT b τ (.inr j)))).2) = fun j => fb X (τ (.inr (.inr j))) := by
      funext j
      rw [← D0_q b j, hT_pos, cQ_D0_inl]; rfl
    unfold M3 DifferentialDeterminant
    rw [hcol]
    congr 2
    ext i j
    simp only [Matrix.of_apply]
    rw [show CombinedFrameVectors X e' (cQ b X.b₀ (hT b τ (.inl i))) = wS X e' (fb X (τ (.inl ()))) (fun u => fb X (τ (.inr (.inl u)))) (b i)
      from congrFun hrow i]
  simp only [hev] at hSh
  rw [dlog_self X hx'] at hEu
  set A := ∑ σ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    Tm (X.dlog x') (DifferentialDeterminant X x y l b e') (PairedFormValue X η x' a' x y l v') (fb X) x' σ with hA
  set C := SR (DifferentialDeterminant X x y l b e') (PairedFormValue X η x' a' x y l v') (fb X) with hC
  set Bs := ∑ σ : Equiv.Perm (X.ι ⊕ Fin X.q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((Matrix.of fun i j => dd X x y l (CombinedFrameVectors X e' (σ (.inl i))) j).det *
          PairedFormValue X η x' a' x y l v' (fun j => (CombinedFrameVectors X e' (σ (.inr j))).2)) with hBs
  have hL : ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * X.dlog x' (fb X (τ (.inl ()))) *
        (DifferentialDeterminant X x y l b e' x' (fun u => fb X (τ (.inr (.inl u)))) * PairedFormValue X η x' a' x y l v' (fun j => fb X (τ (.inr (.inr j))))) = A := by
    rw [hA]; refine Finset.sum_congr rfl fun τ _ => ?_; unfold Tm; ring
  have hSR : ∑ τ : Equiv.Perm (Unit ⊕ Fin X.q' ⊕ Fin X.q), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      M3 (DifferentialDeterminant X x y l b e') (PairedFormValue X η x' a' x y l v') (fun t => fb X (τ t)) = C := rfl
  rw [hSR] at hSh
  rw [hL]
  rw [Fintype.card_fin] at hEu hSh
  have hq : ((X.q' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hf1 : ((X.q'.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hf2 : ((X.q.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hf3 : (((Fintype.card X.ι).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hA' : A = kk X * C / ((X.q' + 1 : ℕ) : ℂ) := by
    rw [eq_div_iff hq]; linear_combination hEu
  have hB' : ((Equiv.Perm.sign (cQ b X.b₀) : ℤ) : ℂ) * Bs =
      ((Fintype.card X.ι).factorial : ℂ) * C / (((X.q' + 1).factorial : ℕ) : ℂ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]; linear_combination hSh
  rw [show ((Equiv.Perm.sign (cQ b X.b₀) : ℤ) : ℂ) * kk X *
      ((((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ * Bs) =
      kk X * (((Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
        (((Equiv.Perm.sign (cQ b X.b₀) : ℤ) : ℂ) * Bs) by ring, hB', hA', Nat.factorial_succ]
  push_cast
  field_simp

end core
end ArtinGaloisProofs.RayFormEdgeVectors
