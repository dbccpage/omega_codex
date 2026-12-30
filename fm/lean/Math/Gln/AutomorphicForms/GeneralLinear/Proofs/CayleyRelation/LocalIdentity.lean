import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.LocalSmoothness

open NumberField Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyLocalIdentity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem ev_step (T : Set (Mx n 𝕜)) (a c : Fin n) (C : Mx n 𝕜 → ℂ) (h : ∀ x ∉ T, ∀ᶠ y in 𝓝 x, C y = 0) :
    ∀ x ∉ T, ∀ᶠ y in 𝓝 x, pM a c C y = 0 := by
  intro x hx
  filter_upwards [eventually_eventually_nhds.2 (h x hx)] with y hy
  have : fderiv ℝ C y = 0 := by
    have e : C =ᶠ[𝓝 y] fun _ => 0 := hy
    rw [e.fderiv_eq]; simp
  simp [pM, this]

theorem extendByZero_restrict_eq (C : Mx n 𝕜 → ℂ) (h : ∀ x, ¬ IsUnit (Matrix.of x) → C x = 0) :
    ex0 (fun y : GL (Fin n) 𝕜 => C y.val) = C := by
  funext x
  unfold ex0
  split_ifs with hx
  · show C (hx.unit : Matrix (Fin n) (Fin n) 𝕜) = C x
    rw [hx.unit_spec]; rfl
  · exact (h x hx).symm

theorem fold_eq (T : Set (Mx n 𝕜)) (hT : T ⊆ {x | IsUnit (Matrix.of x)}) (B : Mx n 𝕜 → ℂ)
    (hB : ∀ x ∉ T, ∀ᶠ y in 𝓝 x, B y = 0) (f : Fin n → Fin n) (l : List (Fin n)) :
    (∀ x ∉ T, ∀ᶠ y in 𝓝 x, l.foldr (fun c h => pM (f c) c h) B y = 0) ∧
    l.foldr (fun c h => pd (f c) c h) (fun y : GL (Fin n) 𝕜 => B y.val)
      = fun y => l.foldr (fun c h => pM (f c) c h) B y.val := by
  induction l with
  | nil => exact ⟨hB, rfl⟩
  | cons c l ih =>
    simp only [List.foldr_cons]
    refine ⟨ev_step T _ _ _ ih.1, ?_⟩
    rw [ih.2]
    funext g
    unfold pd
    rw [extendByZero_restrict_eq _ fun x hx => (ih.1 x fun hxT => hx (hT hxT)).self_of_nhds]
    rfl

theorem core (hS : DeterminantOperators.EmbeddingRingMapSection) (σ : k →+* ℂ) (hcc : ∀ t : 𝕜, sS σ (uS σ (cc t)) = cc t)
    (Y : GL (Fin n) (EE k)) (b : (Fin (n * n) → EE k) → ℂ) (hb : IsArchimedeanTestFunction₂ b)
    (hD : ∀ x : Mx n 𝕜, ∑ τ : Equiv.Perm (Fin n), (τ.sign : ℤ) * (List.finRange n).foldr (fun c h => pM (τ c) c h)
      (fun x : Mx n 𝕜 => b (aS σ Y.val x)) x = sS σ Y.val.det * Dsg σ b (aS σ Y.val x)) :
    TFl (fun x : Mx n 𝕜 => b (aS σ Y.val x)) ∧ ∀ h : GL (Fin n) 𝕜,
      MatrixDetOperator (fun x : Mx n 𝕜 => b (aS σ Y.val x)) h.val = sS σ Y.val.det * Dsg σ b (aS σ Y.val h.val) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Mx n 𝕜 => b (aS σ Y.val x)) := hb.1.comp (contDiff_aS hS σ Y.val)
  have hsub : tsupport (fun x : Mx n 𝕜 => b (aS σ Y.val x)) ⊆ aS σ Y.val ⁻¹' tsupport b :=
    tsupport_comp_subset_preimage b (contDiff_aS (𝕜 := 𝕜) hS σ Y.val).continuous
  have hU : tsupport (fun x : Mx n 𝕜 => b (aS σ Y.val x)) ⊆ {x | IsUnit (Matrix.of x)} :=
    fun x hx => unit_of hS σ hcc Y.val x (hb.2.2 (hsub hx))
  refine ⟨⟨⟨hsm.continuous, ?_, hU⟩, hsm⟩, fun h => ?_⟩
  · refine IsCompact.of_isClosed_subset (hb.2.1.image (ret_cont (𝕜 := 𝕜) hS σ (Y⁻¹).val)) (isClosed_tsupport _) ?_
    intro x hx
    exact ⟨_, hsub hx, ret_aS hS σ hcc Y.val (Y⁻¹).val (Units.inv_mul Y) x⟩
  · have hu : IsUnit (Matrix.of (h.val : Mx n 𝕜)) := h.isUnit
    have e1 : MatrixDetOperator (fun x : Mx n 𝕜 => b (aS σ Y.val x)) h.val
        = partialDerivDet (fun y : GL (Fin n) 𝕜 => b (aS σ Y.val y.val)) h := by
      unfold MatrixDetOperator ex0
      rw [dif_pos hu]
      congr 1
      exact Units.ext hu.unit_spec
    rw [e1, ← hD h.val]
    unfold partialDerivDet
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [(fold_eq _ hU (fun x : Mx n 𝕜 => b (aS σ Y.val x))
      (fun x hx => notMem_tsupport_iff_eventuallyEq.1 hx) τ (List.finRange n)).2]

theorem main : DeterminantOperators.EmbeddingRingMapSection → DeterminantOperators.PartialDerivativeSmoothCommute → CayleyRelation.CayleyOperatorChainRule → CayleyRelation.St_loc := by
  intro hS _ hD k _ _ n σ Y b hb
  have h := hD k n σ Y.val b hb.1
  refine ⟨fun hr => core hS σ (fun t => ?_) Y b hb (h.1 hr), fun hr => core hS σ (fun t => ?_) Y b hb (h.2 hr)⟩
  · rw [(hS k σ).2.2.2.2.2.1, if_pos hr]; simp [cc]
  · rw [(hS k σ).2.2.2.2.2.1, if_neg hr]

end GeneralLinearForms.Proofs₂.CayleyLocalIdentity
