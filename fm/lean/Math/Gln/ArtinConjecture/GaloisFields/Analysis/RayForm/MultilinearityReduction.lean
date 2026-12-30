import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.Equivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false

def RayLinAt {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (φ : Setup.Test (K := K) (N := N)) (z' : X.SimplexChains X.q) (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) : Prop :=
      (∀ (u : Fin X.q' → X.H) (j : Fin X.q') (p p' : X.H) v, rayForm₂ X b φ z' x' a' (Function.update u j (p + p')) v =
        rayForm₂ X b φ z' x' a' (Function.update u j p) v + rayForm₂ X b φ z' x' a' (Function.update u j p') v) ∧
      (∀ (u : Fin X.q' → X.H) (j : Fin X.q') (c : ℝ) (p : X.H) v,
        rayForm₂ X b φ z' x' a' (Function.update u j (c • p)) v = c * rayForm₂ X b φ z' x' a' (Function.update u j p) v) ∧
      (∀ (u : Fin X.q' → X.H) (j k : Fin X.q'), j ≠ k → u j = u k → ∀ v, rayForm₂ X b φ z' x' a' u v = 0) ∧
      (∀ u (v w : X.δ → ℂ), rayForm₂ X b φ z' x' a' u (v + w) = rayForm₂ X b φ z' x' a' u v + rayForm₂ X b φ z' x' a' u w) ∧
      (∀ u (c : ℂ) (v : X.δ → ℂ), rayForm₂ X b φ z' x' a' u (c • v) = c * rayForm₂ X b φ z' x' a' u v)

def RayLin : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b φ (z' : X.SimplexChains X.q), X.IsTest φ → X.Cycle true z' →
    ∀ x' ∈ X.cone, ∀ a', RayLinAt X b φ z' x' a'

def RayFormSmoothOnCone : Prop := DifferentialFormLemmas → T1a → ThetaDecayAtZero → T2 → PullbackHasSum →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b φ (z' : X.SimplexChains X.q), X.IsTest φ → X.Cycle true z' →
    ∀ a' u v, ContDiffOn ℝ ∞ (fun x' => rayForm₂ X b φ z' x' a' u v) X.cone

section fd
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma multilinearMap_continuous {n : ℕ} (f : MultilinearMap ℝ (fun _ : Fin n => E) F) : Continuous f := by
  set bE := Module.finBasis ℝ E
  have e : ∀ m : Fin n → E, f m = ∑ k : Fin n → Fin (Module.finrank ℝ E),
      (∏ i, bE.repr (m i) (k i)) • f (fun i => bE (k i)) := by
    intro m
    conv_lhs => rw [show m = fun i => ∑ j, bE.repr (m i) j • bE j from funext fun i => (bE.sum_repr (m i)).symm]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MultilinearMap.map_smul_univ]
  rw [show (f : (Fin n → E) → F) = fun m => ∑ k : Fin n → Fin (Module.finrank ℝ E),
      (∏ i, bE.repr (m i) (k i)) • f (fun i => bE (k i)) from funext e]
  refine continuous_finsetSum _ fun k _ => (continuous_finsetProd _ fun i _ => ?_).smul continuous_const
  exact ((bE.coord (k i)).continuous_of_finiteDimensional).comp (continuous_apply i)

end fd

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def altOf (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (z' : X.SimplexChains X.q) (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) (h : RayLinAt X b φ z' x' a') : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ) :=
  let ML : MultilinearMap ℝ (fun _ : Fin X.q' => X.H) (X.δ → ℂ) :=
    { toFun := fun u s => rayForm₂ X b φ z' x' a' u (Pi.single s 1)
      map_update_add' := fun {inst} u j p p' => by
        have e := Subsingleton.elim inst (instDecidableEqFin X.q'); subst e
        funext s
        exact h.1 u j p p' _
      map_update_smul' := fun {inst} u j c p => by
        have e := Subsingleton.elim inst (instDecidableEqFin X.q'); subst e
        funext s
        rw [h.2.1 u j c p _]
        simp [Complex.real_smul] }
  { toContinuousMultilinearMap := ⟨ML, multilinearMap_continuous ML⟩
    map_eq_zero_of_eq' := fun u j k hjk hne => by
      funext s
      exact h.2.2.1 u j k hne hjk _ }

lemma altOf_apply (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (z' : X.SimplexChains X.q) (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) (h : RayLinAt X b φ z' x' a') (u : Fin X.q' → X.H) :
    altOf X b φ z' x' a' h u = fun s => rayForm₂ X b φ z' x' a' u (Pi.single s 1) := rfl

lemma altOf_dot (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (φ : Setup.Test (K := K) (N := N))
    (z' : X.SimplexChains X.q) (x' : X.H) (a' : FiniteAdelicGeneralLinear₂ K N) (h : RayLinAt X b φ z' x' a') (u : Fin X.q' → X.H) (v : X.δ → ℂ) :
    altOf X b φ z' x' a' h u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v := by
  let L : (X.δ → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := rayForm₂ X b φ z' x' a' u
      map_add' := h.2.2.2.1 u
      map_smul' := fun c v => by rw [h.2.2.2.2 u c v]; rfl }
  have hL := LinearMap.pi_apply_eq_sum_univ L v
  change _ = L v
  rw [hL, altOf_apply, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (fun j => if s = j then (1 : ℂ) else 0) = Pi.single s 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [e, smul_eq_mul, mul_comm]
  rfl

def evL (X : Setup K N) :
    (X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) →ₗ[ℝ] ((Fin X.q' → Fin (Module.finrank ℝ X.H)) → X.δ → ℂ) where
  toFun f k := f (fun i => Module.finBasis ℝ X.H (k i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ker_evL_eq_bot (X : Setup K N) : LinearMap.ker (evL X) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun f hf => ?_
  have h : f.toContinuousMultilinearMap.toMultilinearMap = 0 :=
    Module.Basis.ext_multilinear (fun _ => Module.finBasis ℝ X.H) fun k => by
      have := congrFun hf k
      simpa [evL] using this
  refine ContinuousAlternatingMap.ext fun u => ?_
  have := congrArg (fun F : MultilinearMap ℝ (fun _ : Fin X.q' => X.H) (X.δ → ℂ) => F u) h
  simpa using this

theorem rayFormIsSmoothForm_of (hL : RayLin) (hS : RayFormSmoothOnCone) : RayFormIsSmoothForm := by
  intro hT h1a h1b h2 hP K _ _ N X b φ z' hφ hz'
  have hl := hL h1a h1b h2 hP K N X b φ z' hφ hz'
  let β : X.ValuedDifferentialForm X.q' := fun x' a' => if hx : x' ∈ X.cone then altOf X b φ z' x' a' (hl x' hx a') else 0
  refine ⟨β, fun a' => ?_, fun x' hx a' u v => ?_⟩
  · obtain ⟨g, hg⟩ := (evL X).exists_leftInverse_of_injective (ker_evL_eq_bot X)
    let gc := LinearMap.toContinuousLinearMap g
    have hc : ContDiffOn ℝ ∞ (fun x' => fun (k : Fin X.q' → Fin (Module.finrank ℝ X.H)) (s : X.δ) =>
        rayForm₂ X b φ z' x' a' (fun i => Module.finBasis ℝ X.H (k i)) (Pi.single s 1)) X.cone :=
      contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun s => hS hT h1a h1b h2 hP K N X b φ z' hφ hz' a' _ _
    refine (gc.contDiff.comp_contDiffOn hc).congr fun x' hx => ?_
    have e : β x' a' = g (evL X (β x' a')) := (LinearMap.congr_fun hg (β x' a')).symm
    rw [e]
    simp only [Function.comp_apply, gc, LinearMap.coe_toContinuousLinearMap']
    congr 1
    funext k s
    simp only [evL, LinearMap.coe_mk, AddHom.coe_mk, β, dif_pos hx, altOf_apply]
  · simp only [β, dif_pos hx]
    exact altOf_dot X b φ z' x' a' _ u v

end ArtinGalois.RayForm
