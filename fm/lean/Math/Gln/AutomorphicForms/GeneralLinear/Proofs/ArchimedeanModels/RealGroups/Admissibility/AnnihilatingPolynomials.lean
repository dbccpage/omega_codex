import Mathlib

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityInducedModels

section alg
variable {A : Type} [AddCommGroup A] [Module ℂ A]

def W2 (TA : A →ₗ[ℂ] A) (W : Submodule ℂ A) : Submodule ℂ A := ⨅ m : ℕ, W.comap (TA ^ m)

lemma mem_stableCore_iff (TA : A →ₗ[ℂ] A) (W : Submodule ℂ A) (w : A) : w ∈ W2 TA W ↔ ∀ m : ℕ, (TA ^ m) w ∈ W := by
  simp [W2, Submodule.mem_iInf]

lemma apply_mem_stableCore (TA : A →ₗ[ℂ] A) (W : Submodule ℂ A) : ∀ w ∈ W2 TA W, TA w ∈ W2 TA W := by
  intro w hw
  rw [mem_stableCore_iff] at hw ⊢
  intro m
  have := hw (m + 1)
  rwa [pow_succ, Module.End.mul_apply] at this

theorem alg (TA : A →ₗ[ℂ] A) (W : Submodule ℂ A) [FiniteDimensional ℂ W] (hinj : ∀ w ∈ W, TA w = 0 → w = 0) :
    ∃ q : ℂ[X], q.eval 0 ≠ 0 ∧ ∀ w, (∀ m : ℕ, (TA ^ m) w ∈ W) → ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m • (TA ^ m) w = 0 := by
  have hle : W2 TA W ≤ W := fun w hw => by simpa using (mem_stableCore_iff TA W w).1 hw 0
  have : FiniteDimensional ℂ (W2 TA W) := Submodule.finiteDimensional_of_le hle
  set T2 : (W2 TA W) →ₗ[ℂ] (W2 TA W) := TA.restrict (apply_mem_stableCore TA W) with hT2
  have hp : ∀ (m : ℕ) (v : W2 TA W), ((T2 ^ m) v).val = (TA ^ m) v.val := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  refine ⟨minpoly ℂ T2, fun h0 => ?_, fun w hw => ?_⟩
  · have hr : (minpoly ℂ T2).IsRoot 0 := h0
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hr).exists_hasEigenvector
    have h1 : T2 v = 0 := by simpa using hv.apply_eq_smul
    have h2 : TA v.val = 0 := by
      have := congrArg Subtype.val h1
      simpa [hT2] using this
    exact hv.2 (Subtype.ext (hinj v.val (hle v.2) h2))
  · have hz := minpoly.aeval ℂ T2
    rw [aeval_eq_sum_range] at hz
    have := congrArg (fun f : (W2 TA W) →ₗ[ℂ] (W2 TA W) => (f ⟨w, (mem_stableCore_iff TA W w).2 hw⟩).val) hz
    simpa [LinearMap.sum_apply, hp] using this

end alg

section sep
variable {Y : Type}

def VanishingOnFinset (W : Submodule ℂ (Y → ℂ)) (s : Finset Y) : Submodule ℂ (Y → ℂ) where
  carrier := {f | f ∈ W ∧ ∀ x ∈ s, f x = 0}
  add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c a ha => ⟨W.smul_mem c ha.1, fun x hx => by simp [ha.2 x hx]⟩

theorem sep (W : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ W] : ∃ s : Finset Y, ∀ f ∈ W, (∀ x ∈ s, f x = 0) → f = 0 := by
  have hfd : ∀ s, FiniteDimensional ℂ (VanishingOnFinset W s) := fun s => Submodule.finiteDimensional_of_le (fun f hf => hf.1)
  have key : ∀ (d : ℕ) (s : Finset Y), Module.finrank ℂ (VanishingOnFinset W s) ≤ d → ∃ s' : Finset Y, VanishingOnFinset W s' = ⊥ := by
    intro d
    induction d with
    | zero =>
      intro s hs
      have := hfd s
      exact ⟨s, Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hs)⟩
    | succ d ih =>
      intro s hs
      by_cases hb : VanishingOnFinset W s = ⊥
      · exact ⟨s, hb⟩
      obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
        by_contra h; push Not at h; exact hf0 (funext h)
      refine ih (insert x s) ?_
      have := hfd s
      have hlt : VanishingOnFinset W (insert x s) < VanishingOnFinset W s := by
        refine lt_of_le_of_ne (fun g hg => ⟨hg.1, fun y hy => hg.2 y (Finset.mem_insert_of_mem hy)⟩) fun he => ?_
        have : f ∈ VanishingOnFinset W (insert x s) := he ▸ hf
        exact hx (this.2 x (Finset.mem_insert_self x s))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  obtain ⟨s, hs⟩ := key _ ∅ le_rfl
  refine ⟨s, fun f hf h => ?_⟩
  have : f ∈ VanishingOnFinset W s := ⟨hf, h⟩
  rw [hs] at this
  simpa using this

theorem coef (W : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ W] : ∃ (s : Finset Y) (d : ℕ) (b : Fin d → Y → ℂ) (K : ℝ), 0 ≤ K ∧ (∀ a, b a ∈ W) ∧
    (∀ f ∈ W, (∀ x ∈ s, f x = 0) → f = 0) ∧
    ∀ f ∈ W, ∀ m : ℝ, 0 ≤ m → (∀ x ∈ s, ‖f x‖ ≤ m) → ∃ c : Fin d → ℂ, f = ∑ a, c a • b a ∧ ∑ a, ‖c a‖ ≤ K * m := by
  obtain ⟨s, hs⟩ := sep W
  set B := Module.finBasis ℂ W
  set J : W →ₗ[ℂ] (s → ℂ) := { toFun := fun w x => w.val x.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } with hJ
  have hJi : LinearMap.ker J = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext (hs w.val w.2 fun x hx => congrFun hw ⟨x, hx⟩)
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective J hJi
  set F : Fin (Module.finrank ℂ W) → ((s → ℂ) →L[ℂ] ℂ) := fun a => LinearMap.toContinuousLinearMap ((B.coord a).comp P) with hF
  refine ⟨s, _, fun a => (B a).val, ∑ a, ‖F a‖, by positivity, fun a => (B a).2, hs, fun f hf m hm hfm => ?_⟩
  refine ⟨fun a => B.repr ⟨f, hf⟩ a, ?_, ?_⟩
  · have := congrArg Subtype.val (B.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : B.repr ⟨f, hf⟩ a = F a (J ⟨f, hf⟩) := by
      have : P (J ⟨f, hf⟩) = ⟨f, hf⟩ := LinearMap.congr_fun hP _
      simp [hF, this]
    show ‖B.repr ⟨f, hf⟩ a‖ ≤ _
    rw [e]
    refine ((F a).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (pi_norm_le_iff_of_nonneg hm).2 fun x => hfm x.val x.2

end sep

end GeneralLinearForms.Proofs₂.AdmissibilityInducedModels
