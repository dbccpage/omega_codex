import Mathlib
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
namespace ArtinAllFieldsLemmas.LeviRepDerivativeSlots

theorem burnside_adjoin_eq_top {d : ℕ} [NeZero d] (S : Set (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ U : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S, ∀ u ∈ U, M *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤) :
    Algebra.adjoin ℂ S = ⊤ := by
  let e := (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] _)
  set A := (Algebra.adjoin ℂ S).map e.toAlgHom with hA
  have : IsScalarTower ℂ A (Fin d → ℂ) := ⟨fun c a x => rfl⟩
  have : IsSimpleModule A (Fin d → ℂ) :=
    { eq_bot_or_eq_top := fun W => by
        rcases h (W.restrictScalars ℂ) (fun M hM u hu => by
          have := W.smul_mem (⟨e M, M, Algebra.subset_adjoin hM, rfl⟩ : A) hu
          exact this) with h1 | h1
        · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ..).1 h1)
        · exact Or.inr ((Submodule.restrictScalars_eq_top_iff ..).1 h1) }
  refine Algebra.eq_top_iff.2 fun M => ?_
  let g : Module.End (Module.End A (Fin d → ℂ)) (Fin d → ℂ) :=
    { toFun := fun x => M *ᵥ x
      map_add' := Matrix.mulVec_add M
      map_smul' := fun φ x => by
        obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := A) (V := Fin d → ℂ) ℂ).2 φ
        simp [Matrix.mulVec_smul] }
  obtain ⟨r, hr⟩ := jacobson_density (R := A) (M := Fin d → ℂ) g (Finset.univ.image fun i => Pi.single i (1 : ℂ))
  obtain ⟨N, hN, hNr⟩ := r.2
  suffices M = N from this ▸ hN
  apply Matrix.ext_of_mulVec_single
  intro i
  have h1 := hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h2 : r • (Pi.single i (1 : ℂ) : Fin d → ℂ) = N *ᵥ Pi.single i 1 := by
    show (r : Module.End ℂ (Fin d → ℂ)) (Pi.single i 1) = _
    rw [← hNr]; rfl
  exact h1.trans h2

variable {J : Type} [Fintype J] {D : J → ℕ} {δ : Type} [Fintype δ] (e : δ ≃ ∀ j, Fin (D j))

def om (j : J) (M : Matrix (Fin (D j)) (Fin (D j)) ℂ) : Matrix δ δ ℂ :=
  Matrix.of fun p q => M (e p j) (e q j) * if ∀ i, i ≠ j → e p i = e q i then 1 else 0

theorem slotOperator_mulVec_apply (j : J) (M : Matrix (Fin (D j)) (Fin (D j)) ℂ) (f : δ → ℂ) (p : δ) :
    (om e j M *ᵥ f) p = ∑ a, M (e p j) a * f (e.symm (Function.update (e p) j a)) := by
  symm
  refine Fintype.sum_of_injective (fun a => e.symm (Function.update (e p) j a))
    (e.symm.injective.comp (Function.update_injective _ _)) _ _ (fun q hq => ?_) fun a => ?_
  · simp only [om, Matrix.of_apply]
    rw [if_neg, mul_zero, zero_mul]
    exact fun hh => hq ⟨e q j, e.eq_symm_apply.2 (Function.eq_update_iff.2 ⟨rfl, fun i hi => (hh i hi).symm⟩) |>.symm⟩
  · simp only [om, Matrix.of_apply, Equiv.apply_symm_apply]
    rw [if_pos fun i hi => (Function.update_of_ne hi _ _).symm, Function.update_self, mul_one]

theorem slotOperator_mul_mulVec (j : J) (M M' : Matrix (Fin (D j)) (Fin (D j)) ℂ) (f : δ → ℂ) :
    om e j (M * M') *ᵥ f = om e j M *ᵥ (om e j M' *ᵥ f) := by
  ext p
  simp only [slotOperator_mulVec_apply, Matrix.mul_apply, Equiv.apply_symm_apply, Function.update_self, Function.update_idem,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem slotOperator_algebraMap_mulVec (j : J) (c : ℂ) (f : δ → ℂ) :
    om e j (algebraMap ℂ (Matrix (Fin (D j)) (Fin (D j)) ℂ) c) *ᵥ f = c • f := by
  ext p
  simp [slotOperator_mulVec_apply, Matrix.algebraMap_matrix_apply, Function.update_eq_self]

theorem slotOperator_add_mulVec (j : J) (M M' : Matrix (Fin (D j)) (Fin (D j)) ℂ) (f : δ → ℂ) :
    om e j (M + M') *ᵥ f = om e j M *ᵥ f + om e j M' *ᵥ f := by
  ext p
  simp [slotOperator_mulVec_apply, add_mul, Finset.sum_add_distrib]

theorem slotOperator_single_mulVec (j : J) (b a : Fin (D j)) (f : δ → ℂ) (p : δ) :
    (om e j (Matrix.single b a 1) *ᵥ f) p =
      if e p j = b then f (e.symm (Function.update (e p) j a)) else 0 := by
  rw [slotOperator_mulVec_apply, Finset.sum_eq_single a (fun x _ hx => by simp [Matrix.single, Ne.symm hx]) (by simp)]
  by_cases hb : e p j = b <;> simp [Matrix.single, hb, Ne.symm]

def keep (j : J) (U : Submodule ℂ (δ → ℂ)) : Subalgebra ℂ (Matrix (Fin (D j)) (Fin (D j)) ℂ) where
  carrier := {M | ∀ u ∈ U, om e j M *ᵥ u ∈ U}
  mul_mem' {M M'} h h' u hu := by rw [slotOperator_mul_mulVec]; exact h _ (h' u hu)
  add_mem' {M M'} h h' u hu := by rw [slotOperator_add_mulVec]; exact U.add_mem (h u hu) (h' u hu)
  algebraMap_mem' c u hu := by rw [slotOperator_algebraMap_mulVec]; exact U.smul_mem c hu

theorem irr (S : ∀ j, Set (Matrix (Fin (D j)) (Fin (D j)) ℂ))
    (hS : ∀ j, ∀ U : Submodule ℂ (Fin (D j) → ℂ), (∀ M ∈ S j, ∀ u ∈ U, M *ᵥ u ∈ U) → U = ⊥ ∨ U = ⊤)
    (U : Submodule ℂ (δ → ℂ)) (hU : ∀ j, ∀ M ∈ S j, ∀ u ∈ U, om e j M *ᵥ u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  rw [or_iff_not_imp_left]
  intro h0
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff U).1 h0
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hf0
  have all : ∀ j M, ∀ u ∈ U, om e j M *ᵥ u ∈ U := fun j M => by
    have : NeZero (D j) := NeZero.of_pos (Fin.pos (e p₀ j))
    have h1 : Algebra.adjoin ℂ (S j) ≤ keep e j U := Algebra.adjoin_le (hU j)
    rw [burnside_adjoin_eq_top (S j) (hS j)] at h1
    exact h1 Algebra.mem_top
  have proj : ∀ s : Finset J, (fun p => if ∀ j ∈ s, e p j = e p₀ j then f p else 0) ∈ U := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using hf
    | insert j s hj ih =>
      convert all j (Matrix.single (e p₀ j) (e p₀ j) 1) _ ih using 1
      ext p
      rw [slotOperator_single_mulVec]
      by_cases hp : e p j = e p₀ j
      · have hp' : Function.update (e p) j (e p₀ j) = e p := by rw [← hp, Function.update_eq_self]
        simp [hp, hp']
      · simp [hp]
  have one : Pi.single p₀ (1 : ℂ) ∈ U := by
    have := U.smul_mem (f p₀)⁻¹ (proj Finset.univ)
    convert this using 1
    ext p
    by_cases hp : p = p₀
    · subst hp; simp [inv_mul_cancel₀ (show f p ≠ 0 from hp₀)]
    · have : ¬ ∀ j, e p j = e p₀ j := fun hh => hp (e.injective (funext hh))
      simp [hp, this]
  have move : ∀ (q : δ) (s : Finset J), Pi.single (e.symm (s.piecewise (e q) (e p₀))) (1 : ℂ) ∈ U := by
    intro q s
    induction s using Finset.induction with
    | empty => simpa using one
    | insert j s hj ih =>
      convert all j (Matrix.single (e q j) (e p₀ j) 1) _ ih using 1
      ext p
      rw [slotOperator_single_mulVec, Finset.piecewise_insert]
      simp only [Pi.single_apply, Equiv.eq_symm_apply, Equiv.apply_symm_apply]
      simp only [Function.eq_update_iff, Function.update_eq_iff]
      by_cases hp : e p j = e q j <;> simp [hp, hj]
  refine eq_top_iff.2 fun g _ => ?_
  rw [pi_eq_sum_univ' g]
  refine U.sum_mem fun q _ => ?_
  have := U.smul_mem (g q) (move q Finset.univ)
  simpa using this

theorem slotOperator_mulVec_prod (v : ∀ j, Fin (D j) → ℂ) (j : J) (M : Matrix (Fin (D j)) (Fin (D j)) ℂ) (c : ℂ)
    (h : M *ᵥ v j = c • v j) :
    om e j M *ᵥ (fun p => ∏ i, v i (e p i)) = c • fun p => ∏ i, v i (e p i) := by
  ext p
  have h' : ∑ a, M (e p j) a * v j a = c * v j (e p j) := by simpa [Matrix.mulVec, dotProduct] using congrFun h (e p j)
  have h2 : ∀ a, (∏ i, v i (Function.update (e p) j a i)) = v j a * ∏ i ∈ Finset.univ.erase j, v i (e p i) := fun a => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [slotOperator_mulVec_apply, Equiv.apply_symm_apply, h2, ← mul_assoc, ← Finset.sum_mul, h', Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, Finset.mul_prod_erase _ (fun i => v i (e p i)) (Finset.mem_univ j)]

omit [Fintype δ] in
theorem prod_ne (v : ∀ j, Fin (D j) → ℂ) (h : ∀ j, v j ≠ 0) : (fun p => ∏ i, v i (e p i)) ≠ 0 := by
  choose a ha using fun j => Function.ne_iff.1 (h j)
  refine Function.ne_iff.2 ⟨e.symm a, ?_⟩
  simpa [Finset.prod_eq_zero_iff] using ha

end ArtinAllFieldsLemmas.LeviRepDerivativeSlots
