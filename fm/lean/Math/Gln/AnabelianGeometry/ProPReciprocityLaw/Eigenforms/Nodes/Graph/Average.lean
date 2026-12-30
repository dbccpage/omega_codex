import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
open Finset

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {t : Character p P} {f : P → PadicAlgCl p}

theorem apply_conj_of_mem_layer {U : Subgroup P} (hf : f ∈ layer p U) {γ : P} (hγ : γ ∈ U) (y : P) :
    f (γ * y * γ⁻¹) = f y := by
  have mem : γ * y * γ⁻¹ ∈ U ↔ y ∈ U := by rw [mul_mem_cancel_right (inv_mem hγ), mul_mem_cancel_left hγ]
  by_cases hy : y ∈ U
  · have := hf.2.2 _ (mem.2 hy) γ hγ
    rw [inv_mul_cancel_right, hf.2.2 γ hγ y hy] at this
    linear_combination -this
  · rw [hf.2.1 y hy, hf.2.1 _ (mt mem.1 hy)]

theorem apply_commutator_mul (hf : f ∈ cohomology t) (γ x y : P) :
    f (γ * (x * y) * γ⁻¹ * (x * y)⁻¹) = f (γ * x * γ⁻¹ * x⁻¹) + t x * f (γ * y * γ⁻¹ * y⁻¹) := by
  rw [← hf.2, ← hf.1.2.2 _ (by simp) _ (by simp)]
  exact congrArg f (by group)

theorem apply_commutator_of_mem_ker (hf : f ∈ cohomology t) (γ : P) {y : P} (hy : t y = 1) :
    f (γ * y * γ⁻¹ * y⁻¹) = ((t γ).val - 1) * f y := by
  have := hf.1.2.2 (γ * y * γ⁻¹ * y⁻¹) (by simp) y hy
  rw [inv_mul_cancel_right, hf.2] at this
  linear_combination -this

variable [IsTopologicalGroup P]

theorem isLocallyConstant_of_isOpen_ker {C : Type} [Group C] {φ : P →* C} (h : IsOpen (φ.ker : Set P)) :
    IsLocallyConstant φ :=
  have := QuotientGroup.discreteTopology h
  (IsLocallyConstant.of_discrete (QuotientGroup.kerLift φ)).comp_continuous QuotientGroup.continuous_mk

theorem exists_mem_layer {U : Subgroup P} (hU : IsOpen (U : Set P)) (ψ : U →* Multiplicative (PadicAlgCl p))
    (hψ : Continuous ψ) : ∃ f ∈ layer p U, ∀ y : U, f y = (ψ y).toAdd := by
  let f : P → PadicAlgCl p := Function.extend Subtype.val (fun y : U => (ψ y).toAdd) 0
  have inside (y : U) : f y = (ψ y).toAdd := Subtype.val_injective.extend_apply _ _ _
  have outside (y) (hy : y ∉ U) : f y = 0 := Function.extend_apply' _ _ _ fun ⟨z, eq⟩ => hy (eq ▸ z.2)
  refine ⟨f, ⟨continuous_iff_continuousAt.2 fun y => ?_, outside, fun x hx y hy => ?_⟩, inside⟩
  · by_cases hy : y ∈ U
    · exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, hy⟩)).1
        ((continuous_toAdd.comp hψ).congr fun y => (inside y).symm).continuousAt
    · exact (continuousOn_const.congr outside).continuousAt ((U.isClosed_of_isOpen hU).isOpen_compl.mem_nhds hy)
  · rw [inside ⟨x, hx⟩, inside ⟨y, hy⟩, ← toAdd_mul, ← map_mul]
    exact inside (⟨x, hx⟩ * ⟨y, hy⟩)

theorem exists_average [CompactSpace P] (ht : IsOpen (t.ker : Set P)) (hf : f ∈ layer p t.ker) (A : Set P) (one : 1 ∈ A)
    (inside : ∀ a ∈ A, ∀ y ∈ A, f (a * y * a⁻¹) = t a * f y)
    (outside : ∀ γ, (∀ a ∈ A, t γ ≠ t a) → ∀ y ∈ A, f (γ * y * γ⁻¹) = 0) :
    ∃ g ∈ cohomology t, (∀ y ∈ A, g y = f y) ∧ ∀ y, (∀ γ, f (γ * y * γ⁻¹) = 0) → g y = 0 := by
  classical
  have : Finite t.range := (isLocallyConstant_of_isOpen_ker ht).range_finite
  have := Fintype.ofFinite t.range
  choose s hs using fun c : t.range => c.2
  let term (γ y : P) := (t γ).val⁻¹ * f (γ * y * γ⁻¹)
  have congr {γ δ} (eq : t γ = t δ) (y) : term γ y = term δ y := by
    simp only [term, eq, ← apply_conj_of_mem_layer hf (γ := γ * δ⁻¹) (by simp [eq]) (δ * y * δ⁻¹)]
    simp [mul_assoc]
  have mem (γ) : term γ ∈ layer p t.ker := Submodule.smul_mem _ (t γ).val⁻¹ (x := fun y => f (γ * y * γ⁻¹))
    ⟨hf.1.comp (IsTopologicalGroup.continuous_conj γ), fun y hy => hf.2.1 _ (by simpa using hy), fun x hx y hy =>
      (congrArg f conj_mul.symm).trans (hf.2.2 _ (by simpa using hx) _ (by simpa using hy))⟩
  have eigen : ∑ c, term (s c) ∈ cohomology t := by
    refine ⟨sum_mem fun c _ => mem _, fun γ y => ?_⟩
    rw [Finset.sum_apply, Finset.sum_apply, mul_sum]
    refine Fintype.sum_equiv (.mulRight (t.rangeRestrict γ)) _ _ fun c => ?_
    rw [congr (δ := s c * γ) (by simp [hs]) y]
    simp [term, mul_assoc]
  let S : Finset t.range := {c | ∃ a ∈ A, t (s c) = t a}
  have card : (S.card : PadicAlgCl p) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨1, mem_filter.2 ⟨mem_univ _, 1, one, by simp [hs]⟩⟩)
  refine ⟨_, Submodule.smul_mem _ (S.card : PadicAlgCl p)⁻¹ eigen, fun y hy => ?_, fun y hy => by simp [term, hy]⟩
  rw [Pi.smul_apply, inv_smul_eq_iff₀ card, Finset.sum_apply, Nat.cast_smul_eq_nsmul, ← sum_const, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with h
  · obtain ⟨a, ha, eq⟩ := h
    rw [congr eq]
    simp [term, inside a ha y hy]
  · exact mul_eq_zero_of_right _ (outside _ (fun a ha eq => h ⟨a, ha, eq⟩) y hy)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
