import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.GenericDimension

noncomputable section

open Classical

namespace PadicSections.G.CartierImageStabilization

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DoubleCartierSemilinear PadicSections.G.CartierIterateStablePart

theorem stab {Ω M : Type} [Field Ω] [AddCommGroup M] [Module Ω M] (A : Submodule Ω M)
    [FiniteDimensional Ω A] (S : ℕ → Submodule Ω M) (hS : ∀ e, S (e + 1) ≤ S e) (hA : ∀ e, S e ≤ A) :
    ∃ E, ∀ e ≥ E, S e = S E := by
  have hanti : Antitone S := antitone_nat_of_succ_le hS
  have hfin : ∀ e, FiniteDimensional Ω (S e) := fun e => Submodule.finiteDimensional_of_le (hA e)
  obtain ⟨E, hE⟩ : ∃ E, ∀ e, Module.finrank Ω (S E) ≤ Module.finrank Ω (S e) := by
    let f : ℕ → ℕ := fun e => Module.finrank Ω (S e)
    obtain ⟨E, hE⟩ := Nat.sInf_mem (⟨f 0, 0, rfl⟩ : (Set.range f).Nonempty)
    exact ⟨E, fun e => by
      have : sInf (Set.range f) ≤ f e := Nat.sInf_le ⟨e, rfl⟩
      show f E ≤ f e
      rw [hE]; exact this⟩
  refine ⟨E, fun e he => ?_⟩
  exact Submodule.eq_of_le_of_finrank_le (hanti he) (hE e)

section S

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C₁ C₂ : Cv K Ω}
  (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂)
include hTn2 hCa0 hp hU h1 h2

theorem img_sub (e : ℕ) (W : Submodule Ω (TensorFunctionField C₁ C₂)) :
    ∀ z ∈ Submodule.span Ω ((C2 p Δ₁ Δ₂)^[e] '' (W : Set (TensorFunctionField C₁ C₂))),
      z ∈ (C2 p Δ₁ Δ₂)^[e] '' (W : Set (TensorFunctionField C₁ C₂)) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact hz
  | zero => exact ⟨0, zero_mem _, tensorCartier_iterate_zero Δ₁ Δ₂ e⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', tensorCartier_iterate_add Δ₁ Δ₂ e x' y'⟩
  | smul ω x _ hx =>
    obtain ⟨x', hx', rfl⟩ := hx
    exact ⟨ω ^ (p ^ e) • x', Submodule.smul_mem _ _ hx', cartierTensor_iterate_pow_smul hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ e ω x'⟩

theorem tensorCartier_iterate_image_antitone (D : C₁.Dv × C₂.Dv) : ∀ e e' : ℕ, e ≤ e' →
    (C2 p Δ₁ Δ₂)^[e'] '' (TensorDifferentials Δ₁ Δ₂ (p ^ e' • D) : Set (TensorFunctionField C₁ C₂)) ⊆
      (C2 p Δ₁ Δ₂)^[e] '' (TensorDifferentials Δ₁ Δ₂ (p ^ e • D) : Set (TensorFunctionField C₁ C₂)) := by
  intro e e' hee'
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hee'
  refine ⟨(C2 p Δ₁ Δ₂)^[d] y, ?_, ?_⟩
  · refine tensorCartier_iterate_mem_biforms hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ (p ^ e • D) d y ?_
    rwa [smul_smul, ← pow_add, add_comm]
  · rw [← Function.iterate_add_apply]

theorem exists_iterate_cartier_image_subset_stable (D : C₁.Dv × C₂.Dv) : ∃ E : ℕ, ∀ e ≥ E,
    (C2 p Δ₁ Δ₂)^[e] '' (TensorDifferentials Δ₁ Δ₂ (p ^ e • D) : Set (TensorFunctionField C₁ C₂)) ⊆ StableTensorDifferentials p Δ₁ Δ₂ D := by
  set S : ℕ → Submodule Ω (TensorFunctionField C₁ C₂) := fun e =>
    Submodule.span Ω ((C2 p Δ₁ Δ₂)^[e] '' (TensorDifferentials Δ₁ Δ₂ (p ^ e • D) : Set (TensorFunctionField C₁ C₂))) with hSdef
  have hSe : ∀ e, (S e : Set (TensorFunctionField C₁ C₂)) = (C2 p Δ₁ Δ₂)^[e] '' (TensorDifferentials Δ₁ Δ₂ (p ^ e • D)) := fun e =>
    Set.Subset.antisymm (fun z hz => img_sub hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ e _ z hz) Submodule.subset_span
  have hfin : FiniteDimensional Ω (TensorDifferentials Δ₁ Δ₂ D) := biformSpaceFiniteDimensional_holds K Ω C₁ C₂ h1 h2 Δ₁ Δ₂ D
  have hanti : ∀ e, S (e + 1) ≤ S e := fun e => by
    rw [← SetLike.coe_subset_coe, hSe, hSe]
    exact tensorCartier_iterate_image_antitone hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ D e (e + 1) (Nat.le_succ e)
  have hle : ∀ e, S e ≤ TensorDifferentials Δ₁ Δ₂ D := fun e => by
    rw [← SetLike.coe_subset_coe, hSe]
    rintro _ ⟨y, hy, rfl⟩
    exact tensorCartier_iterate_mem_biforms hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ D e y hy
  obtain ⟨E, hE⟩ := stab (TensorDifferentials Δ₁ Δ₂ D) S hanti hle
  refine ⟨E, fun e he t ht e' => ?_⟩
  have ht' : t ∈ (S E : Set (TensorFunctionField C₁ C₂)) := by rw [← hE e he]; rw [hSe]; exact ht
  rcases le_total e' E with h | h
  · rw [hSe] at ht'
    exact tensorCartier_iterate_image_antitone hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ D e' E h ht'
  · rw [← hE e' h, hSe] at ht'
    exact ht'

end S

theorem cartier_stabilization_holds (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) : PadicSections.G.BiformFamilyDimension.Mst := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C₁ C₂ h1 h2 Δ₁ Δ₂ D t ht
  obtain ⟨E₁, hE₁⟩ := exists_iterate_cartier_image_subset_stable hTn2 hCa0 hp hU h1 h2 Δ₁ Δ₂ (p • D)
  set e := E₁
  obtain ⟨s, hs, rfl⟩ := ht (e + 1)
  refine ⟨(C2 p Δ₁ Δ₂)^[e] s, hE₁ e le_rfl ⟨s, ?_, rfl⟩, ?_⟩
  · rwa [smul_smul, ← pow_succ]
  · rw [← Function.iterate_succ_apply' (C2 p Δ₁ Δ₂)]

end PadicSections.G.CartierImageStabilization
