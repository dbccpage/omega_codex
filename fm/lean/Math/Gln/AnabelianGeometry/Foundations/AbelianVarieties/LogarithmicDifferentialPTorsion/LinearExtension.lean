import Mathlib

noncomputable section

namespace PadicSections.G.Mv

open Module

theorem exists_linear_extension_of_linearIndependent {Ω : Type} [Field Ω] (F M : Subfield Ω) (hFM : F ≤ M)
    (V : Submodule F Ω) (l : V →ₗ[F] Ω)
    (hLD : ∀ (ι : Type) (v : ι → Ω), (∀ i, v i ∈ V) → LinearIndependent F v → LinearIndependent M v) :
    ∃ (A : Submodule M Ω) (Λ : A →ₗ[M] Ω), ∀ x : V, ∃ h : (x : Ω) ∈ A, Λ ⟨x, h⟩ = l x := by
  let b := Module.Basis.ofVectorSpace F V
  let v : _ → Ω := fun i => (b i : Ω)
  have hv : LinearIndependent F v := b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hvM := hLD _ v (fun i => (b i).2) hv
  let bA := Module.Basis.span hvM
  refine ⟨_, bA.constr M (fun i => l (b i)), ?_⟩
  intro x
  have hx : x ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have h1 : (b i : Ω) ∈ Submodule.span M (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
      refine ⟨h1, ?_⟩
      have : (⟨(b i : Ω), h1⟩ : Submodule.span M (Set.range v)) = bA i := by
        ext; simp [bA, Module.Basis.span_apply, v]
      rw [this, Module.Basis.constr_basis]
  | zero =>
      refine ⟨by simp, ?_⟩
      have : (⟨((0 : V) : Ω), by simp⟩ : Submodule.span M (Set.range v)) = 0 := by ext; simp
      rw [this, map_zero, map_zero]
  | add y z _ _ hy hz =>
      obtain ⟨h1, e1⟩ := hy
      obtain ⟨h2, e2⟩ := hz
      have h3 : ((y + z : V) : Ω) ∈ Submodule.span M (Set.range v) := by
        simp only [Submodule.coe_add]; exact Submodule.add_mem _ h1 h2
      refine ⟨h3, ?_⟩
      have : (⟨((y + z : V) : Ω), h3⟩ : Submodule.span M (Set.range v)) = ⟨y, h1⟩ + ⟨z, h2⟩ := by
        ext; simp
      rw [this, map_add, e1, e2, map_add]
  | smul f y _ hy =>
      obtain ⟨h1, e1⟩ := hy
      let m : M := ⟨f, hFM f.2⟩
      have hfm : ((f • y : V) : Ω) = m • (y : Ω) := by
        simp [m, Subfield.smul_def]
      have h3 : ((f • y : V) : Ω) ∈ Submodule.span M (Set.range v) := by
        rw [hfm]; exact Submodule.smul_mem _ m h1
      refine ⟨h3, ?_⟩
      have : (⟨((f • y : V) : Ω), h3⟩ : Submodule.span M (Set.range v)) = m • ⟨y, h1⟩ := by
        ext; simp [hfm]
      rw [this, map_smul, e1, map_smul]
      simp [m, Subfield.smul_def]

end PadicSections.G.Mv
