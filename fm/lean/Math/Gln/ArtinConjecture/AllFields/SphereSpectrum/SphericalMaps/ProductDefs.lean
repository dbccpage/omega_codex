import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FamilyDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {V V₁ V₂ : Type}
  {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
  {A₁ : J → Type} [∀ j, AddCommGroup (A₁ j)] [∀ j, Mean p (A₁ j)] [∀ j, Module (ZMod p) (A₁ j)]
  {A₂ : J → Type} [∀ j, AddCommGroup (A₂ j)] [∀ j, Mean p (A₂ j)] [∀ j, Module (ZMod p) (A₂ j)]

section
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module (ZMod p) M] [Module (ZMod p) N] [Module (ZMod p) P]
  (μ : M →ₗ[ZMod p] N →ₗ[ZMod p] P) (S₁ Z₁ : AddSubgroup M) (S₂ Z₂ : AddSubgroup N) (S Z : AddSubgroup P)

structure IsTensPair : Prop where
  mem : ∀ a ∈ S₁, ∀ b ∈ S₂, μ a b ∈ S
  span : S ≤ .closure {x | ∃ a ∈ S₁, ∃ b ∈ S₂, μ a b = x}
  ker : ∀ z ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ b ∈ S₂, a ⊗ₜ[ZMod p] b = z}, TensorProduct.lift μ z ∈ Z →
    z ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ b ∈ S₂, (a ∈ Z₁ ∨ b ∈ Z₂) ∧ a ⊗ₜ[ZMod p] b = z}

variable {μ S₁ Z₁ S₂ Z₂ S Z}

theorem IsTensPair.of_injective (inj : Injective (TensorProduct.lift μ)) (mem : ∀ a ∈ S₁, ∀ b ∈ S₂, μ a b ∈ S)
    (span : S ≤ .closure {x | ∃ a ∈ S₁, ∃ b ∈ S₂, μ a b = x}) (h : Z = ⊥ ∨ S₁ ≤ Z₁ ∨ S₂ ≤ Z₂) : IsTensPair μ S₁ Z₁ S₂ Z₂ S Z := by
  refine ⟨mem, span, fun z m k => ?_⟩
  obtain rfl | h := h
  · rw [(map_eq_zero_iff _ inj).1 k]; exact zero_mem _
  · refine AddSubgroup.closure_mono ?_ m
    exact fun _ ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, h.imp (· ha) (· hb), e⟩

theorem IsTensPair.top (t : IsTensorProduct μ) (h : Z = ⊥ ∨ Z₁ = ⊤ ∨ Z₂ = ⊤) : IsTensPair μ ⊤ Z₁ ⊤ Z₂ ⊤ Z :=
  .of_injective t.1 (by simp) (fun x _ => t.inductionOn x (fun a b => AddSubgroup.subset_closure ⟨a, trivial, b, trivial, rfl⟩) fun _ _ => add_mem)
    (by simpa)

theorem IsTensPair.one_left : IsTensPair (LinearMap.lsmul (ZMod p) P) ⊤ ⊥ S Z S Z := by
  refine ⟨fun a _ b m => ZMod.smul_mem m a, fun x m => AddSubgroup.subset_closure ⟨1, trivial, x, m, one_smul _ _⟩, fun z m k =>
    AddSubgroup.subset_closure ⟨1, trivial, _, ?_, .inr k, (TensorProduct.lid (ZMod p) P).symm_apply_apply z⟩⟩
  exact (AddSubgroup.closure_le (S.comap (TensorProduct.lift (LinearMap.lsmul (ZMod p) P)).toAddMonoidHom)).2
    (by rintro _ ⟨a, -, b, m, rfl⟩; exact ZMod.smul_mem m a) m
end

namespace Fam
variable (F : Fam p V A) (F₁ : Fam p V₁ A₁) (F₂ : Fam p V₂ A₂) (X : MeanDiagram p A₂)

structure IsProd (π₁ : V → V₁) (π₂ : V → V₂) (μ : ∀ j, A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] A j) : Prop where
  act₁ : ∀ {i j} (φ : i ⟶ j) x, π₁ (F.act φ x) = F₁.act φ (π₁ x)
  act₂ : ∀ {i j} (φ : i ⟶ j) x, π₂ (F.act φ x) = F₂.act φ (π₂ x)
  nat : ∀ {i j} (φ : i ⟶ j) a b, F.map φ (μ i a b) = μ j (F₁.map φ a) (F₂.map φ b)
  mean : ∀ j, IsMean₂ p fun a b => μ j a b
  stalk : ∀ j s, s ≠ [] →
    IsTensPair (μ j) (F₁.sub j (s.map π₁)) (F₁.null j (s.map π₁)) (F₂.sub j (s.map π₂)) (F₂.null j (s.map π₂)) (F.sub j s) (F.null j s)

structure Pairing (π : V₁ × V₂ → V) (μ : ∀ j, A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] A j) : Prop where
  act : ∀ {i j} (φ : i ⟶ j) x y, π (F₁.act φ x, F₂.act φ y) = F.act φ (π (x, y))
  nat : ∀ {i j} (φ : i ⟶ j) a b, F.map φ (μ i a b) = μ j (F₁.map φ a) (F₂.map φ b)
  mean : ∀ j, IsMean₂ p fun a b => μ j a b
  sub : ∀ j (r : List (V₁ × V₂)), r ≠ [] → ∀ a ∈ F₁.sub j (r.map Prod.fst), ∀ b ∈ F₂.sub j (r.map Prod.snd), μ j a b ∈ F.sub j (r.map π)
  null : ∀ j (r : List (V₁ × V₂)), r ≠ [] → ∀ a ∈ F₁.sub j (r.map Prod.fst), ∀ b ∈ F₂.sub j (r.map Prod.snd),
    a ∈ F₁.null j (r.map Prod.fst) ∨ b ∈ F₂.null j (r.map Prod.snd) → μ j a b ∈ F.null j (r.map π)

structure IsMul (π : V₁ → V) (μ : ∀ j, A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] A j) : Prop where
  act : ∀ {i j} (φ : i ⟶ j) x, π (F₁.act φ x) = F.act φ (π x)
  nat : ∀ {i j} (φ : i ⟶ j) a b, F.map φ (μ i a b) = μ j (F₁.map φ a) (X.map φ b)
  mean : ∀ j, IsMean₂ p fun a b => μ j a b
  sub : ∀ j s, s ≠ [] → ∀ a ∈ F₁.sub j s, ∀ b, μ j a b ∈ F.sub j (s.map π)
  null : ∀ j s, s ≠ [] → ∀ a ∈ F₁.sub j s, ∀ b, a ∈ F₁.null j s → μ j a b ∈ F.null j (s.map π)

end Fam
end ArtinAllFields.SphereSpectrum
