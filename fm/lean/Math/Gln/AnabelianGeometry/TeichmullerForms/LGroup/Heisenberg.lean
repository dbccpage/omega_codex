import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.Handle

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Heisenberg
open SurfaceGroup Push

variable {Q G C : Type} [Group Q] [Group G] [Group C] {g n : ℕ}

def HeisenbergRelation (U V : Q ≀ᵣ C) (B : Q) : Prop := U * V * U⁻¹ * V⁻¹ = constant B

theorem semiconjBy_constant {p : Q ≀ᵣ C} {x y : Q} :
    SemiconjBy p (constant x) (constant y) ↔ ∀ s, SemiconjBy (p.left s) x y := by
  simp [SemiconjBy, RegularWreathProduct.ext_iff, funext_iff]

variable [Finite Q] (π : Q →* G)

theorem exists_heisenbergRelation (u v B : Q) (h : π B = π u * π v * (π u)⁻¹ * (π v)⁻¹) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (z : C) (f : C → Q), (∀ s, π (f s) = π v) ∧
      HeisenbergRelation ⟨fun _ => u, z⟩ ⟨f, 1⟩ B := by
  obtain ⟨C, _, hC, z, f, hf, e⟩ := exists_conj_shift π u (B⁻¹ * u) v (by simp [h, mul_assoc])
  refine ⟨C, inferInstance, hC, z, f, hf, ?_⟩
  unfold HeisenbergRelation
  ext <;> simp [e, mul_assoc]

theorem exists_heisenberg_lift (hyp : 0 < 2 * g + n) (hπ : Function.Surjective π)
    (q : SurfaceGroup g (n + 2) →* G) (t : Q) (ht : π t = q (c (Fin.last n).castSucc * c (.last (n + 1)))) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (φ : SurfaceGroup g (n + 2) →* Q ≀ᵣ C),
      φ (c (Fin.last n).castSucc * c (.last (n + 1))) = constant t ∧ ∀ w s, π ((φ w).left s) = q w := by
  choose ι hι using hπ
  obtain ⟨x, hx⟩ : ∃ x : Letter g (n + 1), g + n ≠ block x := by
    obtain _ | g := g
    exacts [⟨.inr (.inr 0), by simp; omega⟩, ⟨.inl 0, by simp⟩]
  obtain ⟨C, _, hC, φ, hτ, hv, -, hφ⟩ := exists_lift π q (fun y => ι (q (gen y)))
    ((ι (q (c (Fin.last n).castSucc)))⁻¹ * t) (fun _ => hι _) (by simp [hι, ht, τ]) x
  refine ⟨C, inferInstance, hC, φ, ?_, hφ⟩
  simpa [gen, τ] using congr($(hv (.inr (.inr (.last n))) hx) * $hτ)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Heisenberg
