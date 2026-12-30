import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Generic

open Matrix

theorem exists_twist_of_trace_eq {E F ι : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Field F] [TopologicalSpace F] [IsTopologicalRing F] [Fintype ι] [DecidableEq ι]
    (r r' : E →ₜ* Matrix ι ι F) (C : Subgroup E) [C.Normal] (hspan : Submodule.span F (r '' C) = ⊤)
    (heq : ∀ c ∈ C, (r' c).trace = (r c).trace) :
    ∃ ψ : E →ₜ* F, ∀ e, (r' e).trace = ψ e * (r e).trace := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ => by simp [trace]⟩
  obtain ⟨u, hu⟩ : ∃ u : (Matrix ι ι F)ˣ, ∀ c : C, r' c = u.val * r c * u⁻¹.val :=
    Burnside.exists_conj_of_trace_eq (r.toMonoidHom.comp C.subtype) (r'.toMonoidHom.comp C.subtype)
      (by rwa [Set.image_eq_range] at hspan) fun c => heq c c.2
  let conjugate : E →* Matrix ι ι F :=
    { toFun e := u⁻¹.val * r' e * u.val
      map_one' := by rw [map_one, mul_one, Units.inv_mul]
      map_mul' _ _ := by simp only [map_mul, mul_assoc, Units.mul_inv_cancel_left] }
  obtain ⟨ψ, -, hψ⟩ := Burnside.exists_twist C r.toMonoidHom conjugate hspan fun c hc =>
    show u⁻¹.val * r' c * u.val = r c by
      simp only [hu ⟨c, hc⟩, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  replace hψ (e : E) : u⁻¹.val * r' e * u.val = ψ e • r e := hψ e
  have hcont : Continuous ψ :=
    (Continuous.matrix_elem (by fun_prop : Continuous fun e => u⁻¹.val * r' e * u.val * r e⁻¹) i i).congr
      fun e => by rw [hψ, Matrix.smul_mul, ← map_mul]; simp
  exact ⟨⟨ψ, hcont⟩, fun e => by rw [← trace_units_conj' u (r' e), hψ, trace_smul]; rfl⟩

end MainClauses.AnabelianReciprocity.Tower.Generic
