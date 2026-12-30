import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.WordRepresentation
import Gln.AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.SL2Transitivity

noncomputable section

namespace PadicSections
namespace G
namespace RestrictedMatrixDescent

open TruncatedWittModel WordOperatorAppend WordRepresentedFamily

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

section Fam

variable (M : Model W p Sg) (e k : ∀ κ, M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ)
  (hk : ∀ κ, e κ * k κ * e κ = k κ)

include hk in
theorem map_mem_range_idempotent (κ : ℕ) : ∀ x ∈ LinearMap.range (e κ), k κ x ∈ LinearMap.range (e κ) := by
  intro x _
  rw [← hk κ]
  exact ⟨k κ (e κ x), rfl⟩

def restrictToRange (κ : ℕ) : LinearMap.range (e κ) →ₗ[PowerQuotientRing W p κ] LinearMap.range (e κ) :=
  (k κ).restrict (map_mem_range_idempotent M e k hk κ)

theorem coe_kres_apply (κ : ℕ) (y : LinearMap.range (e κ)) :
    ((restrictToRange M e k hk κ y : M.L κ)) = k κ y := rfl

variable (b : ∀ κ, Module.Basis (Fin 2) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))

def RestrictionMatrix (κ : ℕ) : Matrix (Fin 2) (Fin 2) (PowerQuotientRing W p κ) :=
  LinearMap.toMatrix (b κ) (b κ) (restrictToRange M e k hk κ)

theorem red_mat (hA : M.IsNonemptyWordModel)
    (hb : ∀ κ i, M.ps κ ((b (κ + 1) i : M.L (κ + 1)) : M.A (κ + 1)) = ((b κ i : M.L κ) : M.A κ))
    (κ : ℕ) (w : List Sg) (hw0 : Rep M κ (k κ) w) (hw1 : Rep M (κ + 1) (k (κ + 1)) w) :
    RestrictionMatrix M e k hk b κ = (RestrictionMatrix M e k hk b (κ + 1)).map (red W p κ) := by
  set c := fun i' => (b (κ + 1)).repr (restrictToRange M e k hk (κ + 1) (b (κ + 1) i')) with hc
  have key : ∀ l, restrictToRange M e k hk κ (b κ l) = ∑ i', red W p κ (c l i') • b κ i' := by
    intro l
    apply Subtype.ext
    apply Subtype.ext
    have h1 := (b (κ + 1)).sum_repr (restrictToRange M e k hk (κ + 1) (b (κ + 1) l))
    have h2 : (((restrictToRange M e k hk (κ + 1) (b (κ + 1) l) : LinearMap.range (e (κ + 1))) : M.L (κ + 1)) : M.A (κ + 1))
        = ∑ i', c l i' • ((b (κ + 1) i' : M.L (κ + 1)) : M.A (κ + 1)) := by
      have gen : ∀ z : LinearMap.range (e (κ + 1)), ((z : M.L (κ + 1)) : M.A (κ + 1)) =
          ∑ i', (b (κ + 1)).repr z i' • ((b (κ + 1) i' : M.L (κ + 1)) : M.A (κ + 1)) := by
        intro z
        conv_lhs => rw [← (b (κ + 1)).sum_repr z]
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact gen _
    rw [coe_kres_apply, hw0, ← hb κ l, ← ps_tw M hA, ← hw1, ← coe_kres_apply M e k hk (κ + 1), h2]
    simp [hA.2.2.2.1, hb]
  ext i l
  simp only [Matrix.map_apply, RestrictionMatrix, LinearMap.toMatrix_apply, key]
  rw [Module.Basis.repr_sum_self]

def phi (κ c : ℕ) (h : c ≤ κ) : PowerQuotientRing W p κ →+* PowerQuotientRing W p c :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow p h))

theorem phi_mk (κ c : ℕ) (h : c ≤ κ) (w : W) :
    phi (W := W) (p := p) κ c h (Ideal.Quotient.mk (Ideal.span {p ^ κ}) w) =
      Ideal.Quotient.mk (Ideal.span {p ^ c}) w := rfl

theorem phi_succ (κ c : ℕ) (h : c ≤ κ) (h' : c ≤ κ + 1) :
    phi (W := W) (p := p) (κ + 1) c h' = (phi κ c h).comp (red W p κ) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem mat_down (hA : M.IsNonemptyWordModel)
    (hb : ∀ κ i, M.ps κ ((b (κ + 1) i : M.L (κ + 1)) : M.A (κ + 1)) = ((b κ i : M.L κ) : M.A κ))
    (hw : ∀ κ, ∃ w, Rep M κ (k κ) w ∧ Rep M (κ + 1) (k (κ + 1)) w) (c : ℕ) :
    ∀ κ (h : c ≤ κ), (RestrictionMatrix M e k hk b κ).map (phi κ c h) = RestrictionMatrix M e k hk b c := by
  intro κ h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    ext i l
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (RestrictionMatrix M e k hk b c i l)
    show phi c c h (RestrictionMatrix M e k hk b c i l) = RestrictionMatrix M e k hk b c i l
    rw [← hy]
    rfl
  | succ d ih =>
    obtain ⟨w, hw0, hw1⟩ := hw (c + d)
    show (RestrictionMatrix M e k hk b (c + d + 1)).map (phi (c + d + 1) c h) = RestrictionMatrix M e k hk b c
    rw [phi_succ (c + d) c (by omega) h, RingHom.coe_comp, ← Matrix.map_map,
      ← red_mat M e k hk b hA hb (c + d) w hw0 hw1]
    exact ih (by omega)

end Fam

end RestrictedMatrixDescent
end G
end PadicSections
