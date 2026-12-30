import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ActionExtensionDefs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

theorem isOpen_normalCore_of_isOpen₆ {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (D : Subgroup Q)
    (hD : IsOpen (D : Set Q)) : IsOpen (D.normalCore : Set Q) := by
  have : Finite (Q ⧸ D) := D.quotient_finite_of_isOpen hD
  have : D.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (D.normalCore_isClosed (D.isClosed_of_isOpen hD))

theorem equivariantOfEquivariantOnOpen_of_embeddingUnique (hu : allEquivariantEmbeddingUnique) : EquivariantOfEquivariantOnOpen := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b D T T' σ τ κ hS hι hD hT hc he d z
  have m : ∀ (U : BranchedGaloisCover k Q) x y w, U.af (x * y) w = U.af x (U.af y w) := fun U x y w => by rw [map_mul]; rfl
  let θ : T.KK →ₐ[k] T.KK :=
    { ((((T.af d).trans τ).trans (T'.af (κ d)⁻¹)).trans τ.symm : T.KK ≃+* T.KK).toRingHom with
      commutes' := fun c => by
        show τ.symm (T'.af (κ d)⁻¹ (τ (T.af d _))) = _
        rw [T.lin.1, hc, T'.lin.1, ← hc, τ.symm_apply_apply] }
  have hθ : ∀ w, τ (θ w) = T'.af (κ d)⁻¹ (τ (T.af d w)) := fun w => τ.apply_symm_apply _
  have hV := isOpen_normalCore_of_isOpen₆ D hD
  have e := hu p k Q a b Q hS hι T T D.normalCore D.normalCore.subtype θ (AlgHom.id k _) hT hV
    (by rw [Subgroup.range_subtype]; exact hV) fun v w => ⟨τ.injective (by
      have h1 : T.af d (T.af v w) = T.af (d * v * d⁻¹) (T.af d w) := by
        rw [← m, ← m, inv_mul_cancel_right]
      rw [he v (D.normalCore_le v.2), hθ, hθ]
      show T'.af _ (τ (T.af d (T.af v w))) = _
      rw [h1, he _ (v.2 d), ← m, ← m]
      simp [mul_assoc]), rfl⟩
  have h2 := hθ z
  rw [e] at h2
  rw [show τ z = _ from h2, ← m]
  simp

end ProPGrothendieck
