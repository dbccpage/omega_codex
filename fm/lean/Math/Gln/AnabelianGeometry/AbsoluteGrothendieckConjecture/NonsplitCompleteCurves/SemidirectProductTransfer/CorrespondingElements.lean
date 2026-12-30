import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.OuterActions

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G G' : Subgroup (padicAbsGaloisGroup p)} {F F' : Type} [Group F] [Group F']

structure tf_Ex (ρ : G → MulAut F) (E : Type) [Group E] where
  l : E → F
  r : E →* G
  i : F →* E
  pr : F → G → E
  fst_pair₂ : ∀ (a : F) (b : G), l (pr a b) = a
  rightCoordPair : ∀ (a : F) (b : G), r (pr a b) = b
  eq : ∀ e f : E, l e = l f → r e = r f → e = f
  l_i : ∀ v : F, l (i v) = v
  r_i : ∀ v : F, r (i v) = 1
  cj : ∀ (e : E) (v : F), e * i v * e⁻¹ = i (l e * ρ (r e) v * (l e)⁻¹)

variable {ρ : G → MulAut F} {ρ' : G' → MulAut F'} {E E' : Type} [Group E] [Group E']
  {S : tf_Ex ρ E} {S' : tf_Ex ρ' E'} {φ : F ≃* F'}

def extensionConjAction (S : tf_Ex ρ E) (e : E) (y : F) : F := S.l e * ρ (S.r e) y * (S.l e)⁻¹

theorem extensionCoordinates_incl_injective (S : tf_Ex ρ E) {v w : F} (h : S.i v = S.i w) : v = w := by rw [← S.l_i v, h, S.l_i]

theorem K_i (e : E) (y : F) : S.i (extensionConjAction S e y) = e * S.i y * e⁻¹ := (S.cj e y).symm

theorem extensionConjAction_mul (e f : E) (y : F) : extensionConjAction S (e * f) y = extensionConjAction S e (extensionConjAction S f y) := by
  apply extensionCoordinates_incl_injective S
  rw [K_i, K_i, K_i]; group

theorem K_inl (d y : F) : extensionConjAction S (S.i d) y = d * y * d⁻¹ := by
  apply extensionCoordinates_incl_injective S
  rw [K_i, map_mul, map_mul, map_inv]

theorem extensionConjAction_one (y : F) : extensionConjAction S 1 y = y := by
  apply extensionCoordinates_incl_injective S
  rw [K_i]; group

def correspondsUnderIso (S : tf_Ex ρ E) (S' : tf_Ex ρ' E') (φ : F ≃* F') (e : E) (e' : E') : Prop :=
  ((S'.r e' : G') : padicAbsGaloisGroup p) = (S.r e : G) ∧ ∀ y : F, φ (extensionConjAction S e y) = extensionConjAction S' e' (φ y)

theorem rel_i (d : F) : correspondsUnderIso S S' φ (S.i d) (S'.i (φ d)) :=
  ⟨by rw [S.r_i, S'.r_i]; rfl, fun y => by rw [K_inl, K_inl, map_mul, map_mul, map_inv]⟩

theorem rel_i2 (d : F') : correspondsUnderIso S S' φ (S.i (φ.symm d)) (S'.i d) := by
  have k := rel_i (S := S) (S' := S') (φ := φ) (φ.symm d)
  rwa [MulEquiv.apply_symm_apply] at k

theorem correspondsUnderIso_one : correspondsUnderIso S S' φ 1 1 := ⟨by rw [map_one, map_one]; rfl, fun y => by rw [extensionConjAction_one, extensionConjAction_one]⟩

theorem correspondsUnderIso_mul {e f : E} {e' f' : E'} (he : correspondsUnderIso S S' φ e e') (hf : correspondsUnderIso S S' φ f f') :
    correspondsUnderIso S S' φ (e * f) (e' * f') :=
  ⟨by rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, he.1, hf.1],
    fun y => by rw [extensionConjAction_mul, extensionConjAction_mul, he.2, hf.2]⟩

theorem correspondsUnderIso_inv {e : E} {e' : E'} (he : correspondsUnderIso S S' φ e e') : correspondsUnderIso S S' φ e⁻¹ e'⁻¹ := by
  refine ⟨by rw [map_inv, map_inv, Subgroup.coe_inv, Subgroup.coe_inv, he.1], fun y => ?_⟩
  have k := he.2 (extensionConjAction S e⁻¹ y)
  rw [← extensionConjAction_mul, mul_inv_cancel, extensionConjAction_one] at k
  rw [k, ← extensionConjAction_mul, inv_mul_cancel, extensionConjAction_one]

theorem correspondsUnderIso_symm {e : E} {e' : E'} (he : correspondsUnderIso S S' φ e e') : correspondsUnderIso S' S φ.symm e' e := by
  refine ⟨he.1.symm, fun y => φ.injective ?_⟩
  rw [he.2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem correspondsUnderIso_unique_of_centerFree (hc : ∀ f : F', (∀ y : F', f * y = y * f) → f = 1) {e : E} {e1 e2 : E'}
    (h1 : correspondsUnderIso S S' φ e e1) (h2 : correspondsUnderIso S S' φ e e2) : e1 = e2 := by
  have hr : S'.r e1 = S'.r e2 := Subtype.ext (h1.1.trans h2.1.symm)
  refine S'.eq _ _ ?_ hr
  have h3 : (S'.l e2)⁻¹ * S'.l e1 = 1 := by
    refine hc _ fun y => ?_
    have k := (h1.2 (φ.symm ((ρ' (S'.r e2)).symm y))).symm.trans (h2.2 _)
    rw [extensionConjAction, extensionConjAction, hr, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at k
    calc (S'.l e2)⁻¹ * S'.l e1 * y = (S'.l e2)⁻¹ * (S'.l e1 * y * (S'.l e1)⁻¹) * S'.l e1 := by group
      _ = y * ((S'.l e2)⁻¹ * S'.l e1) := by rw [k]; group
  exact (inv_mul_eq_one.1 h3).symm

theorem eq_i {e : E} (he : S.r e = 1) : e = S.i (S.l e) := S.eq _ _ (S.l_i _).symm (by rw [he, S.r_i])

variable [TopologicalSpace F] [TopologicalSpace F']

theorem exists_correspondsUnderIso_near_one (S : tf_Ex ρ E) (S' : tf_Ex ρ' E') (h : intertwinesUpToInnerNearOne ρ ρ' φ) (N : Subgroup F') (hN : IsOpen (N : Set F')) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, ((S.r e : G) : padicAbsGaloisGroup p) ∈ U →
      φ (S.l e) ∈ N → ∃ e' : E', correspondsUnderIso S S' φ e e' ∧ S'.l e' ∈ N := by
  obtain ⟨U, hU, h1⟩ := h N hN
  refine ⟨U, hU, fun e he hl => ?_⟩
  obtain ⟨τ, a1, u, a2, a3⟩ := h1 _ he
  refine ⟨S'.pr (φ (S.l e) * u) τ, ⟨by rw [S'.rightCoordPair, a1], fun y => ?_⟩, by rw [S'.fst_pair₂]; exact N.mul_mem hl a2⟩
  rw [extensionConjAction, extensionConjAction, S'.fst_pair₂, S'.rightCoordPair, map_mul, map_mul, map_inv, a3]
  group

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
