import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.EquivariantPushforward
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspidalSystemForm
variable {K L V V' W W' : Type} [Field K] [Field L] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup W] [Module L W] [AddCommGroup W'] [Module L W']
variable (ι : K ≃+* L) (e : V →+ W) (he : ∀ (a : K) x, e (a • x) = ι a • e x)
  (e' : V' →+ W') (he' : ∀ (a : K) x, e' (a • x) = ι a • e' x) (P : Submodule L W)

def pre : Submodule K V where
  carrier := {x | e x ∈ P}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    show e (x + y) ∈ P
    rw [map_add]; exact P.add_mem hx hy
  smul_mem' := fun a x hx => by
    show e (a • x) ∈ P
    rw [he]; exact P.smul_mem _ hx

variable (hinj : Function.Injective e') (Lm : W →ₗ[L] W') (hr : ∀ x, e x ∈ P → Lm (e x) ∈ Set.range e')

def tr : pre ι e he P →ₗ[K] V' where
  toFun x := (hr x.1 x.2).choose
  map_add' x y := hinj (by
    have hxy := (hr (x + y).1 (x + y).2).choose_spec
    have hx := (hr x.1 x.2).choose_spec
    have hy := (hr y.1 y.2).choose_spec
    rw [map_add e', hxy, hx, hy, ← map_add Lm, ← map_add e]
    rfl)
  map_smul' a x := hinj (by
    have hax := (hr (a • x).1 (a • x).2).choose_spec
    have hx := (hr x.1 x.2).choose_spec
    rw [RingHom.id_apply, he', hax, hx, ← map_smul Lm, ← he]
    rfl)

theorem tr_spec (x : pre ι e he P) : e' (tr ι e he e' he' P hinj Lm hr x) = Lm (e x.1) :=
  (hr x.1 x.2).choose_spec

theorem intertwinesOnSubmodule_transport (E : W →ₗ[L] W) (E' : W' →ₗ[L] W') (A : Module.End K V) (A' : Module.End K V') (l : K) (hl : l ≠ 0)
    (hA : ∀ x, E (e x) = ι l • e (A x)) (hA' : ∀ x, E' (e' x) = ι l • e' (A' x))
    (hE : ∀ z ∈ P, E z ∈ P ∧ Lm (E z) = E' (Lm z)) :
    IntertwinesOnSubmodule (pre ι e he P) (tr ι e he e' he' P hinj Lm hr) A A' := by
  intro x
  have hl' : ι l ≠ 0 := (map_ne_zero ι).2 hl
  obtain ⟨h1, h2⟩ := hE (e x.1) x.2
  have hm : e (A x.1) ∈ P := by
    have := P.smul_mem (ι l)⁻¹ h1
    rwa [hA, smul_smul, inv_mul_cancel₀ hl', one_smul] at this
  refine ⟨hm, hinj (smul_right_injective W' hl' ?_)⟩
  show ι l • e' _ = ι l • e' _
  rw [tr_spec, ← hA', tr_spec, ← map_smul Lm, ← hA, h2]

end ArtinGaloisProofs.CuspidalSystemForm
