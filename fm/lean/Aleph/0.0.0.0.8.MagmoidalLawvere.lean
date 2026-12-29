import Init

/-!
# Aleph.MinusOne.MagmoidalLawvere — substructural Lawvere fixed-point lemma

AuthorityEffect: None.

Split out of `Aleph.«0.0.0.0.0.MinusOne»` because no formal instantiation or
bridge from `Aleph.MinusOne.Confrontation` / `SelfPairing` to
`PointedMagmoidalDiag` is constructed. This module states the minimal
Davydov–Selinger–Street-style pointed magmoidal structure with a local diagonal
natural on `pt`-points and proves the abstract fixed-point theorem directly.

Terms: Lean core `Init`; universes `u, v`; the `PointedMagmoidalDiag` fields
and the `weakRowSurj` hypothesis.
-/

set_option autoImplicit false

namespace Aleph.MinusOne

universe u v

set_option linter.checkUnivs false in
/-- Minimal categorical layer for Lawvere's fixed-point theorem:
    no Cartesian projections, no terminal `bang`, no monoidal coherence — ONLY
    composition, a binary magma `tensorObj`/`tensorHom`, a designated point `pt`,
    and a local diagonal `diag` natural on `pt`-points. -/
structure PointedMagmoidalDiag where
  Obj         : Type u
  Hom         : Obj → Obj → Type v
  comp        : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  comp_assoc  : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
                  comp (comp h g) f = comp h (comp g f)
  tensorObj   : Obj → Obj → Obj
  tensorHom   : {A B C D : Obj} → Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  pt          : Obj
  diag        : (A : Obj) → Hom A (tensorObj A A)
  diag_pt_nat : ∀ {A : Obj} (a : Hom pt A),
                  comp (diag A) a = comp (tensorHom a a) (diag pt)

theorem magmoidal_lawvere_fixed_point (M : PointedMagmoidalDiag.{u, v})
    {A C : M.Obj} (F : M.Hom (M.tensorObj A A) C)
    (weakRowSurj : ∀ g : M.Hom A C, ∃ a : M.Hom M.pt A,
      ∀ x : M.Hom M.pt A, M.comp F (M.comp (M.tensorHom a x) (M.diag M.pt)) = M.comp g x)
    (t : M.Hom C C) :
    ∃ y : M.Hom M.pt C, M.comp t y = y := by
  let g : M.Hom A C := M.comp t (M.comp F (M.diag A))
  cases weakRowSurj g with
  | intro a ha =>
    refine ⟨M.comp F (M.comp (M.diag A) a), ?_⟩
    have h1 : M.comp (M.comp t (M.comp F (M.diag A))) a =
        M.comp t (M.comp F (M.comp (M.diag A) a)) :=
      Eq.trans (M.comp_assoc t (M.comp F (M.diag A)) a)
        (congrArg (M.comp t) (M.comp_assoc F (M.diag A) a))
    exact Eq.trans h1.symm
      (Eq.trans (ha a).symm (congrArg (M.comp F) (M.diag_pt_nat a).symm))

#print axioms magmoidal_lawvere_fixed_point

end Aleph.MinusOne

