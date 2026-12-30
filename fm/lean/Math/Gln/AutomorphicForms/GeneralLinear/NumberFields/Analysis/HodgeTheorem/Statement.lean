import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerSteps

open MvPolynomial GaussianVarieties Arakelov.Hodge Arakelov.Statement
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.KahlerHodge
variable (P : Factor)

structure HodgeTheorem : Prop where
  span (r) : ∀ a ∈ closed P.blocks, a ∈ ofDegree _ r → a ∈ Arakelov.Hodge.exact _ ⊔ .span ℂ {b | b ∈ closed _ ∧ ∃ p q, p + q = r ∧ b ∈ type _ p q}
  dual (r) : ∀ a ∈ closed P.blocks, a ∈ ofDegree _ r → a ∉ Arakelov.Hodge.exact _ →
    ∃ p q b f, b ∈ closed _ ∧ b ∈ type _ p q ∧ f ∈ closed _ ∧ f ∈ type _ 0 0 ∧ f ≠ 0 ∧ b * a - f * fubini (S := P.blocks) () ^ P.d ∈ Arakelov.Hodge.exact _

def cone : Set (P.Var → ℂ) := {x | x ≠ 0 ∧ ∀ f ∈ P.eqs, aeval x f = 0}

structure Patch where
  j : P.Var
  s : Fin P.d → P.Var
  B : Set (E P.d)
  U : Set (P.Var → ℂ)
  φ : E P.d → P.Var → ℂ
  isOpen : IsOpen B ∧ IsOpen U
  smooth : ContDiffOn ℂ ∞ φ B
  mem : ∀ t ∈ B, φ t ∈ cone P ∧ φ t ∈ U ∧ φ t j = 1 ∧ φ t ∘ s = t
  onto : ∀ x ∈ cone P, x ∈ U → x j = 1 → x ∘ s ∈ B ∧ φ (x ∘ s) = x
  tangent : ∀ t ∈ B, ∀ v, (∀ f ∈ P.eqs, along f (φ t) v = 0) ↔ ∃ (u : E P.d) (c : ℂ), v = fderiv ℂ φ t u + c • φ t

def Patched : Prop := ∀ x ∈ cone P, ∃ C : Patch P, ∃ t ∈ C.B, ∃ c : ℂ, x = c • C.φ t

structure UnitaryFrameReading (X : Type) [TopologicalSpace X] where
  rep : X → P.Var → ℂ
  u : X → E P.d →L[ℂ] P.Var → ℂ
  ev : Form P.blocks →ₐ[ℂ] X → Ext (E P.d)
  unit (x) : rep x ∈ cone P ∧ star (rep x) ⬝ᵥ rep x = 1
  onto : ∀ z ∈ cone P, ∃ (x : X) (c : ℂ), z = c • rep x
  emb : Topology.IsEmbedding fun x a b => rep x a * star (rep x b)
  isometry (x v w) : star (u x v) ⬝ᵥ u x w = star v ⬝ᵥ w
  range (x v) : (∃ w, u x w = v) ↔ star (rep x) ⬝ᵥ v = 0 ∧ ∀ f ∈ P.eqs, along f (rep x) v = 0
  ev_res (α x) : ev (res α) x = Ext.map (up.toContinuousLinearMap.comp ((u x).restrictScalars ℝ)) (α (up (rep x)))
  inj : Set.InjOn ev (basic P.blocks)
  ev_fubini (x) : ev (fubini (S := P.blocks) ()) x = (Real.pi : ℂ)⁻¹ • om P.d
  frame : ∃ (m : ℕ) (w : X → Fin m → Cov P.d), (∀ x, Tight (w x)) ∧ ∀ i, (fun x => Ext.ι (w x i)) ∈ (basic P.blocks).map ev

def St_patch : Prop := ∀ P, Patched P
def ExistsUnitaryFrameReading : Prop := ∀ P : Factor, ExteriorInnerProductProperties P.d → Patched P → ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ Nonempty (UnitaryFrameReading P X)
def St_kahler : Prop := ∀ (P : Factor) (X : Type) [TopologicalSpace X] (R : UnitaryFrameReading P X), ExteriorInnerProductProperties P.d → Patched P → ∃ M : Kahler P.d X, M.Ω = (basic P.blocks).map R.ev ∧
  ∀ α, Basic α → res (Arakelov.Hodge.d α) ∈ basic P.blocks ∧ ∀ a : M.Ω, a.1 = R.ev (res α) → (M.D a).1 = R.ev (res (Arakelov.Hodge.d α))
def St_end : Prop := (∀ n, ExteriorInnerProductProperties n ∧ St_top n) → (Always fun M => M.Hodge) → St_patch → ExistsUnitaryFrameReading → St_kahler → ∀ P, HodgeTheorem P

end GeneralLinearForms.KahlerHodge
