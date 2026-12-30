import Gln.AnabelianGeometry.PadicSection.Covers.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] (X : Curve p) (v : ValuationSubring X.Ω)

structure Frame [Algebra (PadicAlgCl p) X.Ω] where
  ne_two : p ≠ 2
  isTypeTwo : X.IsTypeTwo v
  smul_mem_fibre : ∀ σ : X.Galois, σ • v ∈ X.fibre X.geometric v
  isAlgebraic_iff : ∀ a : X.Ω, IsAlgebraic X.k a ↔ ∃ c, algebraMap (PadicAlgCl p) X.Ω c = a
  commutes : ∀ a : ℚ_[p], algebraMap (PadicAlgCl p) X.Ω (algebraMap ℚ_[p] _ a) =
    algebraMap X.k X.Ω (algebraMap ℚ_[p] _ a)
  abs : AbsoluteValue X.Ω ℝ
  isNonarchimedean : IsNonarchimedean abs
  abs_algebraMap : ∀ c : PadicAlgCl p, abs (algebraMap _ X.Ω c) = ‖c‖
  mem_iff : ∀ f, f ∈ v ↔ abs f ≤ 1
  x : X.Ω
  x_mem : x ∈ X.geometric
  D : Derivation (PadicAlgCl p) X.Ω X.Ω
  D_x : D x = 1

namespace Frame
variable {X v} [Algebra (PadicAlgCl p) X.Ω] (Φ : Frame X v) (Y : X.Cover)

theorem mem_nonunits_iff {f : X.Ω} : f ∈ v.nonunits ↔ Φ.abs f < 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp
  rw [v.mem_nonunits_iff_or, Φ.mem_iff, map_inv₀, not_le, one_lt_inv₀ (Φ.abs.pos h), or_iff_right h]

def field : IntermediateField (PadicAlgCl p) X.Ω :=
  (Y ⊔ X.geometric).toSubfield.toIntermediateField fun c =>
    (le_sup_right : X.geometric ≤ Y ⊔ X.geometric)
      (Curve.mem_geometric_of_isAlgebraic ((Φ.isAlgebraic_iff _).2 ⟨c, rfl⟩))

@[simp] theorem mem_field {f : X.Ω} : f ∈ Φ.field Y ↔ f ∈ Y ⊔ X.geometric := Iff.rfl

structure IsSmooth : Prop where
  isEtale : X.IsEtale Y
  good : ProPGrothendieck.CurveTowers.G.Gd Φ.abs Φ.D (Φ.field Y) Φ.x

end Frame

def IsSmoothAt (Y : X.Cover) : Prop :=
  ∃ (_ : Algebra (PadicAlgCl p) X.Ω) (Φ : Frame X v), Φ.IsSmooth Y

end MainClauses.AnabelianReciprocity.PadicSection.Covers
