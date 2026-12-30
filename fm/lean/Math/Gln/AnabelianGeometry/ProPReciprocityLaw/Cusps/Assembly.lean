import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.LocalCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Models
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Weil

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]

theorem nonempty_embedding : Nonempty (AlgebraicClosure K →+* PadicAlgCl p) :=
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩

variable {p K}

theorem isPuncturedCurve_of_isGeometric [RiemannExistence] (agree : MarkedMembersAgree p) {X : Extension K}
    (hX : IsProHyperbolic p X) (h : IsGeometricWithCusps p X) : IsPuncturedCurve p X := by
  obtain ⟨ι⟩ := nonempty_embedding p K
  obtain ⟨Y, hY⟩ := exists_localCover hX h ι
  obtain ⟨R⟩ := (hY.isInvariant agree hX h.1 (exists_localCover hX h)).nonempty_realization hX
  exact isPuncturedCurve_iff.2 (R.nonempty_model hX)

end MainClauses.AnabelianReciprocity.ProP.Cusps
