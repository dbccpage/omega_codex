import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.AvoidanceLemmas

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem mem_of_sq_mem_of_isAlgClosed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    [IsAlgClosed L] (x : Ω) (hx : x ^ 2 ∈ L) : x ∈ L := by
  apply PadicSections.G.GreedyPointAvoidance.mem_of_alg L x
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (⟨x ^ 2, hx⟩ : L), ?_, ?_⟩
  · exact Polynomial.X_pow_sub_C_ne_zero (by norm_num) _
  · simp [Polynomial.aeval_def]

theorem k0_le_of_isAlgClosedFiniteTrdeg {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) : k0 K k Ω ≤ L := by
  haveI : IsAlgClosed L := hL.1
  haveI : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  rintro x ⟨y, rfl⟩
  apply PadicSections.G.GreedyPointAvoidance.mem_of_alg L
  have hy : IsAlgebraic K y := Algebra.IsAlgebraic.isAlgebraic y
  have h2 : IsAlgebraic K (IsScalarTower.toAlgHom K k Ω y) :=
    hy.algHom (IsScalarTower.toAlgHom K k Ω)
  exact h2.tower_top L

end PadicSections.G.ThetaVarieties
