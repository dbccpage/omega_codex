import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.SumOfMorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.ZeroReduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaCubeIdentity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def nm (T : ThetaVarietyData K Ω) (a b β y y' : T.M) : Ω := T.ϑ (y + y' + a + b) * T.ϑ (y + β) * T.ϑ (y' + β)

def dn (T : ThetaVarietyData K Ω) (a b β y y' : T.M) : Ω := T.ϑ (y + y' + b) * T.ϑ (y + a + β) * T.ϑ (y' + a + β)

abbrev ev (i : Fin 7) : Fin 7 → ℤ := Pi.single i 1

def sevenPointVector (T : ThetaVarietyData K Ω) (y y' x x' a b β : T.M) : Fin 7 → T.M := ![y, y', x, x', a, b, β]

def gv (T : ThetaVarietyData K Ω) (Q : (Fin 7 → ℤ) → Ωˣ) (X : Fin 7 → T.M) (v : Fin 7 → ℤ) : Ω :=
  T.ϑ (T.intLinearCombination v X) / (Q v : Ω)

def ThetaRatioNumerator (T : ThetaVarietyData K Ω) (Q : (Fin 7 → ℤ) → Ωˣ) (X : Fin 7 → T.M) : Ω :=
  gv T Q X (ev 0 + ev 1 + ev 4 + ev 5) * gv T Q X (ev 0 + ev 6) * gv T Q X (ev 1 + ev 6) *
    gv T Q X (ev 2 + ev 3 + ev 5) * gv T Q X (ev 2 + ev 4 + ev 6) * gv T Q X (ev 3 + ev 4 + ev 6)

def Gd (T : ThetaVarietyData K Ω) (Q : (Fin 7 → ℤ) → Ωˣ) (X : Fin 7 → T.M) : Ω :=
  gv T Q X (ev 2 + ev 3 + ev 4 + ev 5) * gv T Q X (ev 2 + ev 6) * gv T Q X (ev 3 + ev 6) *
    gv T Q X (ev 0 + ev 1 + ev 5) * gv T Q X (ev 0 + ev 4 + ev 6) * gv T Q X (ev 1 + ev 4 + ev 6)

theorem ident (T : ThetaVarietyData K Ω) (Q : (Fin 7 → ℤ) → Ωˣ) (hQ : IsQuadraticUnitsFunction Q) (y y' x x' a b β : T.M) :
    nm T a b β y y' * dn T a b β x x' * Gd T Q (sevenPointVector T y y' x x' a b β) =
      nm T a b β x x' * dn T a b β y y' * ThetaRatioNumerator T Q (sevenPointVector T y y' x x' a b β) := by
  have hs := MorphismAddition.six hQ (ev 4) (ev 5) (ev 6) (ev 0) (ev 1) (ev 2) (ev 3)
  have hF : ∀ v, T.ϑ (T.intLinearCombination v (sevenPointVector T y y' x x' a b β)) =
      gv T Q (sevenPointVector T y y' x x' a b β) v * (Q v : Ω) := fun v => by
    unfold gv; field_simp [Units.ne_zero (Q v)]
  have e : ∀ (v w : Fin 7 → ℤ), T.intLinearCombination (v + w) (sevenPointVector T y y' x x' a b β) =
      T.intLinearCombination v (sevenPointVector T y y' x x' a b β) + T.intLinearCombination w (sevenPointVector T y y' x x' a b β) :=
    fun v w => ThetaZeroSpecialisation.intLinearCombination_add T v w _
  have s : ∀ i, T.intLinearCombination (ev i) (sevenPointVector T y y' x x' a b β) = sevenPointVector T y y' x x' a b β i :=
    fun i => ThetaZeroSpecialisation.intLinearCombination_single T i _
  have X0 : sevenPointVector T y y' x x' a b β 0 = y := rfl
  have X1 : sevenPointVector T y y' x x' a b β 1 = y' := rfl
  have X2 : sevenPointVector T y y' x x' a b β 2 = x := rfl
  have X3 : sevenPointVector T y y' x x' a b β 3 = x' := rfl
  have X4 : sevenPointVector T y y' x x' a b β 4 = a := rfl
  have X5 : sevenPointVector T y y' x x' a b β 5 = b := rfl
  have X6 : sevenPointVector T y y' x x' a b β 6 = β := rfl
  have t1 := hF (ev 0 + ev 1 + ev 4 + ev 5)
  have t2 := hF (ev 0 + ev 6)
  have t3 := hF (ev 1 + ev 6)
  have t4 := hF (ev 2 + ev 3 + ev 5)
  have t5 := hF (ev 2 + ev 4 + ev 6)
  have t6 := hF (ev 3 + ev 4 + ev 6)
  have t7 := hF (ev 2 + ev 3 + ev 4 + ev 5)
  have t8 := hF (ev 2 + ev 6)
  have t9 := hF (ev 3 + ev 6)
  have t10 := hF (ev 0 + ev 1 + ev 5)
  have t11 := hF (ev 0 + ev 4 + ev 6)
  have t12 := hF (ev 1 + ev 4 + ev 6)
  simp only [e, s, X0, X1, X2, X3, X4, X5, X6] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  unfold nm dn ThetaRatioNumerator Gd
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  have hs' := congrArg (fun z : Ω => z * (gv T Q (sevenPointVector T y y' x x' a b β) (ev 0 + ev 1 + ev 4 + ev 5) *
    gv T Q (sevenPointVector T y y' x x' a b β) (ev 0 + ev 6) * gv T Q (sevenPointVector T y y' x x' a b β) (ev 1 + ev 6) *
    gv T Q (sevenPointVector T y y' x x' a b β) (ev 2 + ev 3 + ev 5) * gv T Q (sevenPointVector T y y' x x' a b β) (ev 2 + ev 4 + ev 6) *
    gv T Q (sevenPointVector T y y' x x' a b β) (ev 3 + ev 4 + ev 6) *
    (gv T Q (sevenPointVector T y y' x x' a b β) (ev 2 + ev 3 + ev 4 + ev 5) *
    gv T Q (sevenPointVector T y y' x x' a b β) (ev 2 + ev 6) * gv T Q (sevenPointVector T y y' x x' a b β) (ev 3 + ev 6) *
    gv T Q (sevenPointVector T y y' x x' a b β) (ev 0 + ev 1 + ev 5) * gv T Q (sevenPointVector T y y' x x' a b β) (ev 0 + ev 4 + ev 6) *
    gv T Q (sevenPointVector T y y' x x' a b β) (ev 1 + ev 4 + ev 6)))) hs
  linear_combination hs'

end ThetaCubeIdentity

end PadicSections.G.Mv
