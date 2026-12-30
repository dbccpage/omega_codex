import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Statements
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitDeterminant.ValuesAtPlaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B HR

theorem placeValue_pow {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (V : HPlace k F) {f : F} (hf : f ∈ V.1) (N : ℕ) :
    grdVal V (f ^ N) = grdVal V f ^ N := by
  induction N with
  | zero =>
    rw [pow_zero, pow_zero]
    apply grdVal_eq_of_valuation_sub_lt_one
    simp
  | succ N ih =>
    rw [pow_succ, grdVal_mul hF V (V.1.pow_mem hf N) hf, ih, pow_succ]

def placeFrobeniusPerm {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) :
    Equiv.Perm (HPlace k F) :=
  ⟨HPlace.push s, HPlace.push s.inv, HPlace.inv_push s, HPlace.push_inv s⟩

theorem weightedOrbitZeta_eq_curveZeta (hZA : WeightZetaRules) (hZE : ZetaEqWeightZeta) {k F X : Type} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunField k F) (s : ConstantPreservingAut₃ k F)
    (hfin : ∀ j : ℕ, 1 ≤ j → (Function.fixedPoints ⇑(placeFrobeniusPerm s ^ j)).Finite)
    (pl : X → HPlace k F) (hpl : Function.Bijective pl)
    (ph : Equiv.Perm (Fin 1 → X)) (hph : ∀ y, pl (ph y 0) = HPlace.push s (pl (y 0)))
    (S : HDiv k F) (H : F) (hH : ∀ P : HPlace k F, S P = 0 → H ∈ P.1) (N : ℕ) (hN : 1 ≤ N)
    (w : (Fin 1 → X) → k)
    (hw : ∀ y, w y = (if S (pl (y 0)) = 0 then grdVal (pl (y 0)) H else 0) ^ N) :
    weightedOrbitZeta ph w = grdZeta s S (H ^ N) := by
  classical
  rw [hZE k F hF s (placeFrobeniusPerm s) (fun _ => rfl) S (H ^ N)]
  have hT := (hZA k (HPlace k F) (placeFrobeniusPerm s) hfin).2.2.2.2.2.1 (Fin 1 → X) ph
    (fun y => pl (y 0)) (fun P => if S P = 0 then grdVal P (H ^ N) else 0) ?_ ?_ ?_
  · rw [hT]
    congr 1
    funext y
    rw [hw y]
    simp only [Function.comp]
    split_ifs with h0
    · exact (placeValue_pow hF _ (hH _ h0) N).symm
    · exact zero_pow (M₀ := k) (Nat.one_le_iff_ne_zero.mp hN)
  · intro y y' e
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hpl.1 e
  · intro y
    exact hph y
  · intro P hP
    exact absurd ⟨fun _ => (hpl.2 P).choose, (hpl.2 P).choose_spec⟩ hP
