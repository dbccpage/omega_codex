import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.ArtinRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.Basic
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.TensorDerivation
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusRelation.TopCoefficient
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisCoordinates

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z TensorProduct

theorem linearIndependent_pow_char_of_perfect {k F : Type} [Field k] [Field F] [Algebra k F] (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP F p] [PerfectRing k p] {n : ℕ} (φ : Fin n → F) (hφ : LinearIndependent k φ) :
    LinearIndependent k (fun j => φ j ^ p) := by
  rw [Fintype.linearIndependent_iff] at hφ ⊢
  intro c hc i
  set b : Fin n → k := fun j => (frobeniusEquiv k p).symm (c j) with hbdef
  have hb : ∀ j, b j ^ p = c j := fun j => by
    rw [hbdef]; exact frobenius_apply_frobeniusEquiv_symm k p (c j)
  have h1 : (∑ j, b j • φ j) ^ p = 0 := by
    rw [sum_pow_char]
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, hb]
  have h2 := hφ b (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h1) i
  rw [← hb i, h2, zero_pow (Fact.out : p.Prime).ne_zero]

end G
end PadicSections
