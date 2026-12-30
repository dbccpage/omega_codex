import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.EvaluationFrobeniusFixed
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.PolynomialEvaluation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace ValueAtFrobenius

open HE Polynomial

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem value_at_frobenius_X_sub_C (hp : p.Prime) [CharP (Cl K) p] (hO : OmAx l D) {m b i : ℕ} {be : D.Om}
    (hbe : be ∈ LevelCompositumField l D m b) (hbi : be ∈ D.R i) (hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i)
    {u : ValuationSubring (Cl K)} (G : EvaluationClauseAt p D i u) {Th : GK K → ℂ}
    {om : (rootsField D.Om l b)ˣ →* ℂˣ}
    (hA : ∀ g ∈ GLa l D m b, ∀ n, Fr p g u n →
      ∀ e, IsFactorialSplittingExponent p (X - C be : Polynomial D.Om).natDegree (Qb l D b) e →
      ∀ z : Cl K → (rootsField D.Om l b)ˣ,
        (∀ x ∈ EvaluatedRootsInFiniteField p D i u (X - C be) (n * e), D.ev i u ((z x : rootsField D.Om l b) : D.Om) =
          ((evPoly D i u X).eval x) ^ ((p ^ (n * e) - 1) / (Qb l D b - 1))) →
        Th g = ∑ᶠ x ∈ EvaluatedRootsInFiniteField p D i u (X - C be) (n * e), ((om (z x) : ℂˣ) : ℂ))
    {ph : GK K} (hph : ph ∈ GLa l D m b) {n : ℕ} (hF : Fr p ph u n)
    (zu : (rootsField D.Om l b)ˣ)
    (hz : D.ev i u ((zu : rootsField D.Om l b) : D.Om) =
      D.ev i u be ^ ((p ^ n - 1) / (Qb l D b - 1))) :
    Th ph = ((om zu : ℂˣ) : ℂ) := by
  have hfix := frobenius_fixes_compositum hO G hFb hph hF be hbe
  have hc : D.ev i u be ∈ kSet (K := K) p := G.2.2.1 be hbi
  have hy : (D.ev i u be) ^ (p ^ n) = D.ev i u be := by
    rw [← FrobeniusOnRoots.fr_const hp hF hc]
    exact frobenius_fixes_ev_of_smul_eq G hF hbi hfix
  have hX : EvaluatedRootsInFiniteField p D i u (X - C be) (n * 1) = {D.ev i u be} := by
    ext x
    simp only [EvaluatedRootsInFiniteField, Set.mem_setOf_eq, Set.mem_singleton_iff, mul_one]
    rw [LinearPolyEvaluation.eval_lin G hbi]
    constructor
    · rintro ⟨-, h⟩; exact sub_eq_zero.mp h
    · rintro rfl; exact ⟨hy, sub_self _⟩
  have hg : IsFactorialSplittingExponent p (X - C be : Polynomial D.Om).natDegree (Qb l D b) 1 := by
    rw [natDegree_X_sub_C]
    refine ⟨le_refl _, by simp, rfl⟩
  have h1 := hA ph hph n hF 1 hg (fun _ => zu) (by
    intro x hx
    rw [hX] at hx
    rw [Set.mem_singleton_iff.mp hx, LinearPolyEvaluation.eval_X G, mul_one]
    exact hz)
  rw [h1, hX, finsum_mem_singleton]

end ValueAtFrobenius
end G
end PadicSections
