import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open HE

theorem existsUnique_powerResidue_mem_rootsField (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (_hK : B.IsFunField ka K) (D : Datum K)
    (hR : DensityEvaluationRootConditions p l D) (m b : ℕ) (be : D.Om) (hbe : be ∈ LevelCompositumField l D m b) (i : ℕ) (hbi : be ∈ D.R i)
    (hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i) :
    AA D fun u => EvaluationClauseAt p D i u ∧ ∀ ph ∈ GLa l D m b, ∀ n, Fr p ph u n →
      (Qb l D b - 1) ∣ (p ^ n - 1) ∧ ∃! z, z ∈ rootsField D.Om l b ∧
        D.ev i u z = D.ev i u be ^ ((p ^ n - 1) / (Qb l D b - 1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  obtain ⟨S, hS, h⟩ := almostAll_evaluationClauseAt p D hR.2.2.1 i
  exact ⟨S, hS, fun u hu hb => ⟨h u hu hb, fun ph hph n hF =>
    dvd_and_exists_ev_eq_pow_at_frobenius hl hpl hR.2.1 (h u hu hb) hFb hph hF hbe hbi⟩⟩

end G
end PadicSections
