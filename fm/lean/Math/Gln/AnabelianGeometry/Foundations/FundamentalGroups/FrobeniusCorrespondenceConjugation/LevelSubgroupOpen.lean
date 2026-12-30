import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.ConjugateCorrespondence

noncomputable section

namespace PadicSections
namespace G
namespace LevelGroupOpen

open HE ConstantsValuationRigidity PartnerConstantSubfield

variable {p : ℕ} [hp : Fact p.Prime]

theorem kLa_finite {K : Type} [Field K] (l : ℕ) (hl : l.Prime) (D : Datum K)
    (hc : (p : D.Om) = 0) (hcf : LevelZeroConjugationFacts.AlgebraicConstantsFinite) (m b : ℕ) (s : Finset D.Om)
    (hs : Subfield.closure (s : Set D.Om) = D.Omm m) :
    Finite (levelConstantsCharP l D hc m b) := by
  have : CharP D.Om p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp.out hc)
  classical
  have hlb : 0 < l ^ b := pow_pos hl.pos b
  let s' : Finset D.Om := s ∪ (Polynomial.nthRoots (l ^ b) (1 : D.Om)).toFinset
  have hfin := hcf p D.Om s'
  have hsub : LevelConstants p l D m b ⊆
      {x | x ∈ Subfield.closure (s' : Set D.Om) ∧ ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x} := by
    intro z hz
    refine ⟨?_, hz.2⟩
    have hle : LevelCompositumField l D m b ≤ Subfield.closure (s' : Set D.Om) := by
      unfold LevelCompositumField rootsField
      refine sup_le ?_ ?_
      · rw [← hs]
        exact Subfield.closure_mono (by intro x hx; simp [s', hx])
      · refine Subfield.closure_mono ?_
        intro x hx
        have : x ∈ Polynomial.nthRoots (l ^ b) (1 : D.Om) := (Polynomial.mem_nthRoots hlb).mpr hx
        simp [s', this]
    exact hle hz.1
  exact (hfin.subset hsub).to_subtype

theorem exists_R {K : Type} [Field K] (D : Datum K) (hmono : Monotone D.R)
    (hcov : ∀ x : D.Om, ∃ i, x ∈ D.R i) (T : Set D.Om) (hT : T.Finite) :
    ∃ i0, ∀ x ∈ T, x ∈ D.R i0 := by
  classical
  let f : D.Om → ℕ := fun x => Classical.choose (hcov x)
  refine ⟨hT.toFinset.sup f, fun x hx => ?_⟩
  have h1 : x ∈ D.R (f x) := Classical.choose_spec (hcov x)
  exact hmono (Finset.le_sup (f := f) (hT.mem_toFinset.mpr hx)) h1

theorem gLa_open {K : Type} [Field K] (l : ℕ) (hl : l.Prime) (D : Datum K) (m b : ℕ)
    (hfd : FiniteDimensional K (D.Km m)) : IsOpen (GLa l D m b : Set (GK K)) := by
  classical
  have hlb : 0 < l ^ b := pow_pos hl.pos b
  have hS : {x : Cl K | x ^ (l ^ b) = 1} ⊆ (Polynomial.nthRoots (l ^ b) (1 : Cl K)).toFinset := by
    intro x hx
    simp [(Polynomial.mem_nthRoots hlb).mpr hx]
  have : Finite {x : Cl K | x ^ (l ^ b) = 1} :=
    ((Polynomial.nthRoots (l ^ b) (1 : Cl K)).toFinset.finite_toSet.subset hS).to_subtype
  have : FiniteDimensional K (adjRoots (K := K) l b) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact IntermediateField.fixingSubgroup_isOpen _

end LevelGroupOpen
end G
end PadicSections

end
