import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.InvariantStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace ResidueEmbeddingOfPlace

open GenusZeroSpecialisation HR MoebiusChainField SpecialisationDatum SpecialisationGaussData RootLiftingAlongResidue MoebiusPointInjective

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def J (P : Pre l a u) (x : P.w) : AlgebraicClosure (RatFunc (ClosureResidueField u)) := P.j (IsLocalRing.residue P.w x)

theorem memW (P : Pre l a u) (f : Polynomial (HE.Cl K)) (hf : ∀ m, f.coeff m ∈ u) :
    algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (algebraMap _ _ f) ∈ P.w := by
  have h1 : algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) f ∈ P.Ot := (P.gauss f).2 hf
  rw [← P.wOver] at h1
  exact h1

theorem cMem (P : Pre l a u) (c : HE.Cl K) (hc : c ∈ u) : cM l a c ∈ P.w := by
  have := memW P (Polynomial.C c) (by
    intro m
    rw [Polynomial.coeff_C]
    split_ifs
    · exact hc
    · exact u.zero_mem)
  rw [RatFunc.algebraMap_C] at this
  unfold cM
  rw [RatFunc.algebraMap_eq_C]
  exact this

theorem tMem (P : Pre l a u) : tM l a ∈ P.w := by
  have := memW P Polynomial.X (by
    intro m
    rw [Polynomial.coeff_X]
    split_ifs
    · exact u.one_mem
    · exact u.zero_mem)
  rw [RatFunc.algebraMap_X] at this
  exact this

theorem residueImage_const (P : Pre l a u) (c : HE.Cl K) (hc : c ∈ u) :
    J P ⟨cM l a c, cMem P c hc⟩ = algebraMap (ClosureResidueField u) _ (res u c hc) := by
  unfold J
  rw [P.jC c hc (cMem P c hc), ← IsScalarTower.algebraMap_apply]

theorem residueImage_eq_ratFunc_X (P : Pre l a u) :
    J P ⟨tM l a, tMem P⟩ = algebraMap (RatFunc (ClosureResidueField u)) _ RatFunc.X := P.jT (tMem P)

theorem coe_cM_eq_algebraMap (c : HE.Cl K) :
    ((cM l a c : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) = algebraMap (HE.Cl K) _ c := by
  unfold cM
  exact (IsScalarTower.algebraMap_apply (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) c).symm

theorem coe_tM_eq_algebraMap_X :
    ((tM l a : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) =
      algebraMap (RatFunc (HE.Cl K)) _ RatFunc.X := by
  rfl

theorem residueImage_mul (P : Pre l a u) (x y : P.w) : J P (x * y) = J P x * J P y := by
  unfold J; rw [map_mul, map_mul]

theorem residueImage_sub (P : Pre l a u) (x y : P.w) : J P (x - y) = J P x - J P y := by
  unfold J; rw [map_sub, map_sub]

theorem residue_embedding_map_pow (P : Pre l a u) (x : P.w) (m : ℕ) : J P (x ^ m) = J P x ^ m := by
  unfold J; rw [map_pow, map_pow]

theorem wInv (P : Pre l a u) (x : P.w) (h : J P x ≠ 0) :
    ∃ v : P.w, ((v : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) =
      ((x : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K)))⁻¹ ∧ J P v = (J P x)⁻¹ := by
  have h0 : IsLocalRing.residue P.w x ≠ 0 := by
    intro e; apply h; unfold J; rw [e, map_zero]
  obtain ⟨v, hv⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h0).exists_right_inv
  refine ⟨v, ?_, ?_⟩
  · have : ((x : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) * ((v : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) = 1 := by
      have := congrArg (fun z : P.w => ((z : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K)))) hv
      simpa using this
    exact eq_inv_of_mul_eq_one_right this
  · have := congrArg (J P) hv
    rw [residueImage_mul] at this
    have h1 : J P 1 = 1 := by unfold J; rw [map_one, map_one]
    rw [h1] at this
    exact eq_inv_of_mul_eq_one_right this

end ResidueEmbeddingOfPlace
end G
end PadicSections
