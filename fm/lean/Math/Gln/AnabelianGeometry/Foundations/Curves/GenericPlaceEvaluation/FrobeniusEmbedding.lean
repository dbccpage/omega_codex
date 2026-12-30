import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.PlacesExist
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTwistEmbedding

open PadicSections.B PadicSections.V

variable {k K Om : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]

def xiR (s : ConstantPreservingAut₃ k K) (p d : ℕ) [ExpChar Om p] : K →+* Om :=
  (iterateFrobenius Om p d).comp ((algebraMap K Om).comp s.σ.symm.toRingHom)

theorem xiR_apply (s : ConstantPreservingAut₃ k K) (p d : ℕ) [ExpChar Om p] (a : K) :
    xiR s p d a = algebraMap K Om (s.σ.symm a) ^ (p ^ d) := rfl

theorem xiR_algebraMap [Algebra k Om] [IsScalarTower k K Om] (s : ConstantPreservingAut₃ k K) (p d : ℕ) [ExpChar Om p]
    (hs : ∀ a : k, s.σ (algebraMap k K a) = algebraMap k K a ^ (p ^ d)) (c : k) :
    xiR s p d (algebraMap k K c) = algebraMap k Om c := by
  obtain ⟨c', hc'⟩ := s.keep_symm c
  have h1 : s.σ (s.σ.symm (algebraMap k K c)) = algebraMap k K c := s.σ.apply_symm_apply _
  rw [hc', hs] at h1
  rw [xiR_apply, hc', ← map_pow (algebraMap K Om), h1, IsScalarTower.algebraMap_apply k K Om]

theorem xiR_isAlgebraic [halg : Algebra.IsAlgebraic K Om] (s : ConstantPreservingAut₃ k K) (p d : ℕ) [ExpChar Om p] :
    @Algebra.IsAlgebraic K Om _ _ (xiR s p d).toAlgebra := by
  refine @Algebra.IsAlgebraic.mk K Om _ _ (xiR s p d).toAlgebra (fun ω => ?_)
  obtain ⟨p0, hp0ne, hp0⟩ := halg.isAlgebraic ω
  refine ⟨Polynomial.expand K (p ^ d) (p0.map s.σ.toRingHom),
    (Polynomial.expand_eq_zero (pow_pos (expChar_pos Om p) d)).not.mpr
      (Polynomial.map_ne_zero hp0ne), ?_⟩
  rw [@Polynomial.expand_aeval K _ Om _ (xiR s p d).toAlgebra (p ^ d) _ ω]
  show Polynomial.eval₂ (xiR s p d) (ω ^ p ^ d) (p0.map s.σ.toRingHom) = 0
  rw [Polynomial.eval₂_map]
  have hc : (xiR s p d).comp s.σ.toRingHom = (iterateFrobenius Om p d).comp (algebraMap K Om) := by
    ext a
    simp [xiR_apply, iterateFrobenius_def]
  rw [hc]
  have h2 : Polynomial.eval₂ ((iterateFrobenius Om p d).comp (algebraMap K Om))
      (iterateFrobenius Om p d ω) p0 = 0 := by
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp0, map_zero]
  exact h2

variable [Algebra k Om] [IsScalarTower k K Om]

theorem exists_place_valuation_sub_embedding_lt_one {F : Type} [Field F] [Algebra Om F] [Algebra K F] (hB : IsBaseChangeFunctionField k K Om F)
    (xi : K →+* Om) (hxik : ∀ c : k, xi (algebraMap k K c) = algebraMap k Om c)
    (hAlg : @Algebra.IsAlgebraic K Om _ _ xi.toAlgebra) :
    ∃ P : HPlace Om F, ∀ a : K,
      P.1.valuation (algebraMap K F a - algebraMap Om F (xi a)) < 1 := by
  letI : Algebra K Om := xi.toAlgebra
  haveI : IsScalarTower k K Om := IsScalarTower.of_algebraMap_eq (fun c => (hxik c).symm)
  have hB' : IsBaseChangeFunctionField k K Om F := ⟨hB.1, hB.2.1, hB.2.2.1, hAlg, hB.2.2.2.2⟩
  obtain ⟨-, P, hP⟩ := constant_and_generic_places_exist k K Om F hB'
  exact ⟨P, hP⟩

theorem O_ex (hk : IsAlgClosed k) (hL : IsFunField k K) (hA : IsAlgClosed Om)
    (xi : K →+* Om) (hxik : ∀ c : k, xi (algebraMap k K c) = algebraMap k Om c)
    (hAlg : @Algebra.IsAlgebraic K Om _ _ xi.toAlgebra) (P1 : HPlace k K) :
    ∃ O : ValuationSubring Om, O.comap xi = P1.1 ∧ IsClosedEquicharRankOneValuedField Om O ∧
      (∀ c : k, algebraMap k Om c ∈ O) ∧
      ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
        IsLocalRing.residue O ⟨_, h⟩ = b := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₆ xi P1.1
  letI : Algebra K Om := xi.toAlgebra
  haveI : IsScalarTower k K Om := IsScalarTower.of_algebraMap_eq (fun c => (hxik c).symm)
  exact ⟨O, hO, rank_one_over_place k K Om hk hL hA hAlg O P1 hO⟩

end FrobeniusTwistEmbedding
end G
end PadicSections
