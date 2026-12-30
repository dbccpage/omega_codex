import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPermutationProof

open KummerReductionSourceData

theorem frobPerm_holds : PadicSections.G.GeoOfTrS.FrobPerm := by
  intro p _ k K _ _ _ _ _ om S Qm j b
  classical
  letI := Fintype.ofFinite k
  haveI : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  have hq : Nat.card k = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hn]
  let e : AlgebraicClosure k ≃+* AlgebraicClosure k :=
    iterateFrobeniusEquiv (AlgebraicClosure k) p ((n : ℕ) * j)
  have he : ∀ y, e y = y ^ (Nat.card k ^ j) := by
    intro y
    simp only [e, iterateFrobeniusEquiv_apply, iterateFrobenius_def, hq, ← pow_mul]
  have hk : ∀ a : k, e (algebraMap k (AlgebraicClosure k) a) = algebraMap k (AlgebraicClosure k) a := by
    intro a
    rw [he, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  have hk' : ∀ a : k, e.symm (algebraMap k (AlgebraicClosure k) a) =
      algebraMap k (AlgebraicClosure k) a := by
    intro a
    rw [RingEquiv.symm_apply_eq, hk]
  let φ : (Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k) →
      (Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k) :=
    fun x => ⟨x.1, (e : AlgebraicClosure k →+* AlgebraicClosure k).comp x.2⟩
  let ψ : (Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k) →
      (Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k) :=
    fun x => ⟨x.1, (e.symm : AlgebraicClosure k →+* AlgebraicClosure k).comp x.2⟩
  have hφ : Set.MapsTo φ (Pts (K := K) k S Qm) (Pts (K := K) k S Qm) := by
    rintro ⟨v, g⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun a => ?_, fun y => ?_⟩
    · change e (g (resid v (algebraMap k K a))) = _
      rw [h3 a, hk]
    · change e (g y) ^ Qm = e (g y)
      rw [← map_pow, h4 y]
  have hψ : Set.MapsTo ψ (Pts (K := K) k S Qm) (Pts (K := K) k S Qm) := by
    rintro ⟨v, g⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun a => ?_, fun y => ?_⟩
    · change e.symm (g (resid v (algebraMap k K a))) = _
      rw [h3 a, hk']
    · change e.symm (g y) ^ Qm = e.symm (g y)
      rw [← map_pow, h4 y]
  have hinv : Set.InvOn ψ φ (Pts (K := K) k S Qm) (Pts (K := K) k S Qm) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v, g⟩ -
      simp only [φ, ψ]
      congr 1
      ext y
      simp
    · rintro ⟨v, g⟩ -
      simp only [φ, ψ]
      congr 1
      ext y
      simp
  have hbij := hinv.bijOn hφ hψ
  refine finsum_mem_eq_of_bijOn φ hbij ?_
  rintro ⟨v, g⟩ -
  change om.om (g (resid v b) ^ (Nat.card k ^ j)) = om.om (e (g (resid v b)))
  rw [he]

end FrobeniusPermutationProof
end G
end PadicSections
