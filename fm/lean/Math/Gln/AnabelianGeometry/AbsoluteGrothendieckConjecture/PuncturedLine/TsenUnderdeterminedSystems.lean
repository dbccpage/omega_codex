import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

namespace AbsoluteGrothendieck.PuncturedLineInertia.UnderdeterminedSystems
open MvPolynomial

theorem height_vanishingIdeal_singleton_le_card {k : Type} [Field k] [IsAlgClosed k] {ι σ : Type} [Fintype ι] [Fintype σ]
    (g : ι → MvPolynomial σ k) (x : σ → k) (h : ∀ y : σ → k, (∀ i : ι, eval y (g i) = 0) ↔ y = x) :
    (vanishingIdeal k ({x} : Set (σ → k))).height ≤ Fintype.card ι := by
  classical
  have h1 : zeroLocus k (Ideal.span ((Finset.univ.image g : Finset (MvPolynomial σ k)) : Set (MvPolynomial σ k))) = {x} := by
    rw [zeroLocus_span]
    ext y
    rw [Set.mem_singleton_iff, ← h y]
    simp [aeval_eq_eval]
  have h2 := vanishingIdeal_zeroLocus_eq_radical (K := k)
    (Ideal.span ((Finset.univ.image g : Finset (MvPolynomial σ k)) : Set (MvPolynomial σ k)))
  rw [h1] at h2
  have h3 : vanishingIdeal k ({x} : Set (σ → k)) ∈
      (Ideal.span ((Finset.univ.image g : Finset (MvPolynomial σ k)) : Set (MvPolynomial σ k))).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, ← h2, Ideal.minimalPrimes_eq_subsingleton_self]
    rfl
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset h3).trans ?_
  exact_mod_cast Finset.card_image_le

theorem tsen_underdetermined_existsNontrivialSolution : TsenBaseNontrivialSolution := by
  intro k _ _ ι σ _ _ f hc h0
  by_contra hn
  have hz : ∀ y : σ → k, (∀ i : ι, eval y (f i) = 0) ↔ y = 0 := fun y =>
    ⟨fun hy => by_contra fun h => hn ⟨y, h, hy⟩, fun hy i => by rw [hy, eval_zero]; exact h0 i⟩
  have hd : ringKrullDim (MvPolynomial σ k) ≤ ((Fintype.card ι : ℕ∞) : WithBot ℕ∞) := by
    refine (ringKrullDim_le_iff_isMaximal_height_le _).2 fun m hm => ?_
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
    refine WithBot.coe_le_coe.2 (height_vanishingIdeal_singleton_le_card (fun i => bind₁ (fun s => X s - C (x s)) (f i)) x fun y => ?_)
    rw [← sub_eq_zero, ← hz]
    refine forall_congr' fun i => ?_
    have : eval y (bind₁ (fun s => X s - C (x s)) (f i)) = eval (y - x) (f i) := by
      rw [← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
      congr 2
      ext s
      simp
    rw [this]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at hd
  exact absurd (by exact_mod_cast hd) (not_le.2 hc)

end AbsoluteGrothendieck.PuncturedLineInertia.UnderdeterminedSystems
