import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.UniqueModInertia

noncomputable section

namespace PadicSections
namespace G
namespace InertiaFrobeniusProduct

open B HR AffineCurveCorrespondences TrivialZeroRoots

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem one (w : ValuationSubring (HE.Cl K)) : HE.InertAt (1 : HE.GK K) w :=
  ⟨fun _ => Iff.rfl, fun a _ => by
    show w.valuation (a - a) < 1
    rw [sub_self, Valuation.map_zero]; exact zero_lt_one⟩

omit [Fact p.Prime] [CharP K p] in
theorem mul {i j : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hi : HE.InertAt i w) (hj : HE.InertAt j w) :
    HE.InertAt (i * j) w := by
  have hmul : ∀ x, (i * j) x = i (j x) := fun x => rfl
  refine ⟨fun x => by rw [hmul, hi.1, hj.1], fun a ha => ?_⟩
  rw [hmul]
  have e : i (j a) - a = (i (j a) - j a) + (j a - a) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.valuation.map_add _ _) (max_lt (hi.2 _ ((hj.1 a).2 ha)) (hj.2 a ha))

omit [Fact p.Prime] [CharP K p] in
theorem inv {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hi : HE.InertAt i w) : HE.InertAt i⁻¹ w := by
  have hii : ∀ x, i (i⁻¹ x) = x := fun x => by simp
  have hinv : ∀ x, i⁻¹ x ∈ w ↔ x ∈ w := fun x => by
    have := hi.1 (i⁻¹ x); rw [hii] at this; exact this.symm
  refine ⟨hinv, fun a ha => ?_⟩
  have h := hi.2 _ ((hinv a).2 ha)
  rw [hii] at h
  rw [← Valuation.map_neg, neg_sub]; exact h

theorem fr_mul {g i : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hg : HE.Fr p g w n) (hi : HE.InertAt i w) :
    HE.Fr p (g * i) w n := by
  haveI := FrobeniusDegreeAndResidue.charP_closure (K := K) p
  have hmul : ∀ x, (g * i) x = g (i x) := fun x => rfl
  refine ⟨hg.1, fun x => by rw [hmul, hg.2.1, hi.1], fun a ha => ?_⟩
  rw [hmul]
  have hb : i a ∈ w := (hi.1 a).2 ha
  have e : g (i a) - a ^ p ^ n = (g (i a) - i a ^ p ^ n) + (i a - a) ^ p ^ n := by
    rw [sub_pow_char_pow]; ring
  rw [e]
  refine lt_of_le_of_lt (w.valuation.map_add _ _) (max_lt (hg.2.2 _ hb) ?_)
  rw [Valuation.map_pow]
  exact pow_lt_one₀ zero_le (hi.2 a ha) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

omit [Fact p.Prime] [CharP K p] in
theorem mul_fr {g i : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hg : HE.Fr p g w n) (hi : HE.InertAt i w) :
    HE.Fr p (i * g) w n := by
  have hmul : ∀ x, (i * g) x = i (g x) := fun x => rfl
  refine ⟨hg.1, fun x => by rw [hmul, hi.1, hg.2.1], fun a ha => ?_⟩
  rw [hmul]
  have hb : g a ∈ w := (hg.2.1 a).2 ha
  have e : i (g a) - a ^ p ^ n = (i (g a) - g a) + (g a - a ^ p ^ n) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.valuation.map_add _ _) (max_lt (hi.2 _ hb) (hg.2.2 a ha))

end InertiaFrobeniusProduct
end G
end PadicSections
