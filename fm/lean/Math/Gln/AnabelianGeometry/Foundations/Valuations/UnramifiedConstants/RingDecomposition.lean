import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.RootsOfUnityRing

namespace PadicSections
namespace G

variable {A : Type} [Field A] {p : ℕ}

abbrev SubringAdjoinFrobeniusPeriodic (p : ℕ) (S : Set A) : Subring A := Subring.closure (S ∪ FrobeniusPeriodicElements p)

def InParameterIdealUpToUnit (W : ValuationSubring A) (p : ℕ) (S : Set A) (t r : A) : Prop :=
  ∃ s ∈ SubringAdjoinFrobeniusPeriodic p S, W.valuation s = 1 ∧ ∃ r' ∈ SubringAdjoinFrobeniusPeriodic p S, s * r = t * r'

theorem inParameterIdealUpToUnit_add {W : ValuationSubring A} {S : Set A} {t x y : A}
    (hx : InParameterIdealUpToUnit W p S t x) (hy : InParameterIdealUpToUnit W p S t y) : InParameterIdealUpToUnit W p S t (x + y) := by
  obtain ⟨s1, hs1, hv1, r1, hr1, e1⟩ := hx
  obtain ⟨s2, hs2, hv2, r2, hr2, e2⟩ := hy
  refine ⟨s1 * s2, mul_mem hs1 hs2, by rw [map_mul, hv1, hv2, one_mul], s2 * r1 + s1 * r2,
    add_mem (mul_mem hs2 hr1) (mul_mem hs1 hr2), ?_⟩
  linear_combination s2 * e1 + s1 * e2

theorem inParameterIdealUpToUnit_mul {W : ValuationSubring A} {S : Set A} {t x a : A}
    (hx : InParameterIdealUpToUnit W p S t x) (ha : a ∈ SubringAdjoinFrobeniusPeriodic p S) : InParameterIdealUpToUnit W p S t (a * x) := by
  obtain ⟨s1, hs1, hv1, r1, hr1, e1⟩ := hx
  exact ⟨s1, hs1, hv1, a * r1, mul_mem ha hr1, by linear_combination a * e1⟩

theorem inParameterIdealUpToUnit_zero {W : ValuationSubring A} {S : Set A} {t : A} : InParameterIdealUpToUnit W p S t 0 :=
  ⟨1, one_mem _, map_one _, 0, zero_mem _, by ring⟩

theorem exists_frobeniusPeriodic_sub_inParameterIdeal [Fact p.Prime] [CharP A p] [IsAlgClosed A] (W : ValuationSubring A) (S : Set A) (t : A)
    (hT : ∀ u ∈ S, ∃ N : ℕ, 1 ≤ N ∧ W.valuation (u ^ (p ^ N) - u) < 1 ∧
      ∃ w ∈ S, u ^ (p ^ N) - u = t * w) (hSW : ∀ u ∈ S, u ∈ W)
    {r : A} (hr : r ∈ SubringAdjoinFrobeniusPeriodic p S) : ∃ c ∈ FrobeniusPeriodicElements p, InParameterIdealUpToUnit W p S t (r - c) := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨N, hN, hlt, w, hw, hew⟩ := hT x hx
      obtain ⟨d, hd, -, s, hs1, hs, hsm⟩ := exists_teichmuller_lift_cofactor W hN (hSW x hx) hlt
      refine ⟨d, ⟨N, hN, hd⟩, s, ?_, hs1, w, Subring.subset_closure (Or.inl hw), by rw [hs, hew]⟩
      refine Subring.closure_mono ?_ hsm
      intro y hy
      rcases hy with rfl | hy
      · exact Or.inl hx
      · exact Or.inr ⟨N, hN, hy⟩
    · exact ⟨x, hx, by rw [sub_self]; exact inParameterIdealUpToUnit_zero⟩
  | zero => exact ⟨0, zero_mem_frobeniusPeriodicElements, by rw [sub_self]; exact inParameterIdealUpToUnit_zero⟩
  | one => exact ⟨1, one_mem_frobeniusPeriodicElements, by rw [sub_self]; exact inParameterIdealUpToUnit_zero⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨c1, hc1, i1⟩ := ihx
    obtain ⟨c2, hc2, i2⟩ := ihy
    refine ⟨c1 + c2, (add_mem_and_mul_mem_frobeniusPeriodicElements hc1 hc2).1, ?_⟩
    have := inParameterIdealUpToUnit_add i1 i2
    rwa [show x - c1 + (y - c2) = x + y - (c1 + c2) by ring] at this
  | neg x hx ih =>
    obtain ⟨c1, hc1, i1⟩ := ih
    refine ⟨-c1, neg_mem_frobeniusPeriodicElements hc1, ?_⟩
    have := inParameterIdealUpToUnit_mul i1 (neg_mem (one_mem (SubringAdjoinFrobeniusPeriodic p S)))
    rwa [show -1 * (x - c1) = -x - -c1 by ring] at this
  | mul x y hx hy ihx ihy =>
    obtain ⟨c1, hc1, i1⟩ := ihx
    obtain ⟨c2, hc2, i2⟩ := ihy
    refine ⟨c1 * c2, (add_mem_and_mul_mem_frobeniusPeriodicElements hc1 hc2).2, ?_⟩
    have hc2R : c2 ∈ SubringAdjoinFrobeniusPeriodic p S := Subring.subset_closure (Or.inr hc2)
    have := inParameterIdealUpToUnit_add (inParameterIdealUpToUnit_mul i2 hx) (inParameterIdealUpToUnit_mul i1 hc2R)
    rwa [show x * (y - c2) + c2 * (x - c1) = x * y - c1 * c2 by ring] at this

end G
end PadicSections
