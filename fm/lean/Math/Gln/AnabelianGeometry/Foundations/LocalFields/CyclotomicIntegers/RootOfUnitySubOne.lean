import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.LocalRing

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicUniformizerCandidate

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm CyclotomicIntegersUnits CyclotomicIntegersLocal

variable (l : ℕ) [Fact l.Prime]

theorem frob {R : Type*} [CommRing R] (hl : (l : R) = 0) (f : ℕ) :
    ∃ F : R →+* R, ∀ x, F x = x ^ (l ^ f) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨RingHom.id R, fun x => Subsingleton.elim _ _⟩
  · have : CharP R l := (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 hl
    exact ⟨iterateFrobenius R l f, fun x => rfl⟩

def Dvd (N : ℕ) (p z : PadicAlgCl l) : Prop := ∃ y ∈ PadicCyclotomicIntegers l N, z = p * y

theorem natCast_mem (N n : ℕ) : (n : PadicAlgCl l) ∈ PadicCyclotomicIntegers l N := _root_.natCast_mem (PadicCyclotomicIntegers l N) n

theorem root_mem {N : ℕ} {x : PadicAlgCl l} (hx : x ^ N = 1) : x ∈ PadicCyclotomicIntegers l N :=
  Subring.subset_closure (Or.inr hx)

theorem norm_l_lt : ‖(l : PadicAlgCl l)‖ < 1 := by
  have h : ((l : ℚ_[l]) : PadicAlgCl l) = (l : PadicAlgCl l) := map_natCast _ l
  rw [← h, PadicAlgCl.norm_extends, Padic.norm_p]
  have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this

theorem l_dvd {N a : ℕ} (ha : 1 ≤ a) {η : PadicAlgCl l} (hη : IsPrimitiveRoot η (l ^ a))
    (hηN : η ^ N = 1) : Dvd l N (η - 1) (l : PadicAlgCl l) := by
  have hl := (Fact.out : l.Prime)
  set ε := η ^ (l ^ (a - 1)) with hε
  have hεp : IsPrimitiveRoot ε l := by
    apply hη.pow (pow_pos hl.pos _)
    rw [← pow_succ]; congr 1; omega
  have hgeom : ∑ j ∈ Finset.range l, ε ^ j = 0 := hεp.geom_sum_eq_zero hl.one_lt
  have hsum : (l : PadicAlgCl l) = ∑ j ∈ Finset.range l, (1 - ε ^ j) := by
    rw [Finset.sum_sub_distrib, hgeom, sub_zero]; simp
  refine ⟨∑ j ∈ Finset.range l, -(∑ i ∈ Finset.range (l ^ (a - 1) * j), η ^ i), ?_, ?_⟩
  · refine Subring.sum_mem _ fun j _ => Subring.neg_mem _ (Subring.sum_mem _ fun i _ => ?_)
    exact Subring.pow_mem _ (root_mem l hηN) _
  · rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hε, ← pow_mul, mul_neg, mul_comm (η - 1), geom_sum_mul, mul_comm (l ^ (a - 1)) j]
    ring

theorem norm_sub_one_lt {N a : ℕ} (hN : 1 ≤ N) {η : PadicAlgCl l} (hηa : η ^ (l ^ a) = 1)
    (hηN : η ^ N = 1) : ‖η - 1‖ < 1 := by
  set R := PadicCyclotomicIntegers l N ⧸ Ideal.span {((l : ℕ) : PadicCyclotomicIntegers l N)}
  have hl0 : ((l : ℕ) : R) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  obtain ⟨F, hF⟩ := frob l hl0 a
  set e : PadicCyclotomicIntegers l N := ⟨η - 1, Subring.sub_mem _ (root_mem l hηN) (Subring.one_mem _)⟩
  set η' : PadicCyclotomicIntegers l N := ⟨η, root_mem l hηN⟩
  have he : e = η' - 1 := rfl
  have hη' : η' ^ (l ^ a) = 1 := Subtype.ext (by simp [η', hηa])
  have h0 : Ideal.Quotient.mk (Ideal.span {((l : ℕ) : PadicCyclotomicIntegers l N)}) (e ^ (l ^ a)) = 0 := by
    rw [map_pow, ← hF, he, map_sub, map_sub, map_one, map_one, hF, ← map_pow, hη', map_one,
      sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hn : ‖η - 1‖ ^ (l ^ a) = ‖(c : PadicAlgCl l)‖ * ‖(l : PadicAlgCl l)‖ := by
    rw [← norm_pow, ← norm_mul]
    have := congrArg Subtype.val hc
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at this
    rw [this]
  have hle : ‖η - 1‖ ^ (l ^ a) < 1 := by
    rw [hn]
    calc ‖(c : PadicAlgCl l)‖ * ‖(l : PadicAlgCl l)‖ ≤ 1 * ‖(l : PadicAlgCl l)‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one l hN c.2) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_l_lt l
  by_contra hge
  exact absurd hle (not_lt.2 (one_le_pow₀ (not_lt.1 hge)))

end CyclotomicUniformizerCandidate
end G
end PadicSections
