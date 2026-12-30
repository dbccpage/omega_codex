import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionOfConstants

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem sum_const_mul_mem_and_valuation_eq_one [IsAlgClosed k] (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L)
    (hw : w ≠ ⊤) (htr : Algebra.trdeg k κ = 1)
    (hu : u.comap (algebraMap κ F) = w) (hloc : IsLocalHom rd)
    (hL : ∀ f : L, ∃ h : algebraMap L F f ∈ u, rd ⟨_, h⟩ = f)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    {ι : Type} (b : Module.Basis ι k L) (s : Finset ι) (c : ι → κ) (hs : s.Nonempty)
    (hc : ∀ i ∈ s, w.valuation (c i) = 1) :
    (∑ i ∈ s, algebraMap κ F (c i) * algebraMap L F (b i)) ∈ u ∧
      u.valuation (∑ i ∈ s, algebraMap κ F (c i) * algebraMap L F (b i)) = 1 := by
  have hk : ∀ a : k, algebraMap k κ a ∈ w := by
    intro a
    rw [← hu, ValuationSubring.mem_comap, ← hcomp]
    exact (hL _).1
  have hcw : ∀ i ∈ s, c i ∈ w := fun i hi => (w.valuation_le_one_iff _).1 (hc i hi).le
  have hex : ∀ i, ∃ e : k, i ∈ s → w.valuation (c i - algebraMap k κ e) < 1 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨e, he⟩ := exists_valuation_sub_const_lt_one_of_trdeg_one w hw hk htr (c i) (hcw i hi)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using hex
  have hcu : ∀ i ∈ s, algebraMap κ F (c i) ∈ u := by
    intro i hi
    have := hcw i hi
    rw [← hu] at this
    exact this
  have hbu : ∀ i, algebraMap L F (b i) ∈ u := fun i => (hL _).1
  set Pu : u := ∑ i ∈ s.attach, (⟨_, hcu i.1 i.2⟩ : u) * ⟨_, hbu i.1⟩ with hPu
  have hP : (Pu : F) = ∑ i ∈ s, algebraMap κ F (c i) * algebraMap L F (b i) := by
    rw [hPu]
    push_cast
    exact Finset.sum_attach s (fun i => algebraMap κ F (c i) * algebraMap L F (b i))
  have hrd : rd Pu = ∑ i ∈ s, algebraMap k L (e i) * b i := by
    rw [hPu, map_sum]
    rw [← Finset.sum_attach s (fun i => algebraMap k L (e i) * b i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, rd_algebraMap_eq_of_valuation_sub_lt_one w u rd hu hloc hL hcomp (c i.1) (hcu i.1 i.2) (e i.1) (he i.1 i.2)]
    obtain ⟨h, hh⟩ := hL (b i.1)
    rw [hh]
  have hne : rd Pu ≠ 0 := by
    intro h0
    rw [hrd] at h0
    obtain ⟨i, hi⟩ := hs
    have h0' : ∑ j ∈ s, e j • b j = 0 := by simpa [Algebra.smul_def] using h0
    have hei := linearIndependent_iff'.1 b.linearIndependent s e h0' i hi
    have := he i hi
    rw [hei, map_zero, sub_zero, hc i hi] at this
    exact lt_irrefl _ this
  have hunit : IsUnit Pu := (isUnit_map_iff rd Pu).1 (Ne.isUnit hne)
  have hv := (u.valuation_eq_one_iff Pu).1 hunit
  rw [hP] at hv
  exact ⟨hP ▸ Pu.2, hv⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
