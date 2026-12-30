import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosAsMaximalIdeals
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.PlacesFixedByPower
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField

universe u

namespace PadicSections
namespace O
open PadicSections.B Polynomial

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem card_zeros_le_finrank_adjoin₂ {f : F} (hf0 : f ≠ 0)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k ({f} : Set F)) F]
    [FiniteDimensional (IntermediateField.adjoin k ({f} : Set F)) F]
    {W : HPlace k F} (hW : W.1.valuation f < 1) {n : ℕ} (V : Fin n → HPlace k F)
    (hV : ∀ i, (V i).1.valuation f < 1) (hinj : Function.Injective V) :
    n ≤ Module.finrank (IntermediateField.adjoin k ({f} : Set F)) F := by
  classical
  set K := IntermediateField.adjoin k ({f} : Set F)
  let I : Fin n → Ideal (integralClosure (AdjoinRegularAtZero f W) F) :=
    fun i => ZeroCentreIdeal hf0 hW (hV i)
  have hI : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    refine (Ideal.isCoprime_iff_sup_eq).2 ?_
    refine Ideal.IsMaximal.coprime_of_ne (zeroCentreIdeal_isMaximal hf0 hW (hV i))
      (zeroCentreIdeal_isMaximal hf0 hW (hV j)) fun h => hij (hinj ?_)
    exact eq_of_zeroCentreIdeal_eq hf0 hW (hV i) (hV j) h
  have hz : ∀ j, ∃ r : integralClosure (AdjoinRegularAtZero f W) F,
      ∀ i, r - (if i = j then 1 else 0) ∈ I i :=
    fun j => Ideal.exists_forall_sub_mem_ideal hI _
  choose zb hzb using hz
  let z : Fin n → F := fun j => (zb j : F)
  have hoff : ∀ i j, i ≠ j → (V i).1.valuation (z j) < 1 := by
    intro i j hij
    have := hzb j i
    rw [if_neg hij, sub_zero] at this
    exact this
  have hdiag : ∀ j, (V j).1.valuation (z j - 1) < 1 := by
    intro j
    have := hzb j j
    rw [if_pos rfl] at this
    exact this
  have hli : LinearIndependent K z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    obtain ⟨i0, -, hmax⟩ := Finset.univ.exists_max_image
      (fun i => W.1.valuation ((g i : K) : F)) ⟨i, Finset.mem_univ _⟩
    have hgi0 : ((g i0 : K) : F) ≠ 0 := by
      intro h
      have h1 := hmax i (Finset.mem_univ _)
      rw [h, map_zero] at h1
      exact hgi (by
        have h2 : W.1.valuation ((g i : K) : F) = 0 := le_antisymm h1 zero_le
        rw [Valuation.zero_iff] at h2
        exact_mod_cast h2)
    have hpos : 0 < W.1.valuation ((g i0 : K) : F) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hgi0)
    let ψ : Fin n → K := fun i => g i / g i0
    have hψF : ∀ i, ((ψ i : K) : F) = ((g i : K) : F) / ((g i0 : K) : F) := fun i => by
      simp [ψ]
    have hψW : ∀ i, ((ψ i : K) : F) ∈ W.1 := by
      intro i
      rw [← W.1.valuation_le_one_iff, hψF, map_div₀]
      exact (div_le_one₀ hpos).2 (hmax i (Finset.mem_univ _))
    have hψV : ∀ i, ((ψ i : K) : F) ∈ (V i0).1 := fun i =>
      mem_place_of_mem_adjoin_of_zeros hf0 W (V i0) hW (hV i0) (ψ i).2 (hψW i)
    have hψ0 : ((ψ i0 : K) : F) = 1 := by rw [hψF, div_self hgi0]
    have hsum : ∑ i, ((ψ i : K) : F) * z i = 0 := by
      have h1 : ∑ i, ((g i : K) : F) * z i = 0 := by
        simpa [Algebra.smul_def] using congrArg (fun y : F => y) hg
      simp_rw [hψF, div_mul_eq_mul_div, ← Finset.sum_div, h1, zero_div]
    have hmem : ∑ i, (((ψ i : K) : F) * z i - if i = i0 then 1 else 0) ∈ (V i0).max := by
      refine Submodule.sum_mem _ fun i _ => ?_
      change (V i0).1.valuation _ < 1
      by_cases h : i = i0
      · subst h
        rw [if_pos rfl, hψ0, one_mul]
        exact hdiag i
      · rw [if_neg h, sub_zero, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left'
          (((V i0).1.valuation_le_one_iff _).2 (hψV i))) (hoff i0 i (Ne.symm h))
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq' Finset.univ i0, if_pos (Finset.mem_univ _),
      zero_sub] at hmem
    change (V i0).1.valuation (-1) < 1 at hmem
    rw [Valuation.map_neg, map_one] at hmem
    exact lt_irrefl _ hmem
  simpa using hli.fintype_card_le_finrank

end
end O
end PadicSections

namespace PadicSections
namespace O
open PadicSections.B

theorem nonzeroFunctionZerosFinite_holds : NonzeroFunctionZerosFinite.{u} := by
  intro k F _ _ _ _ hF f hf0
  by_cases hc : f ∈ Set.range (algebraMap k F)
  · obtain ⟨c, rfl⟩ := hc
    have hc0 : c ≠ 0 := fun h => hf0 (by rw [h, map_zero])
    refine Set.finite_empty.subset fun V hV => ?_
    change V.1.valuation (algebraMap k F c) < 1 at hV
    rw [PadicSections.V.CPDeg1_vconst V hc0] at hV
    exact (lt_irrefl _ hV).elim
  have htr : Transcendental k f := fun halg => hc (hF.2.2 f halg)
  have := PadicSections.V.CPDeg1_alg hF htr
  have := PadicSections.Y.Fin_fd hF htr
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let N := Module.finrank (IntermediateField.adjoin k ({f} : Set F)) F + 1
  let V : Fin N → HPlace k F := fun i => (e i).1
  have hV : ∀ i, (V i).1.valuation f < 1 := fun i => (e i).2
  have hinj : Function.Injective V := by
    intro i j h
    exact Fin.ext (e.injective (Subtype.ext h))
  have := card_zeros_le_finrank_adjoin₂ hf0 (hV ⟨0, Nat.succ_pos _⟩) V hV hinj
  omega

end O
end PadicSections
