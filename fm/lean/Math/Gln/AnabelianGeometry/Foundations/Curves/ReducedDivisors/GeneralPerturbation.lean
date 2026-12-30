import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.GeneralFunction
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.ExactFormRegular
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.ShiftedOrders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.RiemannRoch
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DivisorExistence

namespace PadicSections
namespace G

open B O V

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem SaMFin_sub1 (u : F) : {ε : k | 1 + algebraMap k F ε * u = 0}.Subsingleton := by
  intro a ha b hb
  simp only [Set.mem_ofPred_eq] at ha hb
  by_contra hne
  have e : algebraMap k F (a - b) * u = 0 := by
    rw [map_sub, sub_mul]; linear_combination ha - hb
  rcases mul_eq_zero.1 e with e | e
  · exact hne (sub_eq_zero.1 ((algebraMap k F).injective (by rw [e, map_zero])))
  · rw [e, mul_zero, add_zero] at ha; exact one_ne_zero ha

private theorem SaMFin_sub2 (W : HPlace k F) (u : F) :
    {ε : k | W.1.valuation (1 + algebraMap k F ε * u) < 1}.Subsingleton := by
  intro a ha b hb
  simp only [Set.mem_ofPred_eq] at ha hb
  by_contra hne
  have h1 : W.1.valuation (algebraMap k F (a - b) * u) < 1 := by
    have : algebraMap k F (a - b) * u =
        (1 + algebraMap k F a * u) - (1 + algebraMap k F b * u) := by
      rw [map_sub]; ring
    rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)
  rw [map_mul, place_valuation_algebraMap_eq_one₁₃ W (sub_ne_zero.2 hne), one_mul] at h1
  have h2 : W.1.valuation (algebraMap k F a * u) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (W.2.1 a))) h1
  have h3 : W.1.valuation (1 : F) < 1 := by
    have : (1 : F) = (1 + algebraMap k F a * u) - algebraMap k F a * u := by ring
    rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha h2)
  simp at h3

end

theorem finitelyManyBadPerturbations_holds : FinitelyManyBadPerturbations := by
  intro p k F _ _ _ _ _ hp hp2 hFb hFF B₁ u e hB₁ hu he1 he2 hfin B hB hle
  classical
  set S : Finset (HPlace k F) := (B - B₁).support with hS
  set T : Set k := ExactPerturbationValues B₁ u e ∪ {ε | 1 + algebraMap k F ε * u = 0} ∪
    ⋃ w ∈ S, {ε : k | w.1.valuation (1 + algebraMap k F ε * u) < 1} with hTdef
  have hT : T.Finite := by
    refine (hfin.union (SaMFin_sub1 u).finite).union ?_
    exact Set.Finite.biUnion S.finite_toSet fun w _ => (SaMFin_sub2 w u).finite
  obtain ⟨ε, hε⟩ := hT.infinite_compl.nonempty
  simp only [hTdef, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists,
    Set.mem_ofPred_eq] at hε
  obtain ⟨⟨hεbad, hε0⟩, hεw⟩ := hε
  have huL : InL B₁ u := (CPMove_mem B₁ u).1 hu
  obtain ⟨Df, hDf⟩ := H.exists_divisor_of_ne_zero k F hFF _ hε0
  have h1L : (1 : F) ∈ LSp B₁ := (CPMove_mem B₁ 1).2 fun V t ht => by
    rw [map_one]
    have h0 : (0 : ℤ) ≤ B₁ V := hB₁.1 V
    have := (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V ht) ht.1 (a := 0) (b := -(B₁ V))).2 (by omega)
    simpa using this
  have hfL : 1 + algebraMap k F ε * u ∈ LSp B := by
    apply Y.riemannRochSpace_mono₁₀ hle
    have := Submodule.add_mem _ h1L (Submodule.smul_mem _ ε hu)
    rwa [Algebra.smul_def] at this
  refine ⟨_, Df, hε0, hfL, hDf, ?_⟩
  rintro ⟨g, hg0, hgF⟩
  apply hεbad
  have hfe : (1 + algebraMap k F ε * u) ^ e ≠ 0 := pow_ne_zero _ hε0
  refine ⟨((1 + algebraMap k F ε * u) ^ e)⁻¹ • dd (k := k) g, Submodule.subset_span ?_,
    smul_ne_zero (inv_ne_zero hfe) hg0, g, ?_⟩
  · intro V t ht
    obtain ⟨h, hgh, hv⟩ := hgF V t ht
    refine ⟨((1 + algebraMap k F ε * u) ^ e)⁻¹ * h, by rw [hgh, smul_smul], ?_⟩
    have hγ := Voc_unif_ne_zero V ht
    simp only [Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply,
      smul_eq_mul, neg_neg] at hv
    rw [map_mul, map_inv₀, map_pow, hDf V t ht, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
    by_cases hVB : B V = B₁ V
    · calc V.1.valuation t ^ (-(Df V * (e : ℤ))) * V.1.valuation h
          ≤ V.1.valuation t ^ (-(Df V * (e : ℤ))) *
              V.1.valuation t ^ ((e : ℤ) * (Df V + B V) - ((e + 1 : ℕ) : ℤ) * B V) :=
            by gcongr
        _ = V.1.valuation t ^ (-(B₁ V)) := by
            rw [← zpow_add₀ hγ]; congr 1; rw [← hVB]; push_cast; ring
    · have hb0 : (0 : ℤ) ≤ B₁ V := hB₁.1 V
      have hb1 : B V ≤ 1 := hB.2 V
      have hbl : B₁ V ≤ B V := hle V
      have hBV : B V = 1 := by omega
      have hB₁V : B₁ V = 0 := by omega
      have hVS : V ∈ S := by
        rw [hS, Finsupp.mem_support_iff, Finsupp.sub_apply]; omega
      have hnl := hεw V hVS
      have hu1 : V.1.valuation u ≤ 1 := by
        have := huL V t ht; rwa [hB₁V, neg_zero, zpow_zero] at this
      have hf1 : V.1.valuation (1 + algebraMap k F ε * u) ≤ 1 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le (by simp) ?_)
        rw [map_mul]
        exact le_trans (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 ε))) hu1
      have hfeq : V.1.valuation t ^ Df V = 1 := by
        rw [← hDf V t ht]; exact le_antisymm hf1 (not_lt.1 hnl)
      have hD0 : Df V = 0 := by
        have a := (zpow_le_zpow_iff_of_ne_zero_of_lt_one hγ ht.1 (a := Df V) (b := 0)).1 (by rw [hfeq, zpow_zero])
        have b := (zpow_le_zpow_iff_of_ne_zero_of_lt_one hγ ht.1 (a := 0) (b := Df V)).1 (by rw [hfeq, zpow_zero])
        omega
      rw [hD0, hBV] at hv
      have hv' : V.1.valuation h ≤ V.1.valuation t ^ (-1 : ℤ) := by
        convert hv using 2; push_cast; ring
      have := exact_form_regular_of_simple_pole hFF V t ht g h hg0 hgh hv'
      rw [hD0, hB₁V]; simpa using this
  · rw [smul_smul, mul_inv_cancel₀ hfe, one_smul]

end G
end PadicSections
