import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.BinomialIrreducible
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.RootsAndDivisors
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.FromSinglePole
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace Z

open PadicSections.Z

open PadicSections.B PadicSections.V

theorem kummerReductionIrreducible_of_torsion_injective (hTI : Api_TorsInj5G.{0}) (hRU : Api_RedUnit5G.{0})
    (hRP : Api_RedPlace5G.{0}) (hDP : PrincipalDivisorDegreeZero₄.{0}) : KummerReductionIrreducible.{0} := by
  intro E _ O F _ _ Fb _ _ F' _ _ _ _ N hC hPk hPE hN G hND c hfA hf1 hF'
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  have hall : AllDegOne E F := CPDeg1_all E F G.fun_F
  have h : G.DegreeOnePlaceReductionUnique := hRP E O F Fb hC hPk G hND
  have hdiv := hRU E O F Fb hC hPk G hND h c.f (N • c.D) hfA hf1 c.div (fun V _ => hall V)
  rw [map_nsmul] at hdiv
  refine ⟨?_, ⟨G.redDiv2 h c.D, hdiv⟩⟩
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN (by simp)
  have hfb0 : G.red c.f ≠ 0 := by
    rw [Defs_red_mem G hfA]
    intro h0
    have hlt := (G.res_eq_zero ⟨c.f, hfA⟩).1 h0
    rw [hf1] at hlt
    exact lt_irrefl _ hlt
  have hf0 : c.f ≠ 0 := by
    rintro h0
    rw [h0, map_zero] at hf1
    exact zero_ne_one hf1
  obtain ⟨i0, hi0⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : IsLocalRing.ResidueField O)
    (n := 2) two_pos
  apply irreducible_X_pow_sub_C_of_sq_eq_neg_one hN0
    ⟨algebraMap (IsLocalRing.ResidueField O) Fb i0, by rw [← map_pow, hi0, map_neg, map_one]⟩
  intro p hp hpN b hb
  obtain ⟨m, hm⟩ := hpN
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hb
    exact hfb0 hb.symm
  have hbD : IsDivOf (IsLocalRing.ResidueField O) Fb b (m • G.redDiv2 h c.D) := by
    apply isDivOf_root_of_isDivOf_nsmul hp.ne_zero hb
    rw [smul_smul, ← hm]
    exact hdiv
  have hdeg : c.D ∈ DegreeZeroDivisors E F := by
    have h1 := hDP E F G.fun_F (N • c.D) ⟨c.f, hf0, c.div⟩
    have h2 : degHom E F (N • c.D) = 0 := h1
    rw [map_nsmul, nsmul_eq_mul] at h2
    have h3 : degHom E F c.D = 0 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · exact absurd (by exact_mod_cast h4) hN0
      · exact h4
    exact h3
  have hmD : m • c.D ∈ DegreeZeroDivisors E F := AddSubgroup.nsmul_mem _ hdeg m
  have hd := RedDiv0_main E O F Fb G h hall
  have hp' := K.reductionKeepsPrincipal_of_reductionOfUnits hRU E O F Fb hC hPk G hND h hall
  have hpk : (p : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h0
    apply hN
    rw [hm, Nat.cast_mul, h0, zero_mul]
  set x : PicardZero E F := QuotientAddGroup.mk (⟨m • c.D, hmD⟩ : DegreeZeroDivisors E F) with hx_def
  have hxt : x ∈ Pic0Tors E F p := by
    show p • x = 0
    rw [hx_def, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    show p • m • c.D ∈ Prin E F
    rw [smul_smul, ← hm]
    exact ⟨c.f, hf0, c.div⟩
  have hxr : G.pic0Red2 h hd hp' x = 0 := by
    rw [hx_def, GoodRed.pic0Red2, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    show G.redDiv2 h (m • c.D) ∈ Prin (IsLocalRing.ResidueField O) Fb
    rw [map_nsmul]
    exact ⟨b, hb0, hbD⟩
  have hx0 := hTI E O F Fb hC hPk hall G hND h hd hp' p hpk x hxt hxr
  rw [hx_def, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hx0
  obtain ⟨g, hg0, hgD⟩ : m • c.D ∈ Prin E F := hx0
  have hB := CBaseT_base E F G.fun_F
  have hgp : IsDivOf E F (g ^ p) (N • c.D) := by
    intro V t ht
    rw [map_pow, hgD V t ht, ← zpow_natCast (V.1.valuation t ^ (m • c.D) V) p, ← zpow_mul]
    congr 1
    have hN' : (N : ℤ) = p * m := by exact_mod_cast hm
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    rw [hN']
    ring
  have hgp0 : g ^ p ≠ 0 := pow_ne_zero _ hg0
  have hu : c.f / g ^ p ∈ LSp (0 : HDiv E F) := by
    apply Submodule.subset_span
    intro V t ht
    simp only [Finsupp.zero_apply, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff _).2 (div_mem_place_of_isDivOf hgp0 c.div hgp V ⟨t, ht⟩)
  have h1L : (1 : F) ∈ LSp (0 : HDiv E F) := by
    apply Submodule.subset_span
    intro V t ht
    simp
  obtain ⟨e, he⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1L⟩ : LSp (0 : HDiv E F))
    (by intro h0; exact one_ne_zero (congrArg Subtype.val h0))).1 hB.2.2.2.1 ⟨_, hu⟩
  have he' : algebraMap E F e = c.f / g ^ p := by
    have := congrArg Subtype.val he
    simpa [Algebra.smul_def] using this
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq e hp.pos
  have hirr := irreducible_X_pow_sub_C_of_finrank_eq₂ hN0 c.pow c.gen c.deg
  apply pow_ne_of_irreducible_X_pow_sub_C hirr ⟨m, hm⟩ hp.ne_one (algebraMap E F w * g)
  rw [mul_pow, ← map_pow, hw, he', div_mul_cancel₀ _ hgp0]

end Z
end G
end PadicSections
