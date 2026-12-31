import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UniformiserRoot.TwoPlacesLayer
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.CharacterKernel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.InertiaOnUnits
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.FiniteLayerSeparation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount

noncomputable section

namespace PadicSections
namespace G
namespace NonprincipalTorsionRoot

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_nonprincipal_torsion_divisor (hT : twTowHyp k L A l S) (hg1 : ∀ g : ℤ, IsGenus k L g → 1 ≤ g) :
    ∃ (D0 : HDiv k L) (f : L), f ≠ 0 ∧ IsDivOf k L f (l • D0) ∧
      ∀ c : L, c ≠ 0 → ¬ IsDivOf k L c D0 := by
  obtain ⟨hk, hFb, hL, hA, halg, hl, hl0, -⟩ := hT
  haveI := hk
  have base := PadicSections.V.CBaseT_base k L hL
  obtain ⟨g, hg⟩ := base.1
  have hC := PadicSections.K.picTorsionCardOverPrimeClosure_holds k L (Or.inr hFb) hL g hg l hl.one_lt.le hl0
  haveI := hC.1
  have hg1' : 1 ≤ g := by exact_mod_cast hg1 g hg
  have h1 : 1 < Nat.card (Pic0Tors k L l) := by
    rw [hC.2]; exact Nat.one_lt_pow (by omega) hl.one_lt
  haveI : Nontrivial (Pic0Tors k L l) := Finite.one_lt_card_iff_nontrivial.1 h1
  obtain ⟨x, hx⟩ := exists_ne (0 : Pic0Tors k L l)
  have hxl : l • (x : PicardZero k L) = 0 := x.2
  have hx0 : (x : PicardZero k L) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨D0, hD0⟩ := QuotientAddGroup.mk_surjective (x : PicardZero k L)
  rw [← hD0, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at hxl
  obtain ⟨f, hf, hfD⟩ := hxl
  refine ⟨(D0 : HDiv k L), f, hf, by simpa using hfD, fun c hc hcD => hx0 ?_⟩
  rw [← hD0, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact ⟨c, hc, hcD⟩

theorem moved (hT : twTowHyp k L A l S) (D0 : HDiv k L) (f : L) (hf : f ≠ 0)
    (hfD : IsDivOf k L f (l • D0)) (hnp : ∀ c : L, c ≠ 0 → ¬ IsDivOf k L c D0)
    (y : twT k L A l S) (hy : y ^ l = algebraMap L _ f) : ∃ σ : towerGaloisGroup₂ k L A l S, σ y ≠ y := by
  obtain ⟨hk, hFb, hL, hA, halg, hl, hl0, -⟩ := hT
  haveI := hk
  have base := PadicSections.V.CBaseT_base k L hL
  by_contra hall
  push Not at hall
  have hG : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have h : IntermediateField.fixedField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) = ⊥ := by
    rw [← IntermediateField.fixingSubgroup_bot]
    exact InfiniteGalois.fixedField_fixingSubgroup ⊥
  have hyF : y ∈ IntermediateField.fixedField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) :=
    fun σ => hall σ.1
  rw [h] at hyF
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hyF
  have hcl : c ^ l = f := (algebraMap L (twT k L A l S)).injective (by rw [map_pow, hc, hy])
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne_zero] at hcl; exact hf hcl.symm
  obtain ⟨Dc, hDc⟩ := base.2.2.1 c hc0
  have hlD : IsDivOf k L f (l • Dc) := by
    intro V t ht
    rw [← hcl, map_pow, hDc V t ht, Finsupp.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul,
      zpow_natCast]
  have heq := PadicSections.V.CPDesc_div_unique base.2.1 hlD hfD
  have hDD : Dc = D0 := smul_right_injective (HDiv k L) hl.ne_zero heq
  exact hnp c hc0 (hDD ▸ hDc)

theorem stab_fix (hT : twTowHyp k L A l S) (D0 : HDiv k L) (f : L) (hf : f ≠ 0)
    (hfD : IsDivOf k L f (l • D0)) (y : twT k L A l S) (hy : y ^ l = algebraMap L _ f)
    (W : towerPlace k L A l S) (V : HPlace k L) (hW : W.1.comap (algebraMap L _) = V.1)
    (τ : towerGaloisGroup₂ k L A l S) (hτ : τ ∈ twStab W) : τ y = y := by
  obtain ⟨hk, hFb, hL, hA, halg, hl, hl0, -⟩ := hT
  haveI := hk
  have hB : twBase k L A l := ⟨hk, hL, hA, halg, hl, hl0⟩
  have base := PadicSections.V.CBaseT_base k L hL
  obtain ⟨π, hπ⟩ := base.2.1 V
  have hπ0 : π ≠ 0 := by
    intro h0; apply Voc_unif_ne_zero V hπ; rw [h0, map_zero]
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hy
    exact hf ((algebraMap L (twT k L A l S)).injective (by rw [← hy, map_zero]))
  have hvf := hfD V π hπ
  have hWE : ∀ c : L, algebraMap L (twT k L A l S) c ∈ W.1 ↔ c ∈ V.1 := by
    intro c; rw [← hW]; exact Iff.rfl
  have hfW := valuation_algebraMap_eq_zpow (M := twT k L A l S) hWE hπ0 hvf
  set T := algebraMap L (twT k L A l S) π with hT
  have hT0 : T ≠ 0 := (map_ne_zero _).2 hπ0
  have hγ0 : W.1.valuation T ≠ 0 := (Valuation.ne_zero_iff _).2 hT0
  set a : ℤ := D0 V
  have hfW' : W.1.valuation (algebraMap L _ f) = W.1.valuation T ^ ((l : ℤ) * a) := by
    rw [hfW]; congr 1
  set y' := y / T ^ a with hy'
  have hy'l : W.1.valuation y' = 1 := by
    apply glGeoA6_pow_eq_one hl.ne_zero
    rw [hy', map_div₀, map_zpow₀, div_pow, ← map_pow, hy, hfW',
      ← zpow_natCast (W.1.valuation T ^ a), ← zpow_mul, mul_comm a (l : ℤ),
      div_self (zpow_ne_zero _ hγ0)]
  have hu := UniformizerRootLayer.unit hB W τ hτ y' hy'l
  have hτT : τ T = T := AlgEquiv.commutes τ π
  have hq : τ y' / y' = τ y / y := by
    rw [hy', map_div₀, map_zpow₀, hτT]
    field_simp
  rw [hq] at hu
  have hcl : (τ y / y) ^ (l ^ 1) = 1 := by
    rw [pow_one, div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self]
    exact (map_ne_zero _).2 hf
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hpr : IsPrimitiveRoot (algebraMap L (twT k L A l S) (algebraMap k L (z 1))) (l ^ 1) :=
    ((hz 1).1.map_of_injective (algebraMap k L).injective).map_of_injective
      (algebraMap L (twT k L A l S)).injective
  obtain ⟨i, -, hi⟩ := hpr.eq_pow_of_pow_eq_one hcl
  by_cases h1 : z 1 ^ i = 1
  · have : τ y / y = 1 := by rw [← hi, ← map_pow, ← map_pow, h1, map_one, map_one]
    exact (div_eq_one_iff_eq hy0).1 this
  · exfalso
    have hc0 : z 1 ^ i - 1 ≠ 0 := sub_ne_zero.2 h1
    have hcM : τ y / y - 1 = algebraMap L (twT k L A l S) (algebraMap k L (z 1 ^ i - 1)) := by
      rw [← hi]; simp
    rw [hcM, UnramifiedKummerExtension.val_const W.1 ((map_ne_zero _).2 ((map_ne_zero _).2 hc0)) (W.2.2 _)
      (by rw [← map_inv₀, ← map_inv₀]; exact W.2.2 _)] at hu
    exact lt_irrefl _ hu

end NonprincipalTorsionRoot
end G
end PadicSections

end
