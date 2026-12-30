import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.GenusContradiction
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.QuotientAction
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.LevelActionInjective
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.GenusComparison
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusTwo
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties Module

theorem ramanujanCombinationNonzeroOnPrimary_of (hPuP : PuP) (hHw : FunctionFieldRiemannHurwitz) (hLv0 : TowerLevelProperty) : RamanujanCombinationNonzeroOnPrimary := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp χ hχN hχ1 Q _ _ q χQ s hq hker hχQ
    hs ho s' hRz n hn
  have hl : l.Prime := Fact.out
  have hk : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharP k p := hU2.1
  by_contra hcon
  push_neg at hcon
  obtain ⟨-, -, hfxN, -, -⟩ := hLv0 p l K k hlp hfg 𝒯 hOK N hLv
  have hLvE : 𝒯.IsTowerPairLevel (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) := ⟨∅, by simp⟩
  obtain ⟨-, -, hfxE, -, -⟩ := hLv0 p l K k hlp hfg 𝒯 hOK _ hLvE
  obtain ⟨J', hJ'⟩ := hLv
  subst hJ'
  have hNle : Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T') ≤ Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T') := by
    intro g hg
    simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
    exact ⟨hg.1, fun x hx => absurd hx (Set.notMem_empty x)⟩
  have hle := levelFixedField_anti 𝒯 hNle
  obtain ⟨σ, hσ⟩ := exists_quotient_levelAction 𝒯 hOK.2.1.1 _ hDp.1 hfxN q hq hker
  have hσinj := levelAction_injective 𝒯 _ J' rfl hfxN q hq hker σ hσ
  have hσfix := forall_levelAction_fixed_iff_mem_range_inclusion 𝒯 _ hle hfxE q hq σ hσ
  have hE : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T'))) := (hOK.2.1.2 J').1
  have hs'eq : ∀ x, s' x = kaA (σ x) := by
    intro x
    obtain ⟨g, rfl⟩ := hq x
    exact kAut_ext _ _ (fun z => Subtype.ext ((hRz g z).trans (hσ g z).symm))
  set H := χQ.ker.map σ with hH
  set H' := (χQ ^ l).ker.map σ with hH'
  letI fH : Fintype H := Fintype.ofEquiv _ (χQ.ker.equivMapOfInjective σ hσinj).toEquiv
  letI fH' : Fintype H' := Fintype.ofEquiv _ ((χQ ^ l).ker.equivMapOfInjective σ hσinj).toEquiv
  have hkk : χQ.ker ≤ (χQ ^ l).ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [MonoidHom.pow_apply, hx, one_pow]
  have hHH : H ≤ H' := Subgroup.map_mono hkk
  have hcH : Fintype.card H = Fintype.card χQ.ker :=
    Fintype.card_congr (χQ.ker.equivMapOfInjective σ hσinj).toEquiv.symm
  have hcH' : Fintype.card H' = Fintype.card (χQ ^ l).ker :=
    Fintype.card_congr ((χQ ^ l).ker.equivMapOfInjective σ hσinj).toEquiv.symm
  have hlt : Fintype.card H < Fintype.card H' := by
    rw [hcH, hcH']
    obtain ⟨x, hx1, hx2⟩ := exists_char_pow_eq_one_and_ne_one χQ hl hs ho
    have hxK : x ∈ (χQ ^ l).ker := by rw [MonoidHom.mem_ker, MonoidHom.pow_apply]; exact hx1
    refine Fintype.card_lt_of_injective_of_notMem (Subgroup.inclusion hkk) (Subgroup.inclusion_injective hkk)
      (b := ⟨x, hxK⟩) ?_
    rintro ⟨⟨y, hy⟩, hyx⟩
    apply hx2
    have : y = x := congrArg Subtype.val hyx
    rw [← this]; exact hy
  have hE₁ : B.IsFunField k (IntermediateField.fixedField H) := PadicSections.G.FixedFieldFunctionField.funField H hE
  have hE₂ : B.IsFunField k (IntermediateField.fixedField H') := PadicSections.G.FixedFieldFunctionField.funField H' hE
  obtain ⟨g₁, hg₁⟩ := GenusExistsTwo.genEx k _ hk hE₁
  obtain ⟨g₂, hg₂⟩ := GenusExistsTwo.genEx k _ hk hE₂
  have hF₀E₂ : (IntermediateField.inclusion hle).fieldRange ≤ IntermediateField.fixedField H' := by
    rintro x ⟨y, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro f ⟨z, -, rfl⟩
    exact ((hσfix _).mpr ⟨y, rfl⟩) z
  obtain ⟨g', hg'2, hg'⟩ := hOK.2.2.2.1
  have hF₀ : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T'))) := by
    have := (hOK.2.1.2 ∅).1
    rw [Finset.coe_empty] at this
    exact this
  have hg2 : 2 ≤ g₂ := by
    have := GenusAscent.hGenUp hHw GenusExistsTwo.genEx k _ _ hk hF₀ hE₂
      ((IntermediateField.inclusion hF₀E₂).comp (AlgEquiv.ofInjectiveField (IntermediateField.inclusion hle)).toAlgHom)
      g' g₂ hg' hg₂ hg'2
    omega
  have hc : (Fintype.card H * n * l ^ s * Fintype.card H : ℕ) ≠ 0 := by
    have h1 : 0 < Fintype.card H := Fintype.card_pos
    have h2 : 0 < l ^ s := pow_pos hl.pos s
    positivity
  have hdiv : ∀ x ∈ AddCommGroup.primaryComponent (B.Pic k (IntermediateField.fixedField H)) l,
      ∃ y ∈ AddCommGroup.primaryComponent (B.Pic k (IntermediateField.fixedField H)) l,
        ((Fintype.card H * n * l ^ s * Fintype.card H : ℕ) : ℤ) • y = x := fun x hx =>
    (pCt p l k _ hk hlp hE₁ g₁ hg₁).2 _ (by exact_mod_cast hc) x hx
  have hzero : ∀ y ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')))) l,
      n • (((l : ℤ) ^ s) • ∑ h : H, B.Pic.push (kaA (h : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')) ≃ₐ[k] fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')))) y -
        ((l : ℤ) ^ (s - 1)) • ∑ h : H', B.Pic.push (kaA (h : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')) ≃ₐ[k] fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' (J' : Set 𝒯.T')))) y) = 0 := by
    intro y hy
    have h := hcon y hy
    simp only [hs'eq] at h
    rw [sum_ramanujanSum_smul χQ l s (fun x => B.Pic.push (kaA (σ x)) y),
      sum_subgroup_eq_sum_map_of_injective σ hσinj χQ.ker (fun h => B.Pic.push (kaA h) y),
      sum_subgroup_eq_sum_map_of_injective σ hσinj (χQ ^ l).ker (fun h => B.Pic.push (kaA h) y)] at h
    exact h
  exact fR4_z2core hPuP hHw genusComparison_holds hk hlp hE hHH hlt hg₁ hg₂ hg2 n s hdiv hzero

end PadicSections.G.Mv
