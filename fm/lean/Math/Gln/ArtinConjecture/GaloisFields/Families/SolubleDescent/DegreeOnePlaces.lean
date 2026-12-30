import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Mathlib.NumberTheory.RamificationInertia.Valuation
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical WithZeroTopology
noncomputable section
namespace ArtinGaloisProofs.F13_zero
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem under_eq_of_over {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {w : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (h2 : PlaceLiesAbove w v) : ∀ P : Ideal Zb, P.IsMaximal →
      P.under (𝓞 A') = w.asIdeal → P.under (𝓞 A) = v.asIdeal := by
  intro P _ hP
  obtain ⟨Q, _, hQ, hQ'⟩ := h2
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← Ideal.under_under (B := 𝓞 A') P, hP, ← hQ, Ideal.under_under]
  exact hQ'

theorem lies_ex {A : Fld} [NumberField A] (w : RamanujanSelberg.Pl A) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 A) = w.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨P, hP, hP'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
  exact ⟨P, hP, hP'.over.symm⟩

theorem exists_place_under_of_le {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') (v : RamanujanSelberg.Pl A) (P : Ideal Zb) (hP : P.IsMaximal)
    (hv : P.under (𝓞 A) = v.asIdeal) : ∃ w : RamanujanSelberg.Pl A', P.under (𝓞 A') = w.asIdeal := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨⟨P.under (𝓞 A'), inferInstance, fun hb => v.ne_bot ?_⟩, rfl⟩
  rw [← hv, ← Ideal.under_under (B := 𝓞 A') P, hb, Ideal.under_bot]

theorem deg_one {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') {w : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (P : Ideal Zb) [P.IsMaximal] (hw : P.under (𝓞 A') = w.asIdeal) (hv : P.under (𝓞 A) = v.asIdeal)
    (hD : DecompositionGroupAt P ⊓ Gal A ≤ Gal A') :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ∧ (∃ e : LocalCorrespondence.Ext (lf v) (lf w), EOv h e) ∧
      ∀ e : LocalCorrespondence.Ext (lf v) (lf w), EOv h e → ∀ y, Valued.v (e.f y) = Valued.v y := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu : w.under (𝓞 A) = v := HeightOneSpectrum.ext (by
    show w.asIdeal.under (𝓞 A) = v.asIdeal
    rw [← hw, Ideal.under_under, hv])
  subst hu
  have hd := (CharactersWithLocalConditions.dict A A' P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD)
  rw [hw] at hd
  haveI : w.asIdeal.LiesOver (w.under (𝓞 A)).asIdeal := ⟨rfl⟩
  refine ⟨?_, WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext w, fun e he y => ?_⟩
  · have hn := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 A) (w.under (𝓞 A)).asIdeal w.asIdeal
    rw [hd.2, pow_one] at hn
    exact hn.symm
  · refine congrFun (ArtinGaloisProofs.e_deg.eq_on (f := fun y => Valued.v (e.f y)) (g := fun y => Valued.v y)
      ((WeilDeligneTheory.F.cont_val w).comp e.cont) (WeilDeligneTheory.F.cont_val _) fun a => ?_) y
    show Valued.v (e.f (algebraMap A _ a)) = _
    rw [he a]
    have hva := HeightOneSpectrum.valuation_liesOver A' (w.under (𝓞 A)) w a
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 A)).ne_bot, hd.1, pow_one] at hva
    show Valued.v (algebraMap A' (w.adicCompletion A') (algebraMap A A' a)) = _
    exact (WeilDeligneTheory.F.val_alg w _).trans (hva.symm.trans (WeilDeligneTheory.F.val_alg _ a).symm)

theorem deg_of_val {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K}
    {g : (lf w).W} {y : (lf w).K} {m : ℤ} (hg : ((a (lf w) g : (lf w).Kˣ) : (lf w).K) = y)
    (hy : Valued.v y = WithZero.exp m) : LocalCorrespondence.LF.deg g = m := by
  have hn := (ha (lf w)).2.1 g
  rw [hg] at hn
  have h1 : ‖y‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ m := by
    rw [NumberField.FinitePlace.norm_def, hy]
    simp [WithZeroMulInt.toNNReal_neg_apply]
    rfl
  rw [h1] at hn
  have hq : (1 : ℝ) < Ideal.absNorm w.asIdeal := by
    exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.2
      ⟨fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e), fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)⟩
  exact (zpow_right_injective₀ (by linarith) hq.ne' hn).symm

end ArtinGaloisProofs.F13_zero
