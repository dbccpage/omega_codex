import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Defs
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.QuadraticDatum
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart

set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedAnchorFamily
open ArtinGalois.Fam
open LocalCorrespondence (lf)
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)

variable {B : Base} (D : Datum B)

theorem in_not_P {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : ¬ D.LiesAbovePlaceSet₂ D.P w := fun ⟨v, hv, ho⟩ => by
  obtain ⟨v', hv', ho'⟩ := h
  obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D ho ho'
  exact hv'.2 hv

theorem not_P {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ ↑D.S0 w) : ¬ D.LiesAbovePlaceSet₂ D.P w :=
  fun ⟨v, hv, ho⟩ => h ⟨v, ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv, ho⟩

theorem cof_not_in (Z : Finset (RamanujanSelberg.Pl D.F)) : ∀ᶠ w in cofinite, ¬ D.LiesAbovePlaceSet₂ ↑Z w := by
  rw [Filter.eventually_cofinite]
  refine ((Z.finite_toSet).biUnion fun v _ => ArtinGaloisProofs.NebentypusDeterminant.finite_places_over₂ (D := D) v).subset ?_
  intro w hw
  simp only [Set.mem_setOf_eq, not_not] at hw
  obtain ⟨v, hv, ho⟩ := hw
  exact Set.mem_iUnion₂.2 ⟨v, hv, ho⟩

theorem extension_eq_id_of_over_self {F : Fld} [NumberField F] (h : F ≤ F) {v : RamanujanSelberg.Pl F} (e : LocalCorrespondence.Ext (lf v) (lf v)) (he : EOv h e) :
    e.f = RingHom.id _ :=
  RingHom.ext fun y => congrFun
    (ArtinGaloisProofs.e_deg.eq_on (f := fun y => e.f y) (g := fun y => y) e.cont continuous_id fun a => he a) y

variable (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S) (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥)

def lid : DatumLiesOver D (D.lev S h hq nn hnn) where
  hF := le_refl D.F
  reach := Relation.ReflTransGen.refl
  hP v' := ⟨fun hv => ⟨v', hv, ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D.F) v'⟩,
    fun ⟨v, hv, ho⟩ => (ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) ho).symm ▸ hv⟩
  ρ i := i
  hR := Filter.Eventually.of_forall fun n => by
    refine ⟨fun i => ⟨ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D.F) _, ?_⟩,
      fun i v' hv => ⟨i, rfl, ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) hv⟩, fun i P _ => inf_le_right, fun i e he => ?_,
      fun i y y' t t' hy ht ht' => ?_⟩
    · obtain ⟨P, hP, h1, -⟩ := D.hqt i n
      exact ⟨P, hP, h1, h1⟩
    · exact RingHom.congr_fun (extension_eq_id_of_over_self (F := D.F) (le_refl _) e he) _
    · have e1 : y' = y := RingOfIntegers.ext (Subtype.ext hy)
      subst e1
      have e2 : t' = t := Units.ext (ht'.trans ht.symm)
      subst e2
      rfl
  ν := MonoidHom.id (WeightGroup D × Dg D)
  cont := continuous_id
  νW := fun ⟨v', hv'⟩ ⟨v, hv⟩ e he x' x hx => by
    obtain ⟨hvv, hnm⟩ := ArtinGaloisProofs.DescentQuadraticField.completion_extension_over_id (F := D.F) _ e he
    subst hvv
    rw [hnm rfl] at hx
    have : x' = x := Units.ext (Subtype.ext hx)
    subst this
    rfl
  νD z := Prod.ext rfl (congrArg Multiplicative.ofAdd (funext fun i => by simp [Finset.filter_eq']))

theorem lid_sm_eq_self (c : Coef B) (s : WeightDiamondIwasawaAlgebra D c) : (lid D S h hq nn hnn).sm c s = s := by
  show iwasawaAlgebraMap (RingHom.id c.O) (MonoidHom.id (WeightGroup D × Dg D)) continuous_id s = s
  unfold iwasawaAlgebraMap
  simp only [RingHom.coe_comp, Function.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_id]
  exact ArtinSoluble.Iwasawa.push_id s

theorem lid_nu (g : WeightGroup D) : ((lid D S h hq nn hnn).ν (g, 1)).1 = g := rfl

theorem containsBadPlacesAbove_lev : ContainsBadPlacesAbove D (D.lev S h hq nn hnn) := fun v' v ho hv => by
  obtain rfl := ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) ho
  exact h hv

theorem pi_congr {c : Coef B} (Z : Cmp D c) {t t' : bT D c} (ht : ∀ᶠ n in NatHyperfilter₂, t.at n = t'.at n) : Z.π t = Z.π t' := by
  rw [← sub_eq_zero, ← map_sub]
  refine ArtinGaloisProofs.AnchorFamilyExistence.zero_ae Z _ (ht.mono fun n hn => ?_)
  show t.at n - t'.at n = 0
  rw [hn, sub_self]

theorem ht_one [CanP] {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ) (w : ℕ → RamanujanSelberg.Pl D.K)
    (hw : ∀ᶠ n in NatHyperfilter₂, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n)) : 𝓕.FamilyHeckePolynomial w = 1 := by
  refine Polynomial.ext fun k => ?_
  rw [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.coeff_map, Polynomial.coeff_one]
  have e : 𝓕.π ((LimitHeckePolynomial₂ D c w).coeff k) = 𝓕.π (if k = 0 then 1 else 0) := by
    refine pi_congr D 𝓕.toCmp (hw.mono fun n hn => ?_)
    rw [ArtinGaloisProofs.AnchorFamilyExistence.coeff_levelwiseHeckePolynomial]
    by_cases hk : k ∈ Finset.range (D.N + 1)
    · rw [if_pos hk]
      show dite _ _ _ = _
      rw [dif_neg (not_not.2 hn)]
      split_ifs <;> rfl
    · have : k ≠ 0 := fun h0 => hk (by simp [h0])
      rw [if_neg hk, if_neg this]
  show algebraMap 𝓕.A 𝓕.TT (𝓕.π _) = _
  rw [e]
  split_ifs <;> simp

theorem powRoots_one {R : Type} [CommRing R] [IsDomain R] {N : ℕ} {P Q : R[X]} (h : PowRoots N 1 P Q) : P = Q := by
  let L := AlgebraicClosure (FractionRing R)
  let y : R →+* L := (algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))
  have hy : Function.Injective y :=
    (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R (FractionRing R))
  obtain ⟨α, h1, h2⟩ := h L y
  refine Polynomial.map_injective y hy ?_
  rw [h1, h2]
  simp only [pow_one]

end ArtinGaloisProofs.UnramifiedAnchorFamily
