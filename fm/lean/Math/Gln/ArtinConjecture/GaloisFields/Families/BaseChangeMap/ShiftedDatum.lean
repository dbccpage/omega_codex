import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.ShiftStatement
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.FinerLevel
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumComparison
open ArtinGalois.Fam ArtinGalois.Fam.ShiftedDatumTransfer
open LocalCorrespondence (lf)
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)

variable {B : Base}

theorem unif_eq (D : Datum B) (i : Fin D.r) {m n : ℕ} (h : m = n) (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf (D.q i m)))
    (he : EOv (le_refl D.F) e) : e.f (D.unif i n) = D.unif i m := by
  subst h
  exact RingHom.congr_fun (ArtinGaloisProofs.UnramifiedAnchorFamily.extension_eq_id_of_over_self (F := D.F) (le_refl _) e he) _

theorem lg_eq (D : Datum B) (i : Fin D.r) {m n : ℕ} (h : m = n) (hle : n ≤ m) (y : 𝓞 D.F)
    (t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) (t' : (𝓞 D.F ⧸ (D.q i m).asIdeal)ˣ)
    (ht : (t : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y)
    (ht' : (t' : 𝓞 D.F ⧸ (D.q i m).asIdeal) = Ideal.Quotient.mk _ y) :
    (AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow B.p hle) (ZMod (B.p ^ n))).toAddMonoidHom).comp
      (D.lg i m) t' = D.lg i n t := by
  subst h
  have e2 : t' = t := Units.ext (ht'.trans ht.symm)
  subst e2
  show Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow B.p hle) (ZMod (B.p ^ m)) (Multiplicative.toAdd (D.lg i m t'))) = _
  rw [ZMod.castHom_self]
  rfl

section lid
variable (D : Datum B) (S'' : Finset (RamanujanSelberg.Pl D.F)) (h'' : D.S0 ⊆ S'') (σ : ℕ → ℕ) (hσ : Function.Injective σ)
  (hle : ∀ n, n ≤ σ n) (hq'' : ∀ i n, D.q i (σ n) ∉ S'')

def shiftedDatumLiesOver (hev : ∀ᶠ n in NatHyperfilter₂, σ n = n) : DatumLiesOver D (sq D S'' h'' σ hσ hle hq'') where
  hF := le_refl D.F
  reach := Relation.ReflTransGen.refl
  hP v' := ⟨fun hv => ⟨v', hv, ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D.F) v'⟩,
    fun ⟨v, hv, ho⟩ => (ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) ho).symm ▸ hv⟩
  ρ i := i
  hR := hev.mono fun n hn => by
    refine ⟨fun i => ⟨?_, ?_⟩, fun i v' hv => ⟨i, rfl, ?_⟩, fun i P _ => inf_le_right, fun i e he => ?_,
      fun i y y' t t' hy ht ht' => ?_⟩
    · show PlaceLiesAbove (D.q i (σ n)) (D.q i n)
      rw [hn]
      exact ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D.F) _
    · show PlaceLiesAbove (D.qt i (σ n)) (D.qt i n)
      rw [hn]
      obtain ⟨P, hP, h1, -⟩ := D.hqt i n
      exact ⟨P, hP, h1, h1⟩
    · show v' = D.q i (σ n)
      rw [hn]
      exact ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) hv
    · exact unif_eq D i hn e he
    · have e1 : y' = y := RingOfIntegers.ext (Subtype.ext hy)
      subst e1
      exact lg_eq D i hn (hle n) y' t t' ht ht'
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

theorem shiftedDatumLiesOver_sm (hev : ∀ᶠ n in NatHyperfilter₂, σ n = n) (c : Coef B) (s : WeightDiamondIwasawaAlgebra D c) :
    (shiftedDatumLiesOver D S'' h'' σ hσ hle hq'' hev).sm c s = s := by
  show iwasawaAlgebraMap (RingHom.id c.O) (MonoidHom.id (WeightGroup D × Dg D)) continuous_id s = s
  unfold iwasawaAlgebraMap
  simp only [RingHom.coe_comp, Function.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_id]
  exact ArtinSoluble.Iwasawa.push_id s

theorem shiftedDatumLiesOver_norm_fst (hev : ∀ᶠ n in NatHyperfilter₂, σ n = n) (g : WeightGroup D) : ((shiftedDatumLiesOver D S'' h'' σ hσ hle hq'' hev).ν (g, 1)).1 = g := rfl

theorem badPrimes_le_subsequence : ContainsBadPlacesAbove D (sq D S'' h'' σ hσ hle hq'') := fun v' v ho hv => by
  obtain rfl := ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) ho
  exact h'' hv
end lid

end ArtinGaloisProofs.ShiftedDatumComparison
