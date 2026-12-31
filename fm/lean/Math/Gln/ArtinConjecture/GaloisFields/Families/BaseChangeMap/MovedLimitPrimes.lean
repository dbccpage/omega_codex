import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.ShiftStatement
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.FamilyAtLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumTransfer
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts ArtinGalois.Fam.ShiftedDatumTransfer
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

variable {B : Base}

theorem limitPrimes_over_moved {D₀ D : Datum B} (L : DatumLiesOver D₀ D) (m n : ℕ) (he : m = n) (hd : B.p ^ n ∣ B.p ^ m)
    (hn : (∀ i', PlaceLiesAbove (D.q i' n) (D₀.q (L.ρ i') n) ∧ PlaceLiesAbove (D.qt i' n) (D₀.qt (L.ρ i') n)) ∧
      (∀ i v', PlaceLiesAbove v' (D₀.q i n) → ∃ i', L.ρ i' = i ∧ v' = D.q i' n) ∧
      (∀ i P, Lies P (D₀.q i n) → DecompositionGroupAt P ⊓ Gal D₀.F ≤ Gal D.F) ∧
      (∀ i' (e : LocalCorrespondence.Ext (lf (D₀.q (L.ρ i') n)) (lf (D.q i' n))), EOv L.hF e → e.f (D₀.unif (L.ρ i') n) = D.unif i' n) ∧
      ∀ i' (y : 𝓞 D₀.F) (y' : 𝓞 D.F) (t : (𝓞 D₀.F ⧸ (D₀.q (L.ρ i') n).asIdeal)ˣ)
        (t' : (𝓞 D.F ⧸ (D.q i' n).asIdeal)ˣ),
        ((y' : D.F) : Qb) = ((y : D₀.F) : Qb) → (t : 𝓞 D₀.F ⧸ (D₀.q (L.ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
        (t' : 𝓞 D.F ⧸ (D.q i' n).asIdeal) = Ideal.Quotient.mk _ y' → D.lg i' n t' = D₀.lg (L.ρ i') n t) :
    (∀ i', PlaceLiesAbove (D.q i' m) (D₀.q (L.ρ i') n) ∧ PlaceLiesAbove (D.qt i' m) (D₀.qt (L.ρ i') n)) ∧
      (∀ i v', PlaceLiesAbove v' (D₀.q i n) → ∃ i', L.ρ i' = i ∧ v' = D.q i' m) ∧
      (∀ i P, Lies P (D₀.q i n) → DecompositionGroupAt P ⊓ Gal D₀.F ≤ Gal D.F) ∧
      (∀ i' (e : LocalCorrespondence.Ext (lf (D₀.q (L.ρ i') n)) (lf (D.q i' m))), EOv L.hF e → e.f (D₀.unif (L.ρ i') n) = D.unif i' m) ∧
      ∀ i' (y : 𝓞 D₀.F) (y' : 𝓞 D.F) (t : (𝓞 D₀.F ⧸ (D₀.q (L.ρ i') n).asIdeal)ˣ)
        (t' : (𝓞 D.F ⧸ (D.q i' m).asIdeal)ˣ),
        ((y' : D.F) : Qb) = ((y : D₀.F) : Qb) → (t : 𝓞 D₀.F ⧸ (D₀.q (L.ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
        (t' : 𝓞 D.F ⧸ (D.q i' m).asIdeal) = Ideal.Quotient.mk _ y' →
        AddMonoidHom.toMultiplicative (ZMod.castHom hd (ZMod (B.p ^ n))).toAddMonoidHom (D.lg i' m t') =
          D₀.lg (L.ρ i') n t := by
  subst he
  refine ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, fun i' y y' t t' h1 h2 h3 => ?_⟩
  rw [← hn.2.2.2.2 i' y y' t t' h1 h2 h3]
  show Multiplicative.ofAdd (ZMod.castHom hd (ZMod (B.p ^ m)) (Multiplicative.toAdd (D.lg i' m t'))) = _
  rw [ZMod.castHom_apply, ZMod.cast_id', id]
  rfl

def mv {D₀ D : Datum B} (L : DatumLiesOver D₀ D) (S'' : Finset (RamanujanSelberg.Pl D.F)) (h'' : D.S0 ⊆ S'') (σ : ℕ → ℕ)
    (hσ : Function.Injective σ) (hle : ∀ n, n ≤ σ n) (hq'' : ∀ i n, D.q i (σ n) ∉ S'')
    (hσe : ∀ᶠ n in NatHyperfilter₂, σ n = n) : DatumLiesOver D₀ (sq D S'' h'' σ hσ hle hq'') :=
  ⟨L.hF, L.reach, L.hP, L.ρ, (L.hR.and hσe).mono fun n hn => limitPrimes_over_moved L (σ n) n hn.2 (pow_dvd_pow _ (hle n)) hn.1,
    L.ν, L.cont, L.νW, L.νD⟩

def up {D D' : Datum B} (L : DatumLiesOver D D') (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S)
    (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥) : DatumLiesOver (D.lev S h hq nn hnn) D' :=
  ⟨L.hF, L.reach, L.hP, L.ρ, L.hR, L.ν, L.cont, L.νW, L.νD⟩

def liesUnderMovedDatum (D : Datum B) (S'' : Finset (RamanujanSelberg.Pl D.F)) (h'' : D.S0 ⊆ S'') (σ : ℕ → ℕ)
    (hσ : Function.Injective σ) (hle : ∀ n, n ≤ σ n) (hq'' : ∀ i n, D.q i (σ n) ∉ S'')
    (hσe : ∀ᶠ n in NatHyperfilter₂, σ n = n) : DatumLiesOver D (sq D S'' h'' σ hσ hle hq'') :=
  mv (ArtinGaloisProofs.UnramifiedAnchorFamily.lid D D.S0 le_rfl D.qS D.nn D.hnn) S'' h'' σ hσ hle hq'' hσe

theorem shiftedDatum_ok {D : Datum B} (hD : D.SatisfiesStandingConditions) (S'' : Finset (RamanujanSelberg.Pl D.F)) (h'' : D.S0 ⊆ S'') (σ : ℕ → ℕ)
    (hσ : Function.Injective σ) (hle : ∀ n, n ≤ σ n) (hq'' : ∀ i n, D.q i (σ n) ∉ S'') :
    (sq D S'' h'' σ hσ hle hq'').SatisfiesStandingConditions := by
  refine ⟨fun v hv => ⟨h'' (hD.1 v hv).1, (hD.1 v hv).2⟩, ?_⟩
  obtain ⟨w, ⟨v, hv, ho⟩, hw⟩ := hD.2
  exact ⟨w, ⟨v, ⟨h'' hv.1, hv.2⟩, ho⟩, hw⟩

theorem containsBadPlacesAbove_sq (D : Datum B) (S'' : Finset (RamanujanSelberg.Pl D.F)) (h'' : D.S0 ⊆ S'') (σ : ℕ → ℕ)
    (hσ : Function.Injective σ) (hle : ∀ n, n ≤ σ n) (hq'' : ∀ i n, D.q i (σ n) ∉ S'') :
    ContainsBadPlacesAbove D (sq D S'' h'' σ hσ hle hq'') := fun v' v ho hv => by
  obtain rfl := ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := D.F) ho
  exact h'' hv

end ArtinGaloisProofs.ShiftedDatumTransfer
