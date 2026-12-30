import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.TransportStatement
set_option autoImplicit false
open ArtinGalois.Fam (Base Datum F0 Lies PlaceLiesAbove EOv NatHyperfilter₂)
open DworkFamily.St (DecompositionGroupAt Gal Zb IsFrob)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.rks_one

def Split : Prop := ∀ (B : Base) (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (D₀ : Datum B) (A₀ : F0 D₀), ArtinGalois.ReciprocityTheoremAssembly.BelongsToGroundField Δ A₀ → D₀.F = Δ.d9.F →
  ∀ F', ArtinGalois.Data.Ground Δ.d9.F Δ.d10.Ω F' →
    ∀ᶠ n in NatHyperfilter₂, ∀ i (P : Ideal Zb), Lies P (D₀.q i n) → DecompositionGroupAt P ⊓ Gal D₀.F ≤ Gal F'

def Places : Prop := ∀ (B : Base) (F F' : DworkFamily.St.Fld) [NumberField F] [NumberField F'] [NumberField.IsTotallyReal F]
  [NumberField.IsTotallyReal F'] (h : F ≤ F') (v : RamanujanSelberg.Pl F), (∀ P : Ideal Zb, Lies P v → DecompositionGroupAt P ⊓ Gal F ≤ Gal F') →
  Nat.card {v' : RamanujanSelberg.Pl F' // PlaceLiesAbove v' v} * Module.finrank ℚ F = Module.finrank ℚ F' ∧
  ∀ v' : RamanujanSelberg.Pl F', PlaceLiesAbove v' v →
    Ideal.absNorm v'.asIdeal = Ideal.absNorm v.asIdeal ∧
    (∀ y' : NumberField.RingOfIntegers F', ∃ y : NumberField.RingOfIntegers F,
      y' - NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom y ∈ v'.asIdeal) ∧
    (∀ vt : RamanujanSelberg.Pl ↥(B.E ⊔ F), PlaceLiesAbove vt v → ∃ vt' : RamanujanSelberg.Pl ↥(B.E ⊔ F'), PlaceLiesAbove vt' v' ∧ PlaceLiesAbove vt' vt) ∧
    ∀ u : v.adicCompletion F, ∃ u' : v'.adicCompletion F', Valued.v u' = Valued.v u ∧
      ∀ e : LocalCorrespondence.Ext (lf v) (lf v'), EOv h e → e.f u = u'

def LevelUp : Prop := ∀ (B : Base) (D D' : Datum B), D.F ≤ D'.F → D.K ≤ D'.K → DworkFamily.St.cyc B.p ≤ D.K → ArtinGaloisProofs.rk_sk.NnExt D D' →
  (∀ v, v ∈ D.S0 ↔ (B.p : NumberField.RingOfIntegers D.F) ∈ v.asIdeal) →
  (∀ v', v' ∈ D'.S0 ↔ (B.p : NumberField.RingOfIntegers D'.F) ∈ v'.asIdeal) →
  (∀ v', v' ∈ D'.P ↔ ∃ v ∈ D.P, PlaceLiesAbove v' v) → D.LevelSupportedAwayFromP → D.Neat → D'.LevelSupportedAwayFromP ∧ D'.Neat

def FrobEx : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] (P : Ideal Zb), P.IsMaximal → ∃ g, IsFrob k P g

def InjectiveReindexing : Prop := ∀ G ∈ NatHyperfilter₂, ∃ φ : ℕ → ℕ, Function.Injective φ ∧ (∀ n, n ≤ φ n) ∧ (∀ n, φ n ∈ G) ∧
  {n | φ n = n} ∈ NatHyperfilter₂

def Join : Prop := Split → Places → LevelUp → FrobEx → InjectiveReindexing → ArtinGaloisProofs.rk_sk.PEx → ArtinGaloisProofs.rk_sk.OneDatumEv

end ArtinGaloisProofs.rks_one
