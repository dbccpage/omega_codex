import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
set_option autoImplicit false
open ArtinGalois.Fam (Base Datum F0 Lies DatumLiesOver)
noncomputable section
namespace ArtinGaloisProofs.rk_sk

def Transport : Prop := ∀ (B : Base) (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (D₀ : Datum B) (A₀ : F0 D₀), ArtinGalois.ReciprocityTheoremAssembly.BelongsToGroundField Δ A₀ → D₀.F = Δ.d9.F →
  ∃ (I : Type) (D : I → Datum B),
    (∀ i, ArtinGalois.Fam.DatumOf Δ.d11 (D i)) ∧
    (∀ F', ArtinGalois.Data.Ground Δ.d9.F Δ.d10.Ω F' → ∃ i, (D i).F = F') ∧
    (∀ i, Nonempty (DatumLiesOver D₀ (D i))) ∧
    (∀ i i', ArtinGalois.Fam.Reach (D i).F (D i').F → Nonempty (DatumLiesOver (D i) (D i'))) ∧
    (∀ i, ∃ h : D₀.F ≤ (D i).F,
      (D i).nn = D₀.nn.map (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom)) ∧
    ∀ i a n (P : Ideal DworkFamily.St.Zb), Lies P ((D i).q a n) → ∃ g ∈ DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal (D i).F, Δ.d2.ω g = -1

section pieces
open ArtinGalois.Fam (PlaceLiesAbove EOv Reach atv WeightGroup Dg NatHyperfilter₂)
open DworkFamily.St (DecompositionGroupAt Gal Zb)
open LocalCorrespondence (lf)

def LimitPrimesCompatible {B : Base} (D D' : Datum B) (hF : D.F ≤ D'.F) (ρ : Fin D'.r → Fin D.r) : Prop :=
  ∀ᶠ n in NatHyperfilter₂, (∀ i', PlaceLiesAbove (D'.q i' n) (D.q (ρ i') n) ∧ PlaceLiesAbove (D'.qt i' n) (D.qt (ρ i') n)) ∧
    (∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', ρ i' = i ∧ v' = D'.q i' n) ∧
    (∀ i P, Lies P (D.q i n) → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F) ∧
    (∀ i' (e : LocalCorrespondence.Ext (lf (D.q (ρ i') n)) (lf (D'.q i' n))), EOv hF e → e.f (D.unif (ρ i') n) = D'.unif i' n) ∧
    ∀ i' (y : NumberField.RingOfIntegers D.F) (y' : NumberField.RingOfIntegers D'.F)
      (t : (NumberField.RingOfIntegers D.F ⧸ (D.q (ρ i') n).asIdeal)ˣ)
      (t' : (NumberField.RingOfIntegers D'.F ⧸ (D'.q i' n).asIdeal)ˣ),
      ((y' : D'.F) : DworkFamily.St.Qb) = ((y : D.F) : DworkFamily.St.Qb) →
      (t : NumberField.RingOfIntegers D.F ⧸ (D.q (ρ i') n).asIdeal) = Ideal.Quotient.mk _ y →
      (t' : NumberField.RingOfIntegers D'.F ⧸ (D'.q i' n).asIdeal) = Ideal.Quotient.mk _ y' → D'.lg i' n t' = D.lg (ρ i') n t

def NnExt {B : Base} (D₀ D : Datum B) : Prop := ∃ h : D₀.F ≤ D.F,
  D.nn = D₀.nn.map (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom)

def HasOmegaNegOneDecomposition {B : Base} (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (D : Datum B) (s : Set ℕ) : Prop :=
  ∀ a, ∀ n ∈ s, ∀ P : Ideal Zb, Lies P (D.q a n) → ∃ g ∈ DecompositionGroupAt P ⊓ Gal D.F, Δ.d2.ω g = -1

def OneDatumEv : Prop := ∀ (B : Base) (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (D₀ : Datum B) (A₀ : F0 D₀), ArtinGalois.ReciprocityTheoremAssembly.BelongsToGroundField Δ A₀ → D₀.F = Δ.d9.F →
  ∀ F', ArtinGalois.Data.Ground Δ.d9.F Δ.d10.Ω F' → ∃ D : Datum B, D.F = F' ∧ ArtinGalois.Fam.DatumOf Δ.d11 D ∧ NnExt D₀ D ∧
    (∃ (h : D₀.F ≤ D.F) (ρ : Fin D.r → Fin D₀.r), LimitPrimesCompatible D₀ D h ρ) ∧ ∃ s ∈ NatHyperfilter₂, HasOmegaNegOneDecomposition Δ D s

def PrimeReplacementOffUltrafilter : Prop := ∀ (B : Base) (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (D₀ : Datum B) (A₀ : F0 D₀), ArtinGalois.ReciprocityTheoremAssembly.BelongsToGroundField Δ A₀ → D₀.F = Δ.d9.F →
  ∀ D : Datum B, ArtinGalois.Fam.DatumOf Δ.d11 D → NnExt D₀ D → (∃ (h : D₀.F ≤ D.F) (ρ : Fin D.r → Fin D₀.r), LimitPrimesCompatible D₀ D h ρ) →
    (∃ s ∈ NatHyperfilter₂, HasOmegaNegOneDecomposition Δ D s) → ∃ D' : Datum B, D'.F = D.F ∧ ArtinGalois.Fam.DatumOf Δ.d11 D' ∧ NnExt D₀ D' ∧
      (∃ (h : D₀.F ≤ D'.F) (ρ : Fin D'.r → Fin D₀.r), LimitPrimesCompatible D₀ D' h ρ) ∧ HasOmegaNegOneDecomposition Δ D' Set.univ

def ReachK : Prop := ∀ (B : Base) (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (F F' : DworkFamily.St.Fld), Reach F F' →
  Reach (ArtinGalois.Data.Kf Δ.d7 F) (ArtinGalois.Data.Kf Δ.d7 F')

def PEx : Prop := ∀ (B : Base) (D D' : Datum B), D.F ≤ D'.F → D.kk = D'.kk → D.usesPlaceSet = D'.usesPlaceSet →
  (∃ P0 : Ideal Zb, Lies P0 D.vv ∧ Lies P0 D'.vv) → ∀ v', v' ∈ D'.P ↔ ∃ v ∈ D.P, PlaceLiesAbove v' v

def RhoEx : Prop := ∀ (B : Base) (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) (D₀ D D' : Datum B) (h : D₀.F ≤ D.F) (h' : D₀.F ≤ D'.F)
  (hF : D.F ≤ D'.F) (ρ : Fin D.r → Fin D₀.r) (ρ' : Fin D'.r → Fin D₀.r), ArtinGalois.Fam.DatumOf Δ.d11 D₀ →
  ArtinGalois.Fam.DatumOf Δ.d11 D → ArtinGalois.Fam.DatumOf Δ.d11 D' → LimitPrimesCompatible D₀ D h ρ → LimitPrimesCompatible D₀ D' h' ρ' → ∃ ρ'', LimitPrimesCompatible D D' hF ρ''

def NuEx : Prop := ∀ (B : Base) (D D' : Datum B) (hF : D.F ≤ D'.F) (ρ : Fin D'.r → Fin D.r),
  ∃ ν : WeightGroup D' × Dg D' →* WeightGroup D × Dg D, Continuous ν ∧
    (∀ (v' : D'.P) (v : D.P) (e : LocalCorrespondence.Ext (lf v.1) (lf v'.1)), EOv hF e →
      ∀ (x' : (v'.1.adicCompletionIntegers D'.F)ˣ) (x : (v.1.adicCompletionIntegers D.F)ˣ),
        e.nm ((x' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = (x : v.1.adicCompletionIntegers D.F) →
        ν (QuotientGroup.mk (atv v' x'), 1) = (QuotientGroup.mk (atv v x), 1)) ∧
    ∀ z : Fin D'.r → ℤ_[B.p],
      ν (1, Multiplicative.ofAdd z) = (1, Multiplicative.ofAdd fun i => ∑ i' with ρ i' = i, z i')
end pieces

end ArtinGaloisProofs.rk_sk
