import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.DescentStatements
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.TwistedEulerDegrees
open ArtinGalois.ReciprocityTheoremAssembly
open DworkFamily.St (Gal Ine)

def Ante {B : ArtinGalois.Fam.Base} {D D' : ArtinGalois.Fam.Datum B} (w : RamanujanSelberg.Pl D.K) (w' : RamanujanSelberg.Pl D'.K) : Prop :=
  (B.p : NumberField.RingOfIntegers D.K) ∉ w.asIdeal ∧ ArtinGalois.Fam.PlaceLiesAbove w' w ∧
    ∀ P, ArtinGalois.Fam.Lies P w → ∀ s ∈ Gal D.K, ∃ s' ∈ Ine P ⊓ Gal D.K, s'⁻¹ * s ∈ Gal D'.K

def Under {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (S : Setting B.p) (z : Place B.p) (w : RamanujanSelberg.Pl D.K) : Prop :=
  ∀ g ∈ S.K, ∀ (v : QPlace) (w₀ : RamanujanSelberg.Pl D.K), z = g • Place.ofQ B.p v → ArtinGalois.Fam.Lies v.ideal w₀ → w₀ = w

def CyclicCharacterIdentification : Prop := ∀ [ArtinGalois.Fam.CanP], FIn → SIn → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p)
  (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK),
  ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ k, Nat.card (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) = B.p ^ n →
  ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl →
  ∃ e : (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) ≃ Y.Ch,
    (∀ η (η' : Gal (hW.D i).K →* ℂˣ),
      (∀ (x : (𝓦.D i).GK) hx, B.iC ((η.comp (C.π.comp (Subgroup.inclusion (𝓦.D i).K_le_F))) x : (𝓦.cf k).O).1 =
        η' ⟨toAbsoluteGalois B.p x, hx⟩) → η' = (e η).1) ∧
    (∀ η g, (e η⁻¹).1 g = ((e η).1 g)⁻¹) ∧
    ∀ η, (∀ g, (e η).1 g = 1) ↔ η = 1

def Ppl : Prop := ∀ [ArtinGalois.Fam.CanP], FIn → SIn → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p)
  (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK),
  ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ k, Nat.card (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) = B.p ^ n →
  ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl →
  ∀ (j : 𝓦.J i k) (β : HeckeBaseChangeHom₃ (𝓦.Y i' k) (𝓦.X i k j) (𝓦.sm h k)), 𝓦.isBC h k j β →
  (∀ v, v ∈ (hW.lk i k j).1.S ↔ v ∈ (hW.D i).S0 ∨
    ∃ P, ArtinGalois.Fam.Lies P v ∧ ¬ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal (hW.D i).F ≤ DworkFamily.St.Gal (hW.D i').F) →
  ArtinGalois.Fam.IsInv (hW.lk i k j).1.φ →
  ArtinGaloisProofs.rk5_d.CyclicDescentClause Y (hW.𝓕 i' k) (hW.lk i k j).1.𝓕
    (((hW.lk i k j).2.eT.toRingHom.comp β.b).comp (hW.l₀ i' k).eT.symm.toRingHom) →
  (∀ z, Tame z → C.TotRam z → Tame ((𝓦.D i).c • z) ∧ C.TotRam ((𝓦.D i).c • z)) ∧
  ∀ z, Tame z → C.TotRam z → ∃ (w : RamanujanSelberg.Pl (hW.D i).K) (w' : RamanujanSelberg.Pl (hW.D i').K), Ante w w' ∧
    ((𝓦.Y i' k).H z).map (hW.l₀ i' k).eT.toRingHom = (hW.𝓕 i' k).FamilyHeckePolynomial (fun _ => w') ∧ Under (𝓦.D i) z w

def TwistDegreePosOfRamified : Prop := ∀ [ArtinGalois.Fam.CanP], FIn → SIn → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p)
  (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK),
  ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ k, Nat.card (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) = B.p ^ n →
  ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl →
  ∀ (j : 𝓦.J i k) (β : HeckeBaseChangeHom₃ (𝓦.Y i' k) (𝓦.X i k j) (𝓦.sm h k)), 𝓦.isBC h k j β →
  (∀ v, v ∈ (hW.lk i k j).1.S ↔ v ∈ (hW.D i).S0 ∨
    ∃ P, ArtinGalois.Fam.Lies P v ∧ ¬ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal (hW.D i).F ≤ DworkFamily.St.Gal (hW.D i').F) →
  ArtinGalois.Fam.IsInv (hW.lk i k j).1.φ →
  ArtinGaloisProofs.rk5_d.CyclicDescentClause Y (hW.𝓕 i' k) (hW.lk i k j).1.𝓕
    (((hW.lk i k j).2.eT.toRingHom.comp β.b).comp (hW.l₀ i' k).eT.symm.toRingHom) →
  ∀ z, Tame z → C.TotRam z → z ∈ (𝓦.X i k j).ram → ∀ (w : RamanujanSelberg.Pl (hW.D i).K) (w' : RamanujanSelberg.Pl (hW.D i').K), Ante w w' →
  Under (𝓦.D i) z w → ∀ H : Y.Ch → (hW.lk i k j).1.𝓕.TT[X],
  (∀ η P, ArtinGalois.Fam.EulTw B w (hW.lk i k j).1.φ η.1 P → (H η).natDegree = P.natDegree) →
  ∃ η : Y.Ch, (∃ g, η.1 g ≠ 1) ∧ 0 < (H η).natDegree

def TwistDegreeConjSymm : Prop := ∀ [ArtinGalois.Fam.CanP], FIn → SIn → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p)
  (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK),
  ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ k, Nat.card (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) = B.p ^ n →
  ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl →
  ∀ (j : 𝓦.J i k) (β : HeckeBaseChangeHom₃ (𝓦.Y i' k) (𝓦.X i k j) (𝓦.sm h k)), 𝓦.isBC h k j β →
  (∀ v, v ∈ (hW.lk i k j).1.S ↔ v ∈ (hW.D i).S0 ∨
    ∃ P, ArtinGalois.Fam.Lies P v ∧ ¬ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal (hW.D i).F ≤ DworkFamily.St.Gal (hW.D i').F) →
  ArtinGalois.Fam.IsInv (hW.lk i k j).1.φ →
  ArtinGaloisProofs.rk5_d.CyclicDescentClause Y (hW.𝓕 i' k) (hW.lk i k j).1.𝓕
    (((hW.lk i k j).2.eT.toRingHom.comp β.b).comp (hW.l₀ i' k).eT.symm.toRingHom) →
  ∀ z, Tame z → C.TotRam z → ∀ (w : RamanujanSelberg.Pl (hW.D i).K) (w' : RamanujanSelberg.Pl (hW.D i').K), Ante w w' → Under (𝓦.D i) z w →
  ∀ (wc : RamanujanSelberg.Pl (hW.D i).K) (wc' : RamanujanSelberg.Pl (hW.D i').K), Ante wc wc' → Under (𝓦.D i) ((𝓦.D i).c • z) wc →
  ∀ H Hc : Y.Ch → (hW.lk i k j).1.𝓕.TT[X],
  (∀ η P, ArtinGalois.Fam.EulTw B w (hW.lk i k j).1.φ η.1 P → (H η).natDegree = P.natDegree) →
  (∀ η P, ArtinGalois.Fam.EulTw B wc (hW.lk i k j).1.φ η.1 P → (Hc η).natDegree = P.natDegree) →
  ∀ η₁ η₂ : Y.Ch, (∀ g, η₂.1 g = (η₁.1 g)⁻¹) → (Hc η₂).natDegree = (H η₁).natDegree
end ArtinGaloisProofs.TwistedEulerDegrees
