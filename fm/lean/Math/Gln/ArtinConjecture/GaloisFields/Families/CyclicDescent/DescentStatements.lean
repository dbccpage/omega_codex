import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.Descent
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.rk5_d
section dcl
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
variable [CanP] {B : Base} {D D' : Datum B} {c : Coef B}

def CyclicDescentClause {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') {S : Finset (RamanujanSelberg.Pl D.F)} {h : D.S0 ⊆ S} {hq : ∀ i n, D.q i n ∉ S} {nn : Ideal (NumberField.RingOfIntegers D.F)}
    {hnn : nn ≠ ⊥} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝔊1 : Loci (D.lev S h hq nn hnn) c} (𝓕 : FamilyThroughAnchor 𝔊1 φ) (t : 𝓕'.TT →+* 𝓕.TT) : Prop :=
  ∀ (w : RamanujanSelberg.Pl D.K) (w' : RamanujanSelberg.Pl D'.K), (B.p : NumberField.RingOfIntegers D.K) ∉ w.asIdeal → PlaceLiesAbove w' w →
    (∀ P, Lies P w → ∀ s ∈ Gal D.K, ∃ s' ∈ Ine P ⊓ Gal D.K, s'⁻¹ * s ∈ Gal D'.K) →
    (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin D.N → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧
      ∀ j, ∃ η : Y.Ch, ∀ (i : DworkFamily.St.Qb →+* (lf w).Kb) u s, RegularReciprocity.St.Over w i → LocalCorrespondence.LF.deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s →
        (U j).ρ u 0 0 = galoisCharacterValue η.1 s) ∧
    ∃ H : Y.Ch → 𝓕.TT[X], (𝓕'.FamilyHeckePolynomial fun _ => w').map t = ∏ᶠ η, H η ∧ ∀ η,
      (∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ P : ℕ → (Ql B.p)[X],
        (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, EulTw B w (Fs n) η.1 (P n)) ∧ PolynomialTendsto P ((H η).map x)) ∧
      ∀ P, EulTw B w φ η.1 P → (H η).natDegree = P.natDegree

def InertiaFixesSplitExtension : Prop := ∀ (B : Base) (D D' : Datum B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f), Y.Spl →
  ∀ w : RamanujanSelberg.Pl D.K, (B.p : NumberField.RingOfIntegers D.K) ∈ w.asIdeal → ∀ P, Lies P w → Ine P ⊓ Gal D.F ≤ Gal D'.F
end dcl

open ArtinGalois.ReciprocityTheoremAssembly
variable [ArtinGalois.Fam.CanP]

def LargeO : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B), Recip Δ →
  ∀ (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦), FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ)
  (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK), ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ k₀, ∃ k₁,
  (𝓦.cf k₀).O ≤ (𝓦.cf k₁).O ∧ ∀ k, (𝓦.cf k₁).O ≤ (𝓦.cf k).O →
    Nat.card (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) = B.p ^ n →
    ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)) (g : (hW.𝓕 i' k).TT ≃+* (hW.𝓕 i' k).TT),
    Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl → Y.IsGam (hW.𝓕 i' k) g →
    ∀ (Q : Ideal (hW.𝓕 i' k).TT) [Q.IsPrime], Y.IsBaseChangedComponent (hW.𝓕 i' k) Q →
    Q ≤ (hW.a i k).PP.comap (((hW.l₀ i k).eT.toRingHom.comp (𝓦.bc h k).b).comp (hW.l₀ i' k).eT.symm.toRingHom) →
    (∀ u, g u - u ∈ Q) →
    ∃ (χ' : ArtinGalois.Fam.Arith (hW.D i')) (x' : (hW.𝓕 i' k).TT →+* DworkFamily.St.Ql B.p) (φ' : RamanujanSelberg.G (hW.D i').K (hW.D i').N → ℂ),
      ArtinGalois.Fam.Anchor χ' φ' ∧ (hW.𝓕 i' k).Appr χ' x' (fun _ => φ') ∧ Q ≤ RingHom.ker x' ∧
      (∀ u, x' u ∈ ArtinGalois.Fam.Oof B (hW.c k).Ep) ∧
      ∀ φ : RamanujanSelberg.G (hW.D i).K (hW.D i).N → ℂ, ArtinGalois.Fam.IsInv φ → ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ' → ∀ w a j,
        (B.p : NumberField.RingOfIntegers (hW.D i).K) ∉ w.asIdeal → ArtinGalois.Fam.SatAt w φ a →
        (ArtinGalois.Fam.hp B a).coeff j ∈ ArtinGalois.Fam.Oof B (hW.c k).Ep

def RamifiedSetFiniteDisjoint : Prop := FIn → SIn → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p)
  (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK),
  ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.Spl →
  ∃ (S : Finset (RamanujanSelberg.Pl (hW.D i).F)) (_ : (hW.D i).S0 ⊆ S), (∀ a m, (hW.D i).q a m ∉ S) ∧
    ∀ v, v ∈ S ↔ v ∈ (hW.D i).S0 ∨ ∃ P, ArtinGalois.Fam.Lies P v ∧ ¬ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal (hW.D i).F ≤ DworkFamily.St.Gal (hW.D i').F

def ReadLev : Prop := FIn → SIn → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p)
  (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK),
  ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.Spl →
  ∀ k (j : 𝓦.J i k), (∀ v, v ∈ (hW.lk i k j).1.S ↔ v ∈ (hW.D i).S0 ∨
      ∃ P, ArtinGalois.Fam.Lies P v ∧ ¬ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal (hW.D i).F ≤ DworkFamily.St.Gal (hW.D i').F) →
    ∀ w ∈ (𝓦.X i k j).lev, ¬ C.Unr w

def ReadTw : Prop := FIn → SIn → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B) (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p)
  (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i} (h : 𝓦.le i' i) (n : ℕ) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK),
  ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ k, Nat.card (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) = B.p ^ n →
  ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl →
  ∀ (j : 𝓦.J i k) (β : HeckeBaseChangeHom₃ (𝓦.Y i' k) (𝓦.X i k j) (𝓦.sm h k)), 𝓦.isBC h k j β →
    (∀ v, v ∈ (hW.lk i k j).1.S ↔ v ∈ (hW.D i).S0 ∨
      ∃ P, ArtinGalois.Fam.Lies P v ∧ ¬ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal (hW.D i).F ≤ DworkFamily.St.Gal (hW.D i').F) →
    ArtinGalois.Fam.IsInv (hW.lk i k j).1.φ →
    CyclicDescentClause Y (hW.𝓕 i' k) (hW.lk i k j).1.𝓕
      (((hW.lk i k j).2.eT.toRingHom.comp β.b).comp (hW.l₀ i' k).eT.symm.toRingHom) →
    Twists β C (𝓦.eul i k j)

def N_LargeO : Prop := ∀ [ArtinGalois.Fam.CanP], LargeO
def ForallRamifiedSetFiniteDisjoint : Prop := ∀ [ArtinGalois.Fam.CanP], RamifiedSetFiniteDisjoint
def N_ReadLev : Prop := ∀ [ArtinGalois.Fam.CanP], ReadLev
def N_ReadTw : Prop := ∀ [ArtinGalois.Fam.CanP], ReadTw
def N_Glue : Prop := InertiaFixesSplitExtension → N_LargeO → ForallRamifiedSetFiniteDisjoint → N_ReadLev → N_ReadTw → ArtinGalois.ReciprocityTheoremAssembly.BaseChangeMapOnModels → ArtinGaloisProofs.rk_l5.ForallFamilyDescent
end ArtinGaloisProofs.rk5_d
