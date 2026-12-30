import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.DescentStatements
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.LargeCoefficientRing
open ArtinGalois.ReciprocityTheoremAssembly
variable [ArtinGalois.Fam.CanP]

abbrev bcT {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i : 𝓦.I}
    (h : 𝓦.le i' i) (k : 𝓦.Kf) : (hW.𝓕 i' k).TT →+* (hW.𝓕 i k).TT :=
  ((hW.l₀ i k).eT.toRingHom.comp (𝓦.bc h k).b).comp (hW.l₀ i' k).eT.symm.toRingHom

def IsComponentThrough {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦) {i' i : 𝓦.I}
    (h : 𝓦.le i' i) (n : ℕ) (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)) (k : 𝓦.Kf) (Q : Ideal (hW.𝓕 i' k).TT) : Prop :=
  Q.IsPrime ∧ Y.IsBaseChangedComponent (hW.𝓕 i' k) Q ∧ Q ≤ (hW.a i k).PP.comap (bcT hW h k)

def IsAnchorOn {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦) (i' : 𝓦.I)
    (k : 𝓦.Kf) (Q : Ideal (hW.𝓕 i' k).TT) (χ' : ArtinGalois.Fam.Arith (hW.D i')) (x' : (hW.𝓕 i' k).TT →+* DworkFamily.St.Ql B.p)
    (φ' : RamanujanSelberg.G (hW.D i').K (hW.D i').N → ℂ) : Prop :=
  ArtinGalois.Fam.Anchor χ' φ' ∧ (hW.𝓕 i' k).Appr χ' x' (fun _ => φ') ∧ Q ≤ RingHom.ker x'

def AnchorsFiniteValueField : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B), Recip Δ →
  ∀ (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦), FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ)
  (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK), ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ k₀,
  ∃ E₀ : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p), FiniteDimensional ℚ_[B.p] E₀ ∧ Normal ℚ_[B.p] E₀ ∧ (hW.c k₀).Ep ≤ E₀ ∧
    ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.Spl →
    ∀ Q₀, IsComponentThrough hW h n Y k₀ Q₀ → ∃ χ₀ x₀ φ₀, IsAnchorOn hW i' k₀ Q₀ χ₀ x₀ φ₀ ∧ ∀ u, x₀ u ∈ E₀

def Lift : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B), Recip Δ →
  ∀ (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦), FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ)
  (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK), ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ → ∀ k₀ k,
  (𝓦.cf k₀).O ≤ (𝓦.cf k).O → ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.Spl →
  ∀ Q, IsComponentThrough hW h n Y k Q → ∃ Q₀, IsComponentThrough hW h n Y k₀ Q₀ ∧
    ∀ (F : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)), FiniteDimensional ℚ_[B.p] F → Normal ℚ_[B.p] F →
    (hW.c k₀).Ep ≤ F → ∀ χ₀ x₀ φ₀, IsAnchorOn hW i' k₀ Q₀ χ₀ x₀ φ₀ → (∀ u, x₀ u ∈ F) →
    ∃ χ' x' φ', IsAnchorOn hW i' k Q χ' x' φ' ∧ (∀ u, x' u ∈ ArtinGalois.Fam.Oof B (F ⊔ (hW.c k).Ep)) ∧
      ∀ (w' : RamanujanSelberg.Pl (hW.D i').K), (B.p : NumberField.RingOfIntegers (hW.D i').K) ∉ w'.asIdeal →
        ArtinGalois.Fam.Off (hW.D i') (fun _ => w') → ∀ j,
        x' (((hW.𝓕 i' k).FamilyHeckePolynomial fun _ => w').coeff j) ∈ F

def SatakeCoefficientBound : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B), Recip Δ →
  ∀ (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦), FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ)
  (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK), ArtinGaloisProofs.rk_l5.Pre 𝓦 i' n C τ →
  ∀ (F : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)), FiniteDimensional ℚ_[B.p] F →
  ∃ E : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p), FiniteDimensional ℚ_[B.p] E ∧ F ≤ E ∧
    ∀ k (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)), Y.L = hW.L h → Y.Spl →
    ∀ Q, IsComponentThrough hW h n Y k Q → ∀ χ' x' φ', IsAnchorOn hW i' k Q χ' x' φ' →
    (∀ (w' : RamanujanSelberg.Pl (hW.D i').K), (B.p : NumberField.RingOfIntegers (hW.D i').K) ∉ w'.asIdeal →
        ArtinGalois.Fam.Off (hW.D i') (fun _ => w') → ∀ j,
      x' (((hW.𝓕 i' k).FamilyHeckePolynomial fun _ => w').coeff j) ∈ F) →
    ∀ φ : RamanujanSelberg.G (hW.D i).K (hW.D i).N → ℂ, ArtinGalois.Fam.IsInv φ → ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ' → ∀ w a j,
      (B.p : NumberField.RingOfIntegers (hW.D i).K) ∉ w.asIdeal → ArtinGalois.Fam.SatAt w φ a →
      (ArtinGalois.Fam.hp B a).coeff j ∈ ArtinGalois.Fam.Oof B E

def AnchorsFiniteValueFieldForall : Prop := ∀ [ArtinGalois.Fam.CanP], AnchorsFiniteValueField
def N_Lift : Prop := ∀ [ArtinGalois.Fam.CanP], Lift
def ForallSatakeCoefficientBound : Prop := ∀ [ArtinGalois.Fam.CanP], SatakeCoefficientBound

end ArtinGaloisProofs.LargeCoefficientRing
