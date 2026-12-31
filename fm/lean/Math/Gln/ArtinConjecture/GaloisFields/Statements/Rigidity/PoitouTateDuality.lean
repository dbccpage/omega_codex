import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.SelmerVanishing

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.SelmerVanishingRigidity
variable {p : ℕ} [Fact p.Prime]

def rE (E : Cf p) (r₀ : Rep p (OE E)) : Rep p E := fun g => Matrix.GeneralLinearGroup.map (toE E) (r₀ g)
def adjointMatrixAction (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) : G → Matrix (Fin p) (Fin p) E → Matrix (Fin p) (Fin p) E :=
  adM δ (rE E r₀)
def cyclotomicCharacterCoeff (E : Cf p) (g : G) : E :=
  algebraMap ℚ_[p] E ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])
def aD (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (g : G) (y : Matrix (Fin p) (Fin p) E) : Matrix (Fin p) (Fin p) E :=
  cyclotomicCharacterCoeff E g • adjointMatrixAction E δ r₀ g y
def IsContinuousOneCochain (E : Cf p) (H : Subgroup G) (z : G → Matrix (Fin p) (Fin p) E) : Prop :=
  ContinuousOn (fun g => (z g).map fun x : E => (x : Ql p)) (H : Set G)
def IsContinuousTwoCochain (E : Cf p) (H : Subgroup G) (c : G → G → Matrix (Fin p) (Fin p) E) : Prop :=
  ContinuousOn (fun gh : G × G => (c gh.1 gh.2).map fun x : E => (x : Ql p)) ((H : Set G) ×ˢ (H : Set G))
def IsUnramifiedOutsideOneCochain (F : Fld) (X : Ideal Zb → Prop) {E' : Type} (z : G → Matrix (Fin p) (Fin p) E') : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ¬ X P → ∀ u ∈ Ine P ⊓ Gal F, ∀ g ∈ Gal F, z (g * u) = z g
def IsUnramifiedOutsideTwoCochain (F : Fld) {E' : Type} (c : G → G → Matrix (Fin p) (Fin p) E') : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ u ∈ Ine P ⊓ Gal F, ∀ u' ∈ Ine P ⊓ Gal F, ∀ g ∈ Gal F, ∀ h ∈ Gal F,
    c (g * u) (h * u') = c g h
def res (H : Subgroup G) {X : Type} [Zero X] (z : G → X) : G → X := fun g => if g ∈ H then z g else 0

section coh
variable (E : Cf p) (a : G → Matrix (Fin p) (Fin p) E → Matrix (Fin p) (Fin p) E) (H : Subgroup G)
  (U1 : (G → Matrix (Fin p) (Fin p) E) → Prop) (U2 : (G → G → Matrix (Fin p) (Fin p) E) → Prop)
def hd {M : Type} [AddCommGroup M] [Module E M] (Z B : Submodule E M) : ℕ := Module.finrank E (Z ⧸ B.comap Z.subtype)
def h0 : ℕ := Module.finrank E (Submodule.span E {x : Matrix (Fin p) (Fin p) E | ∀ g ∈ H, a g x = x})
def Z1s : Submodule E (G → Matrix (Fin p) (Fin p) E) :=
  Submodule.span E {z | Z1 H a z ∧ IsContinuousOneCochain E H z ∧ U1 z ∧ ∀ g ∉ H, z g = 0}
def B1s : Submodule E (G → Matrix (Fin p) (Fin p) E) :=
  Submodule.span E (Set.range fun x => res H fun g => a g x - x)
def h1 : ℕ := hd E (Z1s E a H U1) (B1s E a H)
def Z2s : Submodule E (G → G → Matrix (Fin p) (Fin p) E) :=
  Submodule.span E {c | Z2 H a c ∧ IsContinuousTwoCochain E H c ∧ U2 c ∧ ∀ g h, (g ∉ H ∨ h ∉ H) → c g h = 0}
def B2s : Submodule E (G → G → Matrix (Fin p) (Fin p) E) :=
  Submodule.span E {c | ∃ z, IsContinuousOneCochain E H z ∧ U1 z ∧ ∀ g h, c g h = if g ∈ H ∧ h ∈ H then d1 a z g h else 0}
def h2 : ℕ := hd E (Z2s E a H U2) (B2s E a H U1)
end coh

def LocCrys (E : Cf p) (r₀ : Rep p (OE E)) (F : Fld) (P : Ideal Zb) (z : G → Matrix (Fin p) (Fin p) E) : Prop :=
  ∃ ρ : Rep p (DualNumber E), CrysAAt E (DualNumber E) F P ρ ∧ ∀ g ∈ loc F P,
    (ρ g).val = (1 + (z g).map TrivSqZeroExt.inr) * (rE E r₀ g).val.map (algebraMap E (DualNumber E))
def CrystallineLocalCocycles (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (F : Fld) (P : Ideal Zb) : Submodule E (G → Matrix (Fin p) (Fin p) E) :=
  Submodule.span E {z | Z1 (loc F P) (adjointMatrixAction E δ r₀) z ∧ IsContinuousOneCochain E (loc F P) z ∧ LocCrys E r₀ F P z ∧ ∀ g ∉ loc F P, z g = 0}
def cup (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (z y : G → Matrix (Fin p) (Fin p) E) (g h : G) : E :=
  (z g * aD E δ r₀ g (y h)).trace
def IsContinuousTateTwistCoboundary (E : Cf p) (H : Subgroup G) (c : G → G → E) : Prop :=
  ∃ w : G → E, ContinuousOn (fun g => (w g : Ql p)) (H : Set G) ∧
    ∀ g ∈ H, ∀ h ∈ H, c g h = cyclotomicCharacterCoeff E g * w h - w (g * h) + w g
def Orth (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (F : Fld) (P : Ideal Zb) (y : G → Matrix (Fin p) (Fin p) E) : Prop :=
  ∀ z ∈ CrystallineLocalCocycles E δ r₀ F P, IsContinuousTateTwistCoboundary E (loc F P) (cup E δ r₀ z y)
def CrystallineSelmerClasses (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (F : Fld) : Submodule E (G → Matrix (Fin p) (Fin p) E) :=
  Submodule.span E {z | z ∈ Z1s E (adjointMatrixAction E δ r₀) (Gal F) (IsUnramifiedOutsideOneCochain F fun _ => False) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → res (loc F P) z ∈ CrystallineLocalCocycles E δ r₀ F P}
def CrystallineDualSelmerClasses (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (F : Fld) : Submodule E (G → Matrix (Fin p) (Fin p) E) :=
  Submodule.span E {y | y ∈ Z1s E (aD E δ r₀) (Gal F) (IsUnramifiedOutsideOneCochain F fun _ => False) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Orth E δ r₀ F P y}
def Reps (p : ℕ) (F : Fld) (V : Finset (Ideal Zb)) : Prop :=
  PlP p F V ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ P' ∈ V, Same F P P'
structure Std (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) : Prop where
  p7 : 7 ≤ p
  ok : Ok δ s F
  fdF : FiniteDimensional ℚ F
  fdE : FiniteDimensional ℚ_[p] E
  lift : IsLift δ s F r₀
  unr : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀

def PoitouTateAdjoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)), Std p δ s F E r₀ →
  (∀ (P₀ : Ideal Zb) (z y : G → Matrix (Fin p) (Fin p) E), P₀.IsMaximal → (p : Zb) ∉ P₀ →
    z ∈ Z1s E (adjointMatrixAction E δ r₀) (Gal F) (IsUnramifiedOutsideOneCochain F fun P => Same F P P₀) → y ∈ Z1s E (aD E δ r₀) (Gal F) (IsUnramifiedOutsideOneCochain F fun _ => False) →
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsContinuousTateTwistCoboundary E (loc F P) (cup E δ r₀ z y)) → IsContinuousTateTwistCoboundary E (loc F P₀) (cup E δ r₀ z y)) ∧
  ∀ V : Finset (Ideal Zb), Reps p F V →
    (hd E (CrystallineSelmerClasses E δ r₀ F) (B1s E (adjointMatrixAction E δ r₀) (Gal F)) : ℤ) - h1 E (adjointMatrixAction E δ r₀) (Gal F) (IsUnramifiedOutsideOneCochain F fun _ => False) +
      ∑ P ∈ V, ((h1 E (adjointMatrixAction E δ r₀) (loc F P) fun _ => True : ℤ) - hd E (CrystallineLocalCocycles E δ r₀ F P) (B1s E (adjointMatrixAction E δ r₀) (loc F P))) -
      hd E (CrystallineDualSelmerClasses E δ r₀ F) (B1s E (aD E δ r₀) (Gal F)) + h2 E (adjointMatrixAction E δ r₀) (Gal F) (IsUnramifiedOutsideOneCochain F fun _ => False) (IsUnramifiedOutsideTwoCochain F) -
      ∑ P ∈ V, (h2 E (adjointMatrixAction E δ r₀) (loc F P) (fun _ => True) fun _ => True : ℤ) + h0 E (aD E δ r₀) (Gal F) = 0

def CrystallineLocalDimensionSum : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (V : Finset (Ideal Zb))
  (b κ : ℕ), Std p δ s F E r₀ → Reps p F V → 2 * b + 1 = p → 0 < κ → HasStepHodgeTateWeights F b κ (push (toPadicAlgClosure E) r₀) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt E E F P (rE E r₀)) →
  ∑ P ∈ V, ((h1 E (adjointMatrixAction E δ r₀) (loc F P) (fun _ => True) : ℤ) - hd E (CrystallineLocalCocycles E δ r₀ F P) (B1s E (adjointMatrixAction E δ r₀) (loc F P)) -
    h2 E (adjointMatrixAction E δ r₀) (loc F P) (fun _ => True) (fun _ => True)) = (Module.finrank ℚ F : ℤ) * (p * (p + 1) / 2 : ℕ)

def TateGlobalEulerCharacteristic : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)),
  Std p δ s F E r₀ → NumberField.IsTotallyReal F →
  (∀ c, RegularReciprocity.St.IsComplexConjugationElement c → Module.finrank E (Submodule.span E {x : Matrix (Fin p) (Fin p) E | adjointMatrixAction E δ r₀ c x = x}) =
    p * (p - 1) / 2) →
  (h1 E (adjointMatrixAction E δ r₀) (Gal F) (IsUnramifiedOutsideOneCochain F fun _ => False) : ℤ) = h0 E (adjointMatrixAction E δ r₀) (Gal F) +
    h2 E (adjointMatrixAction E δ r₀) (Gal F) (IsUnramifiedOutsideOneCochain F fun _ => False) (IsUnramifiedOutsideTwoCochain F) + (Module.finrank ℚ F : ℤ) * (p * (p + 1) / 2 : ℕ)

def Claims8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7), d8.Claims

def SelmerVanishingOfDuality : Prop := ∀ C : Cond, ImpLarge C → SeedStep → ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10) →
  ArtinGalois.Newton.LemmaB7_1 → ArtinGalois.Newton.LemmaB7_2 → PoitouTateAdjoint → CrystallineLocalDimensionSum → TateGlobalEulerCharacteristic → AdjointSelmerVanishes C
def RigidityOfSelmerVanishingClaims : Prop := ∀ C : Cond, ImpLarge C → SeedStep → ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10) →
  ArtinGalois.Newton.LemmaB7_1 → ArtinGalois.Newton.LemmaB7_2 → Claims8 → AdjointSelmerVanishes C → LemmaB8_1L C

theorem rigidityUnderCondition_of_split' (ha : PoitouTateAdjoint) (hb : CrystallineLocalDimensionSum) (hc : TateGlobalEulerCharacteristic) (hcl : Claims8) (hP1 : SelmerVanishingOfDuality) (hP2 : RigidityOfSelmerVanishingClaims) :
    RigidityUnderCondition := by
  unfold RigidityUnderCondition
  intro C hI hS h82 h71 h72
  exact hP2 C hI hS h82 h71 h72 hcl (hP1 C hI hS h82 h71 h72 ha hb hc)

end ArtinGaloisProofs.SelmerVanishingRigidity
