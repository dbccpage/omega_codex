import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureLargePrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureTame
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.CoprimeOrderLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.ResiduallyIrreducible
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.CrystallineCompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.AdjointModule
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.BlochKatoExponential
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim eta)
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.G (LargeResidualData ResidualPotentialAutomorphy LgK cT ek)
noncomputable section
namespace TotallyRealModularity.Q
variable {l : ℕ} [Fact l.Prime]
def wE (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : OE E :=
  if h : ((w g : Ol l) : Ql l) ∈ E then ⟨((w g : Ol l) : Ql l), mem_coefficientRing_iff.2 ⟨h, mem_padicClosureIntegers_iff_norm_le_one₂.1 (w g : Ol l).2⟩⟩ else 1
def eO (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : OE E := integralCyclotomicChar E g * wE w E g
def eQ (w : G → (Ol l)ˣ) (g : G) : Ql l := eps l g * ((w g : Ol l) : Ql l)
def eK (w : G → (Ol l)ˣ) (g : G) : kl l := ek l g * residue (Ol l) (w g : Ol l)
structure IsPrimeToLOrderCharacter (H : Subgroup G) (w : G → (Ol l)ˣ) : Prop where
  fz : IsOpenKernelHom H w
  ord : ∃ m, ¬ l ∣ m ∧ ∀ g ∈ H, w g ^ m = 1
def InE (w : G → (Ol l)ˣ) (E : Cf l) (H : Subgroup G) : Prop := ∀ g ∈ H, ((w g : Ol l) : Ql l) ∈ E
def Det (w : G → (Ol l)ˣ) (E : Cf l) (H : Subgroup G) {A : Type} [CommRing A] [Algebra (OE E) A] (r : Rep 2 A) : Prop :=
  ∀ g ∈ H, algebraMap _ A (eO w E g) * (r g).val.det = 1
def dI (w : G → (Ol l)ˣ) {E : Cf l} (H : Subgroup G) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Ideal R.R :=
  Ideal.span {x | ∃ g ∈ H, x = algebraMap _ R.R (eO w E g) * (ρ g).val.det - 1}
structure TeichmullerResidualData (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  two : l ≠ 2
  tch : IsPrimeToLOrderCharacter (Gal F) w
  inE : InE w E (Gal F)
  even : ∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1
  tr : TR F
  fd : FiniteDimensional ℚ_[l] E
  reps : PolarisedDeformation.GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P
  ovr : Over E (Gal F) ρb
  det : ∀ g ∈ Gal F, rs E (eO w E g) * (ρb g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P ρb
  irr : Irr (Gal F ⊓ Gal (cyc l)) ρb
variable {E : Cf l}
structure IsFixedDetGlobalLift (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) : Prop where
  lift : IsLift E (Gal F) ρb (maximalIdeal A.R) r
  det : Det w E (Gal F) r
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P r
def IsFr (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (C : CompleteNoetherianLocalAlgebra E) (r : Rep 2 C.R)
    (γ : T → GL (Fin 2) C.R) : Prop :=
  IsFixedDetGlobalLift w F T ρb C r ∧ (∀ P, One C (γ P)) ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (γ' : T → GL (Fin 2) A.R), IsFixedDetGlobalLift w F T ρb A σ →
    (∀ P, One A (γ' P)) → ∃! f : C.R →ₐ[OE E] A.R, (∀ g ∈ Gal F, push (f : C.R →+* A.R) r g = σ g) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) (γ P) = γ' P
set_option linter.unusedVariables false
def All (p : ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (E : Cf l), Fld → Finset (Ideal Zb) → Rep 2 (kl l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (E : Cf l) F T ρb, TeichmullerResidualData w F T E ρb → p l w E F T ρb
def KhareWintenbergerFixedDet : Prop := All fun l _ w E F T ρb => ∀ (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep 2 (Rv P).R) (Z : ∀ P, Set (Pt (Rv P))) (e : T → ℕ),
  AreUniversalLocalLifts F ρb Rv ρv → (∀ P, IsGeometricallyIrreducibleSet _ (Z P) ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ (Z P)) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ van _ (Z P)) →
  3 * T.card + finrank ℚ F ≤ ∑ P, e P →
  (∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → IsFixedDetGlobalLift w F T ρb A r →
    (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
    ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace) →
  ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eQ w g * (gen σ g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P σ) ∧ ∀ P : T, ∃ (γ : GL (Fin 2) (Ol l)) (y : Pt (Rv P)),
      y ∈ V _ (van _ (Z P)) ∧ IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ)
def Retr : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R)
  (Z : Set (Pt R)) (e : ℕ), l ≠ 2 → IsPrimeToLOrderCharacter (loc F P) w → InE w E (loc F P) → FiniteDimensional ℚ F → P.IsMaximal → FiniteDimensional ℚ_[l] E →
  IsUniv E (loc F P) ρb R ρ → (∀ g ∈ loc F P, rs E (eO w E g) * (ρb g).val.det = 1) → IsGeometricallyIrreducibleSet R Z → (e + 2 : ℕ) ≤ quotientKrullDim R (van R Z) →
  dI w (Ine P ⊓ Gal F) R ρ ≤ van R Z → ∃ Z₀ : Set (Pt R), IsGeometricallyIrreducibleSet R Z₀ ∧ (e + 1 : ℕ) ≤ quotientKrullDim R (van R Z₀) ∧
    dI w (loc F P) R ρ ≤ van R Z₀ ∧ ∀ y₀ ∈ Z₀, ∃ y ∈ Z, ∃ ψ : G → (Ol l)ˣ, IsRep (loc F P) (PolarisedDeformation.c1 ψ) ∧
      (∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) ∧ ∀ g ∈ loc F P, (ρ g).val.map y₀ = ((ψ g : Ol l) : Ql l) • (ρ g).val.map y
structure IsTeichmullerDetLocalLift (w : G → (Ol l)ˣ) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (σ : Rep 2 (Ol l)) : Prop where
  lift : σ ∈ Lifts (loc F P) ρb
  det : ∀ g ∈ Ine P ⊓ Gal F, eQ w g * (gen σ g).val.det = 1
  ell : (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P σ ∧ PadicHodge.D.dR 2 l F P σ (eta l 2)
  off : (l : Zb) ∉ P → ∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal F, σ g ^ e = 1
structure TeichmullerLocalProblemData (w : G → (Ol l)ˣ) (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R)
    (σ : Rep 2 (Ol l)) : Prop where
  two : l ≠ 2
  fF : FiniteDimensional ℚ F
  max : P.IsMaximal
  fE : FiniteDimensional ℚ_[l] E
  tch : IsPrimeToLOrderCharacter (loc F P) w
  inE : InE w E (loc F P)
  univ : IsUniv E (loc F P) ρb R ρ
  det : ∀ g ∈ loc F P, rs E (eO w E g) * (ρb g).val.det = 1
  pnt : IsTeichmullerDetLocalLift w F P ρb σ
  rat : ∀ g ∈ loc F P, ∀ i j, (((σ g).val i j : Ol l) : Ql l) ∈ E
def TeichmullerFamilyAtL : Prop := ∀ (l : ℕ) [Fact l.Prime] w (E : Cf l) F P ρb (R : CompleteNoetherianLocalAlgebra E) ρ σ, TeichmullerLocalProblemData w E F P ρb R ρ σ → (l : Zb) ∈ P →
  LocalLiftingRing.Large E F P → ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (3 + PerfectRingCohomology.deg l F P + 1 : ℕ) ≤ quotientKrullDim R (van R Z) ∧
    dI w (loc F P) R ρ ≤ van R Z ∧
    ∀ y ∈ V R (van R Z), ∀ τ, IsPt (loc F P) ρ (y : R.R →+* Ql l) τ → simB PadicHodge.D 2 l F P τ σ
def TeichmullerFamilyAwayFromL : Prop := ∀ (l : ℕ) [Fact l.Prime] w (E : Cf l) F P ρb (R : CompleteNoetherianLocalAlgebra E) ρ σ, TeichmullerLocalProblemData w E F P ρb R ρ σ → (l : Zb) ∉ P →
  ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (3 + 1 : ℕ) ≤ quotientKrullDim R (van R Z) ∧ dI w (loc F P) R ρ ≤ van R Z ∧
    ∀ g ∈ Ine P ⊓ Gal F, σ g = 1 → ∀ i j, ((ρ g).val - 1) i j ∈ van R Z
structure TeichmullerResidualLocalData (w : G → (Ol l)ˣ) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) : Prop where
  five : 5 ≤ l
  fF : FiniteDimensional ℚ F
  max : P.IsMaximal
  tch : IsPrimeToLOrderCharacter (loc F P) w
  fz : IsOpenKernelHom (loc F P) ρb
  det : ∀ g ∈ loc F P, eK w g * (ρb g).val.det = 1
def NSt (H : Subgroup G) (ρb : Rep 2 (kl l)) : Prop := ∀ X : GL (Fin 2) (kl l),
  (∀ g ∈ H, (X * ρb g * X⁻¹).val 1 0 = 0 ∧ (X * ρb g * X⁻¹).val 0 0 = ek l g * (X * ρb g * X⁻¹).val 1 1) →
  ∃ b, ∀ g ∈ H, (X * ρb g * X⁻¹).val 0 1 = b * ((X * ρb g * X⁻¹).val 0 0 - (X * ρb g * X⁻¹).val 1 1)
def PtL : Prop := ∀ (l : ℕ) [Fact l.Prime] w F P (ρb : Rep 2 (kl l)), TeichmullerResidualLocalData w F P ρb → (l : Zb) ∈ P → NSt (loc F P) ρb →
  ∃ σ, IsTeichmullerDetLocalLift w F P ρb σ
def FiniteInertiaPointOrSteinbergFamily : Prop := ∀ (l : ℕ) [Fact l.Prime] w F P (ρb : Rep 2 (kl l)), TeichmullerResidualLocalData w F P ρb → (l : Zb) ∉ P →
  (∃ σ, IsTeichmullerDetLocalLift w F P ρb σ) ∨ ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (R : CompleteNoetherianLocalAlgebra E) ρ, IsUniv E (loc F P) ρb R ρ → ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (4 : ℕ) ≤ quotientKrullDim R (van R Z) ∧
      dI w (loc F P) R ρ ≤ van R Z ∧ ∀ y ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, ρb g = 1 → ((ρ g).val.map y - 1) ^ 2 = 0
def Lift : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (F : Fld) (ρb : Rep 2 (kl l)) k₀ Y, 24 < l → TR F →
  LargeResidualData cT F ρb k₀ Y → IsPrimeToLOrderCharacter (Gal F) w → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) → (∀ g ∈ Gal F, eK w g * (ρb g).val.det = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → NSt (loc F P) ρb) →
  ∃ R : Rep 2 (Ol l), H.PotCrystallineAnyRamificationRep F R ∧ (∀ g ∈ Gal F, eQ w g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal F, red R g = ρb g
def LiftOf : Prop := KhareWintenbergerFixedDet → TeichmullerFamilyAtL → TeichmullerFamilyAwayFromL → PtL → FiniteInertiaPointOrSteinbergFamily → H.FinitenessOverCMField → LgK → ResidualPotentialAutomorphy 24 cT → Lift
def SerreOf : Prop := Lift → G.FontaineMazurAnyRamification cT → D.LargeImageCriterion → LgK → H.TwU → SerreNebentypus.T.NebentypusFormOfModel → WeightTwoIffInfinitesimalCharacter → NumberFieldModelExists → SerreBar
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar eta)
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.Q
variable {l : ℕ} [Fact l.Prime]
def Coc {A : Type} [CommRing A] (D : Subgroup G) (a c : G → A) : Prop := ∀ g ∈ D, ∀ h ∈ D, c (g * h) = c g + a g * c h
def IsOpenSubgroupInvariant {A : Type} (D : Subgroup G) (c : G → A) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ D, ∀ h ∈ D ⊓ Gal N, c (g * h) = c g
def BlochKatoExponential : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (E : Cf l) (ψ : G → (OE E)ˣ), At l F P →
  FiniteDimensional ℚ_[l] E → LocalLiftingRing.Large E F P → IsHom (loc F P) ψ →
  ContinuousOn (fun g => ((ψ g : OE E) : Ql l)) (loc F P) → (∃ m, 0 < m ∧ ∀ g ∈ Ine P ⊓ Gal F, ψ g ^ m = 1) →
  ∃ c : Fin (PerfectRingCohomology.deg l F P) → G → OE E, (∀ i, ContinuousOn (fun g => (c i g : Ql l)) (loc F P) ∧
      Coc (loc F P) (fun g => integralCyclotomicChar E g * ψ g) (c i)) ∧
    (∀ (a : Fin _ → Ql l) (b : Ql l), (∀ g ∈ loc F P, ∑ i, a i * c i g = (eps l g * (ψ g : OE E) - 1) * b) → a = 0) ∧
    ∀ (a : Fin _ → Ql l) (b : Ql l) (σ : Rep 2 (Ol l)), IsRep (loc F P) σ → (∀ g ∈ loc F P, (gen σ g).val =
      !![1, (∑ i, a i * c i g + (eps l g * (ψ g : OE E) - 1) * b) * (eps l g * (ψ g : OE E))⁻¹;
        0, (eps l g * (ψ g : OE E))⁻¹]) → PadicHodge.D.IsPotentiallyCrystalline₂ F P σ ∧ PadicHodge.D.dR 2 l F P σ (eta l 2)
def IsLocallyConstantCyclotomicCocycle (k : Subfield (kl l)) (D : Subgroup G) (c : G → kl l) : Prop := Coc D (ek l) c ∧ IsOpenSubgroupInvariant D c ∧ ∀ g ∈ D, c g ∈ k
def CupProductIsCoboundary (D : Subgroup G) (η c : G → kl l) : Prop := ∃ c₁ : G → kl l, IsOpenSubgroupInvariant D c₁ ∧
  ∀ g ∈ D, ∀ h ∈ D, c₁ (g * h) = c₁ g + ek l g * c₁ h + ek l g * η g * c h
def IsAdditiveCharacterModL (D : Subgroup G) (η : G → ZMod l) : Prop := (∀ g ∈ D, ∀ h ∈ D, η (g * h) = η g + η h) ∧ IsOpenSubgroupInvariant D η
def KummerLocalCohomology : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb), l ≠ 2 → At l F P → ∃ v : (G → kl l) → kl l,
  (∀ c c' (a b : kl l), IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c → IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c' →
    v (fun g => a * c g + c' g + (ek l g - 1) * b) = a * v c + v c') ∧
  (∀ c c', (∀ g ∈ loc F P, c g = c' g) → v c = v c') ∧ (∀ k c, IsLocallyConstantCyclotomicCocycle k (loc F P) c → v c ∈ k) ∧
  (∀ (n : ℕ) (c : Fin n → G → kl l), PerfectRingCohomology.deg l F P + 1 + (if ∀ g ∈ loc F P, ek l g = 1 then 1 else 0) < n →
    (∀ i, IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) (c i)) → ∃ (a : Fin n → kl l) (b : kl l), a ≠ 0 ∧ ∀ g ∈ loc F P, ∑ i, a i * c i g = (ek l g - 1) * b) ∧
  (∀ η : G → ZMod l, IsAdditiveCharacterModL (loc F P) η → (∀ g ∈ Ine P ⊓ Gal F, η g = 0) → (∃ g ∈ loc F P, η g ≠ 0) →
    ∀ c, IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c → CupProductIsCoboundary (loc F P) (fun g => ((η g).val : kl l)) c → v c = 0) ∧
  ∃ η : G → ZMod l, IsAdditiveCharacterModL (loc F P) η ∧ ∃ c, IsLocallyConstantCyclotomicCocycle ⊥ (loc F P) c ∧ v c = 0 ∧ ¬ CupProductIsCoboundary (loc F P) (fun g => ((η g).val : kl l)) c
def PtT : Prop := ∀ (l : ℕ) [Fact l.Prime] w F P (ρb : Rep 2 (kl l)), TeichmullerResidualLocalData w F P ρb → (l : Zb) ∈ P →
  (∃ X : GL (Fin 2) (kl l), ∀ g ∈ loc F P, (X * ρb g * X⁻¹).val 1 0 = 0 ∧
    (X * ρb g * X⁻¹).val 0 0 = ek l g * (X * ρb g * X⁻¹).val 1 1) → ∃ σ, IsTeichmullerDetLocalLift w F P ρb σ
def LocalPointBlochKatoImplication : Prop := BlochKatoExponential → KummerLocalCohomology → PtT
def Lift2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (F : Fld) (ρb : Rep 2 (kl l)) k₀ Y, 24 < l → TR F →
  G.LargeResidualData G.cT F ρb k₀ Y → IsPrimeToLOrderCharacter (Gal F) w → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) →
  (∀ g ∈ Gal F, eK w g * (ρb g).val.det = 1) →
  ∃ R : Rep 2 (Ol l), H.PotCrystallineAnyRamificationRep F R ∧ (∀ g ∈ Gal F, eQ w g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal F, red R g = ρb g
def Lift2Of : Prop := KhareWintenbergerFixedDet → TeichmullerFamilyAtL → TeichmullerFamilyAwayFromL → PtL → PtT → FiniteInertiaPointOrSteinbergFamily → H.FinitenessOverCMField → G.LgK → G.ResidualPotentialAutomorphy 24 G.cT → Lift2
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.Q
def KummerLocalCohomologyValuation : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb), l ≠ 2 → At l F P → ∃ v : (G → kl l) → kl l,
  (∃ c, IsLocallyConstantCyclotomicCocycle ⊥ (loc F P) c ∧ v c ≠ 0) ∧
  (∀ c c' (a b : kl l), IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c → IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c' →
    v (fun g => a * c g + c' g + (ek l g - 1) * b) = a * v c + v c') ∧
  (∀ c c', (∀ g ∈ loc F P, c g = c' g) → v c = v c') ∧ (∀ k c, IsLocallyConstantCyclotomicCocycle k (loc F P) c → v c ∈ k) ∧
  (∀ (n : ℕ) (c : Fin n → G → kl l), PerfectRingCohomology.deg l F P + 1 + (if ∀ g ∈ loc F P, ek l g = 1 then 1 else 0) < n →
    (∀ i, IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) (c i)) → ∃ (a : Fin n → kl l) (b : kl l), a ≠ 0 ∧ ∀ g ∈ loc F P, ∑ i, a i * c i g = (ek l g - 1) * b) ∧
  (∀ η : G → ZMod l, IsAdditiveCharacterModL (loc F P) η → (∀ g ∈ Ine P ⊓ Gal F, η g = 0) → (∃ g ∈ loc F P, η g ≠ 0) →
    ∀ c, IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c → CupProductIsCoboundary (loc F P) (fun g => ((η g).val : kl l)) c → v c = 0) ∧
  ∃ η : G → ZMod l, IsAdditiveCharacterModL (loc F P) η ∧ ∃ c, IsLocallyConstantCyclotomicCocycle ⊥ (loc F P) c ∧ v c = 0 ∧ ¬ CupProductIsCoboundary (loc F P) (fun g => ((η g).val : kl l)) c
def PtTOf2 : Prop := BlochKatoExponential → KummerLocalCohomologyValuation → PtT
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open TotallyRealModularity.G (ek LargeResidualData cT PotCrystallineOddWeightRep)
noncomputable section
namespace TotallyRealModularity.Q
variable {l : ℕ} [Fact l.Prime]
def InertiaPrimeToLOrNormSqOne (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) : Prop :=
  (∃ e, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, ρb g ^ e = 1) ∨ (GaloisComparison.qq F P : ZMod l) ^ 2 = 1
def LocalPointsFiniteInertia : Prop := ∀ (l : ℕ) [Fact l.Prime] w F P (ρb : Rep 2 (kl l)), TeichmullerResidualLocalData w F P ρb → (l : Zb) ∉ P → InertiaPrimeToLOrNormSqOne F P ρb →
  ∃ σ, IsTeichmullerDetLocalLift w F P ρb σ
def LocalPointsFiniteInertiaImplication : Prop := KhareWintenbergerLifts.T.MinEx → LocalPointsFiniteInertia
def FiniteInertiaGlobalLift : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (F : Fld) (ρb : Rep 2 (kl l)) k₀ Y, 24 < l → TR F →
  LargeResidualData cT F ρb k₀ Y → IsPrimeToLOrderCharacter (Gal F) w → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) →
  (∀ g ∈ Gal F, eK w g * (ρb g).val.det = 1) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → InertiaPrimeToLOrNormSqOne F P ρb) →
  ∃ R : Rep 2 (Ol l), PotCrystallineOddWeightRep 1 0 F R ∧ (∀ g ∈ Gal F, eQ w g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal F, red R g = ρb g
def LiftTOf : Prop := KhareWintenbergerFixedDet → TeichmullerFamilyAtL → TeichmullerFamilyAwayFromL → PtL → PtT → LocalPointsFiniteInertia → H.FinitenessOverCMField → G.LgK → G.ResidualPotentialAutomorphy 24 cT → FiniteInertiaGlobalLift
def SerreAnyOf : Prop := FiniteInertiaGlobalLift → G.FontaineMazurOddWeight 24 cT → D.LargeImageCriterion → G.LgK → H.TwU → SerreNebentypus.T.NebentypusFormOfModel → WeightTwoIffInfinitesimalCharacter → NumberFieldModelExists → SerreBarAny
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Module
open PolarisedDeformation (integralCyclotomicChar One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)
namespace TotallyRealModularity.Q
set_option linter.unusedVariables false
def Glob : Prop := All fun _ _ w E F T ρb => ∃ (C : CompleteNoetherianLocalAlgebra E) (r : _) (γ : _), IsFr w F T ρb C r γ
def TraceZeroAdjointSetup : Prop := All fun l _ w E F T ρb => ∃ (D : Ad E F F ρb) (a a' : G → M0 D.k ≃ₗ[D.k] M0 D.k) (B : _), IsAd D a ∧
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k _ _ a a' B T ∧ (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) ∧ PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} ∧
  finrank D.k (M0 D.k) = 3
def Cnt : Prop := All fun _ _ w E F T ρb => ∀ (D : Ad E F F ρb) a (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (x : Fin g → C.R),
  IsAd D a → AreUniversalLocalLifts F ρb Rv ρv → IsFr w F T ρb C r γ → Cls F ρv r γ f →
  maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C →
  finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + T.card ≤ g
def DeformationRelationBound : Prop := All fun l _ w E F T ρb => ∀ (D : Ad E F F ρb) a a' B (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (f' : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R) (π : R.R →ₐ[OE E] C.R), IsAd D a →
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) → PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} →
  finrank D.k (M0 D.k) = 3 → AreUniversalLocalLifts F ρb Rv ρv → IsFr w F T ρb C r γ → Cls F ρv r γ f → IsCop Rv g R f' x →
  Function.Surjective π → (∀ P, π.comp (f' P) = f P) →
  RingHom.ker π ≤ maximalIdeal R.R ^ 2 ⊔ lam R ⊔ loI f' (fun _ => maximalIdeal _) →
  ∃ (n : ℕ) (b : Fin n → R.R), RingHom.ker π = loI f' (fun P => dI w (loc F P.1) (Rv P) (ρv P)) ⊔ Ideal.span (Set.range b) ∧
    n + 3 ≤ finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F
def DeformationRelationBoundReduction : Prop := PolarisedDeformation.GreenbergWilesCohomology.LiftingObstructions → DeformationRelationBound
def KhareWintenbergerFixedDetReduction : Prop := Glob → TraceZeroAdjointSetup → TotallyRealModularity.KhareWintenbergerLifts.T.Pres → Cnt → DeformationRelationBound → KhareWintenbergerFixedDet
end TotallyRealModularity.Q
open TotallyRealModularity.Q
open TotallyRealModularity.InverseCyclotomicDetLifts (det_push)

namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → (Ol l)ˣ}

theorem coeffCharacter_eq_one {g : G} (h : w g = 1) : wE w E g = 1 := by
  unfold wE
  split_ifs with c
  · exact Subtype.ext (by simp [h])
  · rfl

theorem coe_coeffCharacter {g : G} (h : ((w g : Ol l) : Ql l) ∈ E) : ((wE w E g : OE E) : Ql l) = ((w g : Ol l) : Ql l) := by
  simp [wE, h]

theorem globalLift_push_fixedDet {B A : CompleteNoetherianLocalAlgebra E} {s : Rep 2 B.R} (h : IsFixedDetGlobalLift w F T ρb B s) (f : B.R →ₐ[OE E] A.R) :
    IsFixedDetGlobalLift w F T ρb A (push (f : B.R →+* A.R) s) := by
  refine ⟨lift_push h.lift f fun _ hx => map_max f hx, fun g hg => ?_, fun P hP hO g hg => ?_⟩
  · have := congrArg f (h.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [det_push]
    exact this
  · change Matrix.GeneralLinearGroup.map _ (s g) = 1
    rw [h.unr P hP hO g hg, map_one]

def IsUniversalFixedDetLift (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Prop :=
  IsFixedDetGlobalLift w F T ρb R ρ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R), IsFixedDetGlobalLift w F T ρb A σ →
    ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ Gal F, push (f : R.R →+* A.R) ρ g = σ g

theorem frame (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} (h : IsUniversalFixedDetLift w F T ρb R ρ) :
    ∃ (C : CompleteNoetherianLocalAlgebra E) (r : Rep 2 C.R) (γ : T → GL (Fin 2) C.R), IsFr w F T ρb C r γ := by
  classical
  let e := Fintype.equivFin (T × Fin 2 × Fin 2)
  obtain ⟨⟨C, f, x, hc⟩, -⟩ := PolarisedDeformation.C.cop l E Unit (fun _ => R) (Fintype.card (T × Fin 2 × Fin 2)) fd
  let j := f ()
  have hx0 : ∀ k, rr C (x k) = 0 := fun k => RingHom.mem_ker.1 (by rw [ker_residueMap]; exact hc.mem k)
  have hm : ∀ (P : T) i i', rr C ((1 + Matrix.of fun i i' => x (e (P, i, i')) :
      Matrix (Fin 2) (Fin 2) C.R) i i') = (1 : GL (Fin 2) (kl l)).val i i' := fun P i i' => by
    by_cases hi : i = i' <;> simp [Matrix.add_apply, hi, hx0]
  choose γ hγ using fun P : T => GL_lift C (1 + Matrix.of fun i i' => x (e (P, i, i'))) 1 (hm P)
  refine ⟨C, push (j : R.R →+* C.R) ρ, γ, globalLift_push_fixedDet h.1 j, fun P i i' => ?_, fun A σ γ' hσ hγ' => ?_⟩
  · rw [hγ P]; simpa using hc.mem _
  · obtain ⟨f₀, hf₀, hu⟩ := h.2 A σ hσ
    obtain ⟨φ, ⟨h1, h2⟩, h3⟩ := hc.up A (fun _ => f₀)
      (fun k => ((γ' (e.symm k).1).val - 1) (e.symm k).2.1 (e.symm k).2.2) fun k => hγ' _ _ _
    have hφj : φ.comp j = f₀ := h1 ()
    refine ⟨φ, ⟨fun g hg => ?_, fun P => ?_⟩, fun ψ ⟨k1, k2⟩ => h3 ψ ⟨fun _ => ?_, fun k => ?_⟩⟩
    · rw [InverseCyclotomicDetLifts.push_push, ← hf₀ g hg, ← hφj]; rfl
    · refine Units.ext (Matrix.ext fun i i' => ?_)
      have := h2 (e (P, i, i'))
      simp only [Equiv.symm_apply_apply] at this
      change φ ((γ P).val i i') = _
      rw [hγ P, Matrix.add_apply, map_add, Matrix.of_apply, this, Matrix.sub_apply]
      by_cases hi : i = i' <;> simp [Matrix.one_apply, hi]
    · refine hu _ fun g hg => ?_
      rw [← k1 g hg, InverseCyclotomicDetLifts.push_push]; rfl
    · have := congrArg (fun u : GL (Fin 2) A.R => u.val (e.symm k).2.1 (e.symm k).2.2) (k2 (e.symm k).1)
      change ψ ((γ (e.symm k).1).val _ _) = _ at this
      rw [hγ, Matrix.add_apply, map_add, Matrix.of_apply] at this
      simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
      rw [Matrix.sub_apply, ← this]
      by_cases hi : (e.symm k).2.1 = (e.symm k).2.2 <;> simp [Matrix.one_apply, hi]

theorem univ (h : TeichmullerResidualData w F T E ρb) : ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R), IsUniversalFixedDetLift w F T ρb R ρ := by
  obtain ⟨B, hB⟩ := PolarisedDeformation.df2.exists_finset_off_imp_out_and_not_same F T h.reps.1 (Fin.elim0 : Fin 0 → Ideal Zb) (fun i => i.elim0)
  let Z : Set G := {g | ∃ P : Ideal Zb, P.IsMaximal ∧ PolarisedDeformation.GreenbergWilesCohomology.Out F T P ∧ g ∈ Ine P ⊓ Gal F}
  obtain ⟨R₀, ρ₀, hU⟩ := PolarisedDeformation.df2.univExZ h.fd (Gal F) Z (fun g ⟨_, _, _, hg⟩ => hg.2) ρb h.ovr
    (fun g ⟨P, hP, hO, hg⟩ => h.unr P hP hO g hg) (fun N' fN' => by
      obtain ⟨Γ, h1, h2⟩ := PolarisedDeformation.df2.mazur_condition_of_trivial_on_inertia (Fact.out : l.Prime) F h.tr.1 B N' fN'
      exact ⟨Γ, h1, fun Q' _ f hf hs hz hp => h2 Q' f hf hs
        (fun P hP hB' g hg => hz g ⟨P, hP, (hB P hB').1, hg⟩) hp⟩)
  have hred : ∀ g ∈ Gal F, (rr R₀).mapMatrix (ρ₀ g).val = (ρb g).val := fun g hg =>
    congrArg Units.val ((red_iff R₀ _ _).1 (hU.1.1.red g hg))
  have hJ : dI w (Gal F) R₀ ρ₀ ≤ maximalIdeal R₀.R := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, ← ker_residueMap, RingHom.mem_ker, map_sub, map_mul, residueMap_algebraMap₃, RingHom.map_det,
      hred g hg, map_one, h.det g hg, sub_self]
  let R := quotientCompleteLocal R₀ _ hJ
  let π : R₀.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) _
  refine ⟨R, push (π : R₀.R →+* R.R) ρ₀, ⟨lift_push hU.1.1 π fun _ hr => map_max π hr,
    fun g hg => ?_, fun P hP hO g hg => ?_⟩, fun A σ hσ => ?_⟩
  · have : π (algebraMap _ R₀.R (eO w E g) * (ρ₀ g).val.det - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨g, hg, rfl⟩)
    rw [map_sub, map_mul, AlgHom.commutes, map_one, sub_eq_zero] at this
    rw [det_push]
    exact this
  · change Matrix.GeneralLinearGroup.map _ (ρ₀ g) = 1
    rw [hU.1.2 g ⟨P, hP, hO, hg⟩, map_one]
  · obtain ⟨f₀, hf₀, hu⟩ := hU.2 A σ hσ.lift fun g ⟨P, hP, hO, hg⟩ => hσ.unr P hP hO g hg
    have hk : dI w (Gal F) R₀ ρ₀ ≤ RingHom.ker f₀ := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, AlgHom.commutes, map_one, sub_eq_zero]
      have := hσ.det g hg
      rw [← hf₀ g hg, det_push] at this
      exact this
    refine ⟨Ideal.Quotient.liftₐ _ f₀ hk, fun g hg => ?_, fun f' hf' => ?_⟩
    · rw [InverseCyclotomicDetLifts.push_push, ← hf₀ g hg]; rfl
    · refine Ideal.Quotient.algHom_ext _ (hu (f'.comp π) fun g hg => ?_)
      rw [← hf' g hg, InverseCyclotomicDetLifts.push_push, AlgHom.comp_toRingHom]

end TotallyRealModularity.H.o
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
open DworkFamily (Jac K0)
open DworkFamily.M (HasFrobeniusFixedEntries)
open TotallyRealModularity.D (RankTwoDworkFamily RankTwoDworkParameters Ord WeightZeroOneTwistedFibre Mon)
open TotallyRealModularity.G (ek IsResiduallyAutomorphicOverCM PotCrystallineRegularWeightRep IsAttachedUnitaryOfWeight)
noncomputable section
namespace TotallyRealModularity.ResiduallyIrreducible
def DicksonContainsSL2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup (GL (Fin 2) (kl l))), 7 ≤ l → Finite H → l ∣ Nat.card H →
  (∀ V : Submodule (kl l) (Fin 2 → kl l), (∀ h ∈ H, ∀ v ∈ V, h.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
  ∃ Y : GL (Fin 2) (kl l), ∀ s : GL (Fin 2) (kl l), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl l))) →
    Y * s * Y⁻¹ ∈ H
def IrreducibleImpliesAdequate : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) (ρb : Rep 2 (kl l)), 7 ≤ l → FiniteDimensional ℚ L → IsOpenKernelHom (Gal L) ρb →
  Irr (Gal L ⊓ Gal (cyc l)) ρb → Big L ρb
def IrreducibleAdequateImplication : Prop := DicksonContainsSL2 → D.LargeImageCriterion → DworkFamily.F.AdequateOfCoprimeOrder → IrreducibleImpliesAdequate
def EvenCharacterSquareRealQuadratic : Prop := ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (δ : G → (kl l)ˣ), l ≠ 2 → TR F → FiniteDimensional ℚ X →
  GalOver F X → IsOpenKernelHom (Gal F) δ → (∀ c, IsComplexConjugation₄ c → δ c = 1) → ∃ (F' : Fld) (ψ : G → (kl l)ˣ), TR F' ∧ SolStep F F' ∧ LinearlyDisjointFromGalois F F' X ∧
    IsOpenKernelHom (Gal F') ψ ∧ ∀ g ∈ Gal F', ψ g ^ 2 = δ g
variable {l : ℕ} [Fact l.Prime]
structure Base (B : Fld) (ρb : Rep 2 (kl l)) (N f : ℕ) : Prop where
  tr : TR B
  par : RankTwoDworkParameters N
  ndvd : ¬ l ∣ N
  ord : Ord N l f
  le : K0 N 2 (N - 1) ≤ B
  fz : IsOpenKernelHom (Gal B) ρb
  rat : ∃ Z : GL (Fin 2) (kl l), ∀ g ∈ Gal B, HasFrobeniusFixedEntries (l ^ f) (Z⁻¹ * ρb g * Z) ∧ ek l g * (ρb g).val.det = 1
  irr : Irr (Gal (B ⊔ cyc N) ⊓ Gal (cyc l)) ρb
structure IsOddCyclotomicIrreducible (F : Fld) (ρb : Rep 2 (kl l)) : Prop where
  fz : IsOpenKernelHom (Gal F) ρb
  odd : ∀ c, IsComplexConjugation₄ c → (ρb c).val.det = -1
  irr : Irr (Gal F ⊓ Gal (cyc l)) ρb
def BaseEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ρb : Rep 2 (kl l)), l ≠ 2 → TR F → FiniteDimensional ℚ X →
  GalOver F X → IsOddCyclotomicIrreducible F ρb → ∃ (B : Fld) (ψ : G → (kl l)ˣ) (N f : ℕ), SolStep F B ∧ LinearlyDisjointFromGalois F B X ∧ IsOpenKernelHom (Gal B) ψ ∧
    Base B (TensorProductLifting.tw ρb ψ) N f
def BaseExOf : Prop := EvenCharacterSquareRealQuadratic → D.ExistsCoprimeModulusOfOrder → BaseEx
def CurveFrobeniusGenerating : Prop := ∀ (N p q l : ℕ) [Fact p.Prime] [Fact l.Prime] jp jl (Jp : Jac p jp) (Jl : Jac l jl) (Fp : RankTwoDworkFamily N p jp Jp)
  (Fl : RankTwoDworkFamily N l jl Jl) Yp Yl (F X : Fld) (ρb : Rep 2 (kl p)) (Z : GL (Fin 2) (kl p)) (B₀ : Finset ℕ), RankTwoDworkParameters N → p ≠ 2 → ¬ p ∣ N → ¬ l ∣ N →
  (∃ f, 0 < f ∧ q = p ^ f) → q ^ 2 < l → Mon Fp q Yp → Mon Fl l Yl → TR F → K0 N 2 (N - 1) ≤ F → IsOpenKernelHom (Gal F) ρb →
  (∀ g ∈ Gal F, HasFrobeniusFixedEntries q (Z⁻¹ * ρb g * Z) ∧ ek p g * (ρb g).val.det = 1) → FiniteDimensional ℚ X → GalOver F X →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ σ ∈ loc F P, ρb σ = 1 ∧ red (WeightZeroOneTwistedFibre Fp 0) σ = 1) →
  ∃ (F' : Fld) (a : Qb), GalOver F F' ∧ TR F' ∧ a ∈ F' ∧ a ^ N ≠ 1 ∧ Iso (Gal F') ρb (red (WeightZeroOneTwistedFibre Fp a)) ∧
    Iso (Gal F') (red (WeightZeroOneTwistedFibre Fl 0)) (red (WeightZeroOneTwistedFibre Fl a)) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal F' ∧ ∀ O, IsValuationRingOf O P → O.valuation a < 1) ∧
    ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Off B₀ P ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X ∧
      ∀ s ∈ Gal F, Dec (s • P) ≤ Gal F' ∧ Unram F' (s • P) (WeightZeroOneTwistedFibre Fl a)
def CurveFrobeniusGeneratingImplication : Prop := MoretBaillyTheory.MoretBaillyTotallyReal → DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → D.DworkFibreDeterminant → ChebotarevDegreeOne₂ → CurveFrobeniusGenerating
def ResidualPotentialAutomorphyDisjoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (B X : Fld) (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (N f : ℕ), 24 < l →
  Base B ρb N f → FiniteDimensional ℚ X → GalOver B X → ∃ (K E₀ L : Fld) (_ : NumberField L) (_ : IsCMField L),
    L = K ⊔ E₀ ∧ GalOver B K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧ LinearlyDisjointFromGalois B L X ∧ IsResiduallyAutomorphicOverCM ι L ρb
def PotAutomorphyDisjointImplication : Prop := DworkFamily.DworkFamilyNonempty → D.DworkFamilyMonodromyStatement → D.DworkFibreDeterminant → CurveFrobeniusGenerating → D.DworkFibreWeights → D.FermatFibreAutomorphicLargeImage → D.DworkChangeOfPrime → D.SplitAutomorphyLiftingStep → ResidualPotentialAutomorphyDisjoint
def FontaineMazurIrreducibleFiniteInertia : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l)
  (R : Rep 2 (Ol l)), 24 < l → TR F → PotCrystallineRegularWeightRep w h F R → AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F R → Irr (Gal F ⊓ Gal (cyc l)) (red R) →
  ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π
def FontaineMazurIrreducibleAnyRamification : Prop := ∃ C : ℕ, ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l)
  (R : Rep 2 (Ol l)), C < l → TR F → PotCrystallineRegularWeightRep w h F R → 4 < (Gal (cyc l)).relIndex (Gal F) →
  Irr (Gal F ⊓ Gal (cyc l)) (red R) → ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin 2), IsAttachedUnitaryOfWeight ι w h R π
def FiniteOrderUntwisting : Prop := ∀ (l : ℕ) (w : ℤ) [Fact l.Prime] (B : Fld) [NumberField B] (ι : Ql l ≃+* ℂ) (h : HodgeTateWeightFamily l) (R : Rep 2 (Ol l))
  (θ : G → (Ol l)ˣ) (π : AutomorphicRepresentationsGL.Cusp B (Fin 2)), TR B → IsRep (Gal B) R → IsOpenKernelHom (Gal B) θ → (∀ c, IsComplexConjugation₄ c → θ c ^ 2 = 1) →
  IsAttachedUnitaryOfWeight ι w h (TensorProductLifting.tw R θ) π → ∃ π' : AutomorphicRepresentationsGL.Cusp B (Fin 2), IsAttachedUnitaryOfWeight ι w h R π'
def FontaineMazurIrreducibleImplication : Prop := AutomorphyLifting.X.LiftWF → AutomorphyLifting.X.LiftMF → AutomorphyLifting.E.At → G.ThX → G.DisjointCMDescentRegular → G.SolubleDescentRegularWeight → IrreducibleImpliesAdequate → BaseEx → ResidualPotentialAutomorphyDisjoint → FiniteOrderUntwisting →
  FontaineMazurIrreducibleFiniteInertia ∧ FontaineMazurIrreducibleAnyRamification
def GlobalLiftOddIrreducible : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (F : Fld) (ρb : Rep 2 (kl l)), 24 < l → TR F →
  IsOddCyclotomicIrreducible F ρb → Q.IsPrimeToLOrderCharacter (Gal F) w → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) → (∀ g ∈ Gal F, Q.eK w g * (ρb g).val.det = 1) →
  ∃ R : Rep 2 (Ol l), H.PotCrystallineAnyRamificationRep F R ∧ (∀ g ∈ Gal F, Q.eQ w g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal F, red R g = ρb g
def LiftIOf : Prop := Q.KhareWintenbergerFixedDet → Q.TeichmullerFamilyAtL → Q.TeichmullerFamilyAwayFromL → Q.PtL → Q.PtT → Q.FiniteInertiaPointOrSteinbergFamily → H.FinitenessOverCMField → IrreducibleImpliesAdequate → BaseEx → ResidualPotentialAutomorphyDisjoint → GlobalLiftOddIrreducible
end TotallyRealModularity.ResiduallyIrreducible
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC normOfPlaceUnder IsComplexConjugation₄)
open TotallyRealModularity.G (repOverIntegralClosure)
noncomputable section
namespace TotallyRealModularity.ResiduallyIrreducible
structure CrystallineSystemMemberRegular {l : ℕ} [Fact l.Prime] (w : ℕ) (k M : Fld) (a d : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l])
    (ρ : Rep 2 ℤ_[l]) : Prop where
  rep : IsRep (Gal k) (repOverIntegralClosure ρ)
  frob : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → Unram k P ρ ∧ ∀ φ, IsFrob k P φ →
    (((ρ φ⁻¹).val.trace : ℤ_[l]) : ℚ_[l]) = lam (a P) ∧ (((ρ φ⁻¹).val.det : ℤ_[l]) : ℚ_[l]) = lam (d P)
  cr : ∃ h : HodgeTateWeightFamily l, (∀ j, ∃ x y : ℤ, 0 ≤ x ∧ x < y ∧ x + y = w ∧ h j = {x, y}) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 2 l k P (repOverIntegralClosure ρ) ∧ PadicHodge.D.dR 2 l k P (repOverIntegralClosure ρ) h
def IrrW : Prop := ∀ (w n : ℕ) (k M N : Fld) (a d : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), TR k → FiniteDimensional ℚ M →
  FiniteDimensional ℚ N → 0 < n → (∀ P, IsIntegral ℤ (a P)) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → d P ^ n = (normOfPlaceUnder k P : M) ^ (w * n) ∧
    ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + σ (d P) = 0 → ‖α‖ = √(normOfPlaceUnder k P) ^ w) →
  (∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ ρ, CrystallineSystemMemberRegular w k M a d B lam ρ) →
  ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]), b < l ∧ SplC l N ∧ SplC l k ∧ ∀ ρ, CrystallineSystemMemberRegular w k M a d B lam ρ →
    Irr (Gal k ⊓ Gal (cyc l)) (red (repOverIntegralClosure ρ))
def IrrWOf : Prop := G.CrystallineInertiaParallelWeight → IrrW
def SysWOf : Prop := ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime → IrrW → ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular
def FontaineMazurIrreducibleTransfer : Prop := FontaineMazurIrreducibleFiniteInertia → FontaineMazurIrreducibleAnyRamification → RamanujanSelberg.Up → ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime
def SerreIOf : Prop := GlobalLiftOddIrreducible → FontaineMazurIrreducibleAnyRamification → SerreNebentypus.T.NebentypusFormOfModel → WeightTwoIffInfinitesimalCharacter → NumberFieldModelExists → ResiduallyIrreducibleStatements.SerreIrr
end TotallyRealModularity.ResiduallyIrreducible
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Module TotallyRealModularity.Q TotallyRealModularity.TraceZeroAdjoint
open PolarisedDeformation (integralCyclotomicChar Ad)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)

noncomputable section
namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → (Ol l)ˣ}

lemma twistedCyclotomic_eq_cyclotomic {g : G} (hw : w g = 1) : eO w E g = integralCyclotomicChar E g := by
  rw [eO, coeffCharacter_eq_one hw, mul_one]

variable (D : Ad E F F ρb) (h : TeichmullerResidualData w F T E ρb)
include h

lemma rho_hom : IsHom (Gal F) D.ρ := IsHom.of_push D.ι.injective h.ovr.1 D.ρ_eq
lemma two_ne : (2 : D.k) ≠ 0 := fun h2 => by
  obtain ⟨m, hm⟩ := ((Fact.out : l.Prime).eq_two_or_odd').resolve_left h.two
  have hl : (l : D.k) = 0 := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  have e := congrArg (Nat.cast : ℕ → D.k) hm
  rw [hl] at e
  push_cast at e
  rw [h2, zero_mul, zero_add] at e
  exact one_ne_zero e.symm
lemma e_det {g : G} (hg : g ∈ Gal F) : algebraMap (OE E) D.k (eO w E g) * (D.ρ g).val.det = 1 :=
  D.ι.injective (by
    have := h.det g hg
    rw [← D.ρ_eq g hg] at this
    rw [map_mul, map_one, PolarisedDeformation.df4.ι_alg, RingHom.map_det]
    exact this)

theorem setup : PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) (aD D) (aD' D) (TraceForm₂ D.k) T where
  prime := Fact.out
  tr := h.tr
  fin := PolarisedDeformation.df4.fin_k h.fd
  char := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  fd := inferInstance
  fd' := inferInstance
  hom g hg x hx := by
    show cn (D.ρ (g * x)) = cn (D.ρ g) * cn (D.ρ x)
    rw [rho_hom D h g hg x hx, conjAction_mul₂]
  hom' g hg x hx := by
    have e1 : aD D (g * x) = aD D g * aD D x := by
      show cn (D.ρ (g * x)) = cn (D.ρ g) * cn (D.ρ x)
      rw [rho_hom D h g hg x hx, conjAction_mul₂]
    ext1 X
    show aD' D (g * x) X = aD' D g (aD' D x X)
    simp only [aD'_apply, map_smul, smul_smul, e1, PolarisedDeformation.df3.e_mul]
    rw [mul_comm (D.e x)]
    rfl
  sm := by
    obtain ⟨N, hN, hN1⟩ := h.ovr.2.1
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    show cn (D.ρ g) = 1
    rw [PolarisedDeformation.df4.ρ_one D hg (hN1 g hg hgN), conjAction_one₂]
  left m hm := nd (two_ne D h) hm
  right m' hm := nd (two_ne D h) fun Y => by
    rw [traceForm_apply₃, Matrix.trace_mul_comm, ← traceForm_apply₃]; exact hm Y
  tw g hg n hn m m' := by
    rw [aD'_apply, map_smul, PolarisedDeformation.df3.e_cyc D hn, smul_eq_mul]
    congr 1
    rw [traceForm_apply₃, traceForm_apply₃]
    show ((D.ρ g).val * m.1 * (D.ρ g)⁻¹.val * ((D.ρ g).val * m'.1 * (D.ρ g)⁻¹.val)).trace = _
    rw [show (D.ρ g).val * m.1 * (D.ρ g)⁻¹.val * ((D.ρ g).val * m'.1 * (D.ρ g)⁻¹.val) =
      (D.ρ g).val * (m.1 * m'.1) * (D.ρ g)⁻¹.val by simp [Matrix.mul_assoc], trace_conj_GL2]
  reps := h.reps
  ne := h.ne
  ell := h.ell
  unr P hP hO g hg := by
    show cn (D.ρ g) = 1
    rw [PolarisedDeformation.df4.ρ_one D hg.2 (h.unr P hP hO g hg), conjAction_one₂]

lemma rk_le {c : G} (hc : c ∈ Gal F) (cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : PolarisedDeformation.GreenbergWilesCohomology.rk (aD D) c ≤ 1 := by
  have hsq : D.ρ c * D.ρ c = 1 := by
    rw [← rho_hom D h c hc c hc, PolarisedDeformation.df3.conj_sq cc]
    simpa using (rho_hom D h).one
  have hM : (D.ρ c).val * (D.ρ c).val = 1 := congrArg Units.val hsq
  have hd : (D.ρ c).val.det = -1 := by
    have := e_det D h hc
    rw [twistedCyclotomic_eq_cyclotomic (h.even c hc cc), ← PolarisedDeformation.df4.e_eq D c, e_conj D cc] at this
    linear_combination -this
  have hinv : (D.ρ c)⁻¹ = D.ρ c := inv_eq_of_mul_eq_one_left hsq
  let m : M0 D.k := ⟨(D.ρ c).val, mem_ker_traceLinearMap.2 (m_tr hM hd)⟩
  have hle : LinearMap.range ((LinearMap.id : M0 D.k →ₗ[D.k] M0 D.k) + (aD D c : M0 D.k →ₗ[D.k] M0 D.k)) ≤
      Submodule.span D.k {m} := by
    rintro _ ⟨X, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(X.1 * (D.ρ c).val).trace, Subtype.ext ?_⟩
    show (X.1 * (D.ρ c).val).trace • (D.ρ c).val = X.1 + (D.ρ c).val * X.1 * (D.ρ c)⁻¹.val
    rw [hinv]
    exact (rng_key hM hd (mem_ker_traceLinearMap.1 X.2)).symm
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({m} : Set (M0 D.k))).trans (by simp))

lemma h0 : PolarisedDeformation.GreenbergWilesCohomology.H0 F (aD' D) ⊆ {0} := by
  intro m hm
  have hcomm : ∀ g ∈ Gal F ⊓ Gal (cyc l), (D.ρ g).val * m.1 = m.1 * (D.ρ g).val := fun g hg => by
    have e1 : D.e g = 1 := by
      simpa using PolarisedDeformation.df3.e_cyc D (g := g) (n := 1) (fun z hz => by
        rw [pow_one]; exact mem_Gal.1 hg.2 z (IntermediateField.subset_adjoin _ _ hz))
    have e2 := hm g hg.1
    rw [aD'_apply, e1, one_smul] at e2
    have e3 : (D.ρ g).val * m.1 * (D.ρ g)⁻¹.val = m.1 := congrArg Subtype.val e2
    conv_rhs => rw [← e3]
    rw [Matrix.mul_assoc _ _ (D.ρ g).val, Units.inv_mul, Matrix.mul_one]
  have hsp := PolarisedDeformation.df3.span_desc (by norm_num) D.ι (H := Gal F ⊓ Gal (cyc l)) (ρb := ρb) (fun g => (D.ρ g).val)
    (fun x hx y hy => h.ovr.1 x hx.1 y hy.1) h.irr (fun g hg => by rw [← D.ρ_eq g hg.1]; rfl)
  have hall : ∀ Y : Matrix (Fin 2) (Fin 2) D.k, Y * m.1 = m.1 * Y := fun Y => by
    have hY : Y ∈ Submodule.span D.k ((fun g => (D.ρ g).val) '' (Gal F ⊓ Gal (cyc l) : Subgroup G)) := hsp ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hcomm g hg
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
    | smul a x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := m.1) fun i j _ => hall _
  have ht := mem_ker_traceLinearMap.1 m.2
  rw [← hc] at ht
  simp at ht
  have hc0 : c = 0 := ht.resolve_left (two_ne D h)
  exact Subtype.ext (by rw [← hc, hc0]; simp)

end TotallyRealModularity.H.o
namespace TotallyRealModularity
theorem H.o.traceZeroAdjoint_holds : Q.TraceZeroAdjointSetup := fun _ _ w E F T ρb h => by
  obtain ⟨D⟩ := TraceZeroAdjoint.ad_ne h.fd h.ovr
  exact ⟨D, TraceZeroAdjoint.aD D, TraceZeroAdjoint.aD' D, TraceZeroAdjoint.TraceForm₂ D.k, fun g _ X => rfl, H.o.setup D h, fun c hc cc => H.o.rk_le D h hc cc,
    H.o.h0 D h, TraceZeroAdjoint.fr3⟩
end TotallyRealModularity

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A Module IsLocalRing TrivSqZeroExt PolarisedDeformation.df4 TotallyRealModularity.Q TotallyRealModularity.TraceZeroAdjoint
open PolarisedDeformation (integralCyclotomicChar Ad One Cls AreUniversalLocalLifts loI lam)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)

noncomputable section
namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {D : Ad E F F ρb} [Finite D.k] {w : G → (Ol l)ˣ}

lemma ρ0_hom (h : TeichmullerResidualData w F T E ρb) : IsHom (Gal F) (ρ0 D) := fun x hx y hy => by
  simp only [ρ0, push]; rw [rho_hom D h x hx y hy, map_mul]
lemma residualRep_levelCoprimality_fixedDet (h : TeichmullerResidualData w F T E ρb) {H : Subgroup G} (hH : H ≤ Gal F) : Sm H (ρ0 D) :=
  smooth_of_smooth_pair h.ovr.2.1 h.ovr.2.1 fun g hg h1 _ => by
    simp only [ρ0, push]; rw [ρ_one D (hH hg) (h1 (hH hg)), map_one]
lemma ρ0_lift (h : TeichmullerResidualData w F T E ρb) {H : Subgroup G} (hH : H ≤ Gal F) :
    IsLift E H ρb (maximalIdeal (DualNumberObject D).R) (ρ0 D) :=
  lift_of D hH (fun x hx y hy => ρ0_hom h x (hH hx) y (hH hy)) (residualRep_levelCoprimality_fixedDet h hH) fun _ _ => gm_rho_gm_il D _

lemma snd_eq_zero_of_trivial_deformation (h : TeichmullerResidualData w F T E ρb) {A : CompleteNoetherianLocalAlgebra E} {ρv : Rep 2 A.R} {H : Subgroup G} (hH : H ≤ Gal F)
    (hU : IsUniv E H ρb A ρv) (u : A.R →ₐ[OE E] (DualNumberObject D).R)
    (hu : ∀ g ∈ H, push (u : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g) (m : A.R) : snd (u m) = 0 := by
  have h0 : ∀ g ∈ H, push ((il D).comp (res D A) : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g := fun g hg => by
    rw [ρ0, push, push, ← lift_red D hH hU.1 hg]; rfl
  rw [(hU.2 (DualNumberObject D) (ρ0 D) (ρ0_lift h hH)).unique hu h0]; rfl

variable {a : G → M0 D.k ≃ₗ[D.k] M0 D.k} {z : (Gal F → M0 D.k) × (T → M0 D.k)}

lemma globalLift_dualNumber_of_mem_fixedDet (h : TeichmullerResidualData w F T E ρb) (hA : IsAd D a) (hz : z ∈ PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0) :
    IsFixedDetGlobalLift w F T ρb (DualNumberObject D) (TraceZeroAdjoint.sg z) := by
  obtain ⟨⟨h1, N, fN, h2⟩, h3, h4, -⟩ := hz
  have hom : IsHom (Gal F) (TraceZeroAdjoint.sg (D := D) z) := fun x hx y hy => by
    have e : cb z (x * y) = cb z x + D.ad x (cb z y) := by
      rw [cochain_apply_of_mem z hx, cochain_apply_of_mem z hy, cochain_apply_of_mem z (mul_mem hx hy), ad_a hA hx]
      exact congrArg Subtype.val (h1 ⟨x, hx⟩ ⟨y, hy⟩)
    simp only [TraceZeroAdjoint.sg]
    rw [e, I0_add, ρ0_hom h x hx y hy, mul_assoc, mul_assoc, ← mul_assoc (ρ0 D x), ρ0_conj D hx, mul_assoc]
  refine ⟨lift_of D le_rfl hom ?_ fun g hg => ?_, fun g hg => ?_, fun P hP ho g hg => ?_⟩
  · refine smooth_of_smooth_pair (f := fun g => I0 D (cb z g)) (H := Gal F)
      ⟨N, fN, fun g hg h' => ?_⟩ (residualRep_levelCoprimality_fixedDet (D := D) h le_rfl) fun g hg e1 e2 => ?_
    · beta_reduce; rw [cochain_apply_of_mem z hg, h2 ⟨g, hg⟩ h']; exact I0_zero D
    · simp only [TraceZeroAdjoint.sg]; rw [e1 hg, e2 hg, mul_one]
  · simp only [TraceZeroAdjoint.sg]
    rw [map_mul, (one_iff D).1 (I0_one D _), one_mul]
    exact gm_rho_gm_il D _
  · simp only [TraceZeroAdjoint.sg]
    rw [Units.val_mul, Matrix.det_mul, I0_det ?_, one_mul]
    · have e := congrArg (il D) (e_det D h hg)
      rw [map_mul, map_one] at e
      have e1 : algebraMap (OE E) (DualNumberObject D).R (eO w E g) = il D (algebraMap _ D.k (eO w E g)) :=
        (AlgHom.commutes _ _).symm
      have e2 : (ρ0 D g).val.det = il D (D.ρ g).val.det :=
        ((il D : D.k →+* (DualNumberObject D).R).map_det (D.ρ g).val).symm
      rw [e1, e2]; exact e
    · rw [cochain_apply_of_mem z hg]; exact mem_ker_traceLinearMap.1 (z.1 ⟨g, hg⟩).2
  · simp only [TraceZeroAdjoint.sg]
    have hc : cb z g = 0 := by
      rw [cochain_apply_of_mem z hg.2, h4 P hP ho (fun _ h => absurd h (Finset.notMem_empty _)) _ hg.1]; rfl
    rw [hc, I0_zero, one_mul, ρ0, push, ρ_one D hg.2 (h.unr P hP ho g hg), map_one]

theorem cnt_aux (h : TeichmullerResidualData w F T E ρb) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {C : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R}
    {γ : T → GL (Fin 2) C.R} {f : ∀ P, (Rv P).R →ₐ[OE E] C.R} {g : ℕ} {x : Fin g → C.R}
    (hA : IsAd D a) (hL : AreUniversalLocalLifts F ρb Rv ρv) (hF : IsFr w F T ρb C r γ) (hC : Cls F ρv r γ f)
    (hm : maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C) :
    finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + T.card ≤ g := by
  rw [PolarisedDeformation.df4.span_Zc_eq_framedCocycleSubspace]
  set W := PolarisedDeformation.df4.FramedCocycleSubspace F a T ∅ (fun _ => 0) with hW
  have ex : ∀ p : W × (T → D.k), ∃ φ : C.R →ₐ[OE E] (DualNumberObject D).R,
      (∀ s ∈ Gal F, push (φ : C.R →+* (DualNumberObject D).R) r s = TraceZeroAdjoint.sg p.1.1 s) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (φ : C.R →+* (DualNumberObject D).R) (γ P) = gp p.1.1 p.2 P :=
    fun p => (hF.2.2 (DualNumberObject D) _ _ (globalLift_dualNumber_of_mem_fixedDet h hA p.1.2) (fun P => I0_one D _)).exists
  choose u u1 u2 using ex
  have hloc : ∀ p P m, snd (u p (f P m)) = 0 := fun p P m => by
    refine snd_eq_zero_of_trivial_deformation h inf_le_right (hL P) ((u p).comp (f P)) (fun s hs => ?_) m
    rw [push_cls hC (u p) P s hs, ← cj_gp_sg_eq_of_mem_loc hA p.1.2 p.2 P hs]
    simp only [cj]
    rw [u1 p s hs.2, u2 p P]
  let Ψ : W × (T → D.k) → (Fin g → D.k) := fun p i => snd (u p (x i))
  have hinj : Function.Injective Ψ := fun p p' e => by
    have hu : u p = u p' := agree f x hm _ _ (hloc p) (hloc p') fun i => congrFun e i
    have c1 : ∀ s (hs : s ∈ Gal F), cb p.1.1 s = cb p'.1.1 s := fun s hs => by
      have e1 := (u1 p s hs).symm.trans (hu ▸ u1 p' s hs)
      exact I0_inj D (mul_right_cancel e1)
    have c2 : ∀ P, (p.1.1.2 P).1 + p.2 P • (1 : Matrix (Fin 2) (Fin 2) D.k) = (p'.1.1.2 P).1 + p'.2 P • 1 :=
      fun P => I0_inj D ((u2 p P).symm.trans (hu ▸ u2 p' P))
    have ht : ∀ P, p.2 P = p'.2 P := fun P => by
      have e1 := congrArg Matrix.trace (c2 P)
      simp only [Matrix.trace_add, Matrix.trace_smul, mem_ker_traceLinearMap.1 (p.1.1.2 P).2, mem_ker_traceLinearMap.1 (p'.1.1.2 P).2, zero_add,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at e1
      exact mul_right_cancel₀ (by simpa using two_ne D h) e1
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun s => Subtype.ext ?_) (funext fun P => Subtype.ext ?_)))
      (funext ht)
    · have := c1 s.1 s.2
      rwa [cochain_apply_of_mem _ s.2, cochain_apply_of_mem _ s.2] at this
    · have := c2 P
      rwa [ht P, add_left_inj] at this
  have : Finite (W × (T → D.k)) := Finite.of_injective Ψ hinj
  have : Finite W := Finite.of_injective (fun w : W => (w, (0 : T → D.k))) fun _ _ e => congrArg Prod.fst e
  have : Module.Finite D.k W := Module.Finite.of_finite
  have hc := Nat.card_le_card_of_injective Ψ hinj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Module.natCard_eq_pow_finrank (K := D.k), ← pow_add] at hc
  simpa using (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 hc

end TotallyRealModularity.H.o
end
end
end
section
open PadicHodge BreuilKisin PerfectRingCohomology.CrystallineLiftingDimension
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin.PointClosedness TotallyRealModularity.H.qa
namespace TotallyRealModularity.Q
theorem blochKatoExponential_holds : BlochKatoExponential := fun l _ F P E ψ t fd L hom cts ⟨m, m0, hm⟩ => by
  have := t.1
  have T := trans l
  obtain ⟨j, hj⟩ := T.ex P t.2.1 t.2.2
  let ψ' : PadicHodge.Γ l → (PadicHodge.OE E)ˣ := fun g => Units.map (BreuilKisin.PointClosedness.eO E).symm.toRingHom.toMonoidHom (ψ (res j g))
  have hom' : ∀ g ∈ localGaloisComap j F P, ∀ h ∈ localGaloisComap j F P, ψ' (g * h) = ψ' g * ψ' h := fun g hg h hh => by
    simp only [ψ', map_mul, hom _ hg _ hh]
  have cts' : ContinuousOn (fun g => ((ψ' g : PadicHodge.OE E) : Qp l)) (localGaloisComap j F P) :=
    cts.comp (T.inj j).2.1.continuousOn fun _ h => h
  obtain ⟨V, P₀, Q₀, oV, le, PQ, iP, hb⟩ := TotallyRealModularity.H.qa.per (isOpen_localGaloisSubgroup hj F) hom' cts' m0 fun g hg d => by
    simp only [ψ', ← map_pow, hm _ ⟨(T.ine P j g hj).2 d, hg.2⟩, map_one]
  obtain ⟨k, k1, k2, rfl⟩ := T.exact P j F hj t.1 V le oV
  have S : BlochKatoExponentialSetup (localGaloisComap j F P) (localGaloisComap j k P) ψ' P₀ Q₀ := ⟨isOpen_localGaloisSubgroup hj F, oV, le, hom', cts', fun s u hu =>
    (mem_localSubgroup_iff₃ hj).2 fun a => s.symm_apply_eq.2
      ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _ (L _ (Ind.gal hj s) a a.2)), PQ, iP⟩
  let q : Fin (PerfectRingCohomology.deg l F P) ≃ PerfectRingCohomology.Emb l F P := (finEmb (p := l) (P := P) t.1).equivFin.symm
  choose γ hγ using fun i => exists_gal hj.max hj (ext_spec (q i).2).1
  obtain ⟨b, c, hc, ind⟩ := S.loc γ fun i i' h => q.injective (Subtype.ext (RingHom.ext fun a => by
    rw [← (ext_spec (q i).2).2, ← (ext_spec (q i').2).2, ← hγ, ← hγ]
    exact ((γ i).symm_apply_eq.1 ((mem_localSubgroup_iff₃ hj).1 h a)).symm))
  have iv := Function.leftInverse_invFun (T.inj j).1
  have im : (loc F P : Set G) = res j '' localGaloisComap j F P := (Set.image_preimage_eq_of_subset fun g hg => by
    have : g ∈ (res j).range := T.range P j hj ▸ hg.1
    exact this).symm
  have sj : ∀ g ∈ loc F P, ∃ s ∈ localGaloisComap j F P, res j s = g := fun g hg => (im ▸ hg : g ∈ res j '' localGaloisComap j F P)
  have ee : ∀ s, eps l (res j s) * (ψ (res j s) : LocalLiftingRing.OE E) = (eψ ψ' s : Qp l) := fun s => by rw [PadicHodge.eps_res]; rfl
  refine ⟨fun i g => BreuilKisin.PointClosedness.eO E (c i (Function.invFun (res j) g)), fun i => ⟨?_, fun g hg h hh => ?_⟩,
    fun a β h => ind a β fun s hs => ?_, fun a β σ r e => ?_⟩
  · rw [im, ((T.inj j).2.1.isClosedEmbedding (T.inj j).1).isInducing.continuousOn_image_iff]
    exact (hc i).2.1.congr fun s _ => by simp only [Function.comp, iv s]; rfl
  · obtain ⟨g, hg, rfl⟩ := sj g hg
    obtain ⟨h, hh, rfl⟩ := sj h hh
    simp only [← map_mul, iv _, (hc i).2.2 g hg h hh, map_add]
    exact congrArg _ (Subtype.ext (congrArg (· * _) (ee g).symm))
  · have := h _ hs
    simp only [iv _, ee] at this
    exact this
  · have := S.crys hb (fun i => (hc i).1) a β ((T.rep 2 P j F σ hj t.1).1 r)
      (fun g _ x y => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 ((σ (res j g)).val x y).2) fun s hs => by
        have := e _ hs
        simp only [iv _, ee] at this
        exact this
    have := (S_iff (h := PolarisedDeformation.eta l 2) hj t.1 k2 k1 fun _ _ => rfl).2 this
    exact ⟨⟨k, k1, k2, this.2⟩, this.1⟩
end TotallyRealModularity.Q
end
