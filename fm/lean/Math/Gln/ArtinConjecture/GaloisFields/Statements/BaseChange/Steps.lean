import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.StrongArtinDedekind
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.E
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

def SmallParameterNoCommonPole : Prop := (∀ (x : LocalCorrespondence.LF) (n : ℕ) (U U' : WD x n) Φ s, SmallF U → U.IsDual U' → LocalCorrespondence.LF.deg Φ = -1 →
    U.WeilDeligneLFactorInv Φ s = 0 → U'.WeilDeligneLFactorInv Φ (1 - s) ≠ 0) ∧
  (∀ P s, SmallR P → invLFactorReal P s = 0 → invLFactorReal (dualReal P) (1 - s) ≠ 0) ∧
  ∀ P s, SmallC P → invLFactorComplex P s = 0 → invLFactorComplex (dualComplex P) (1 - s) ≠ 0
def SmallIsoOfTraceEq : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (U V : WD x n), SmallF U → SmallF V → U.tr = V.tr → U.Iso V
def PolesDetermineSmallParameter : Prop := (∀ P Q : RealParameter₄, SmallR P → SmallR Q → (∀ (e : Bool) (t : ℝ) (s : ℂ),
    analyticOrderAt (invLFactorReal (tensorReal P {(.inl (e, t), 0)})) s = analyticOrderAt (invLFactorReal (tensorReal Q {(.inl (e, t), 0)})) s) → P = Q) ∧
  ∀ P Q : ComplexParameter₅, SmallC P → SmallC Q → (∀ (k : ℤ) (t : ℝ) (s : ℂ),
    analyticOrderAt (invLFactorComplex (tensorComplex P {(k, t * I)})) s = analyticOrderAt (invLFactorComplex (tensorComplex Q {(k, t * I)})) s) → P = Q
def FunGam : Prop := AllL fun _ ε r => AllF fun F _ _ => ∀ φ ψ : Fam F, Par.Near φ ψ → Functional ε r φ → Functional ε r ψ →
  Poly φ → GamEq ε r φ ψ
def ParameterEqOfGammaFactorEq : Prop := AllL fun a ε r => AllF fun F _ _ => ∀ φ ψ : Fam F, Par.Near φ ψ → HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r ψ → GamEq ε r φ ψ →
  (∀ v, (∀ w, ((φ.fin v).ρ w).det = ((ψ.fin v).ρ w).det) ∧ (∀ μ, IsOpen {w | μ w = 1} → mult (φ.fin v) μ = mult (ψ.fin v) μ) ∧
    ∀ (D : LocalCorrespondence.Ms (lf v)) Φ (χ : (lf v).Kˣ →* ℂˣ) (U U' : WD (lf v) φ.n) (V V' : WD (lf v) ψ.n), Continuous χ → LocalCorrespondence.LF.deg Φ = -1 →
      TwBy a (φ.fin v) χ U → U.IsDual U' → TwBy a (ψ.fin v) χ V → V.IsDual V' →
      ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) ∧
  (∀ w hw, SmallR (φ.re w hw) → SmallR (ψ.re w hw) → φ.re w hw = ψ.re w hw) ∧
  ∀ w hw, SmallC (φ.co w hw) → SmallC (ψ.co w hw) → φ.co w hw = ψ.co w hw
def WeakInductionBaseChangeTransfer : Prop := AllExt fun F K _ _ _ _ _ =>
  (∀ (f : RamanujanSelberg.Form K) (T : RamanujanSelberg.RealIsobaricSum F), Sph f.φ → (∀ i, Sph (T.f i).φ) → EqAtAlmostAllPlaces (ind F (cuspFormDatum f)) (isobaricSumDatum T) → T.Unitary) ∧
  ∀ (f : RamanujanSelberg.Form F) (T : RamanujanSelberg.RealIsobaricSum K), Sph f.φ → (∀ i, Sph (T.f i).φ) → EqAtAlmostAllPlaces (res K (cuspFormDatum f)) (isobaricSumDatum T) → T.Unitary
def OpsEx : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ =>
  (∀ φ ψ : Fam F, (∃ η, IsTensorFamily₃ φ ψ η) ∧ (∃ η, Dual φ η) ∧ (∃ η, Add φ ψ η) ∧ (∃ a, HasDat φ a) ∧ ∃ φ' : Fam K, Res φ φ') ∧
  (∀ φ' : Fam K, ∃ φ : Fam F, Ind φ' φ) ∧
  (∀ φ ψ η η' : Fam F, (IsTensorFamily₃ φ ψ η → (IsTensorFamily₃ φ ψ η' ↔ IsLocallyIsomorphicFamily η η') ∧ IsTensorFamily₃ ψ φ η) ∧ (Dual φ η → (Dual φ η' ↔ IsLocallyIsomorphicFamily η η') ∧ Dual η φ) ∧
    (IsLocallyIsomorphicFamily φ ψ → IsLocallyIsomorphicFamily ψ φ ∧ SameSemisimplification φ ψ ∧ (IsTensorFamily₃ φ η η' → IsTensorFamily₃ ψ η η') ∧ ∀ S, OfSum r S φ → OfSum r S ψ)) ∧
  (∀ (φ' : Fam K) (φ ψ : Fam F), Ind φ' φ → (Ind φ' ψ ↔ IsLocallyIsomorphicFamily φ ψ)) ∧
  (∀ (φ : Fam F) (φ' ψ' : Fam K), Res φ φ' → (Res φ ψ' ↔ IsLocallyIsomorphicFamily φ' ψ')) ∧
  ∀ (f : RamanujanSelberg.Form F) φ, OfSum r (single f) φ ↔ OfForm r f φ
def OpsKeep : Prop := AllL fun _ _ r => AllExt fun F K _ _ _ _ _ =>
  (∀ (φ' : Fam K) (φ : Fam F), Ind φ' φ → (Small φ' → Small φ) ∧ (HasAutomorphicDeterminant r φ' → HasAutomorphicDeterminant r φ) ∧ (Poly φ' → Poly φ) ∧
    ∀ b, HasDat φ' b → HasDat φ (ind F b)) ∧
  (∀ (φ : Fam F) (φ' : Fam K), Res φ φ' → (Small φ → Small φ') ∧ (HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r φ') ∧ (Poly φ → Poly φ') ∧
    ∀ b, HasDat φ b → HasDat φ' (res K b)) ∧
  (∀ φ ψ η : Fam F, IsTensorFamily₃ φ ψ η → (HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r ψ → HasAutomorphicDeterminant r η) ∧ (Poly φ → Poly ψ → Poly η) ∧
    ∀ a b, HasDat φ a → HasDat ψ b → HasDat η (a * b)) ∧
  (∀ φ ψ η : Fam F, Add φ ψ η → (HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r ψ → HasAutomorphicDeterminant r η) ∧ ∀ a b, HasDat φ a → HasDat ψ b → HasDat η (a + b)) ∧
  (∀ φ η : Fam F, (Dual φ η → (Small φ → Small η) ∧ (HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r η)) ∧ (IsHeckeCharacterTwist r φ η → Small φ → Small η) ∧
    (Small φ → Poly φ)) ∧
  ∀ (φ ψ : Fam F) a b, HasDat φ a → HasDat ψ b → (Par.Near φ ψ ↔ φ.n = ψ.n ∧ EqAtAlmostAllPlaces a b)
def OpsProj : Prop := AllExt fun F K _ _ _ _ _ =>
  (∀ (φ η : Fam F) (φ' ψ' η' : Fam K) (θ : Fam F), Res φ φ' → IsTensorFamily₃ φ' ψ' η' → Ind ψ' θ → IsTensorFamily₃ φ θ η → Ind η' η) ∧
  (∀ (φ ψ η : Fam F) (φ' ψ' η' : Fam K), Res φ φ' → Res ψ ψ' → Res η η' → (IsTensorFamily₃ φ ψ η → IsTensorFamily₃ φ' ψ' η') ∧ (Add φ ψ η → Add φ' ψ' η')) ∧
  (∀ φ ψ χ η θ ζ : Fam F, IsTensorFamily₃ φ ψ η → IsTensorFamily₃ ψ χ θ → IsTensorFamily₃ η χ ζ → IsTensorFamily₃ φ θ ζ) ∧
  (∀ φ ψ η χ φ₁ ψ₁ η₁ : Fam F, Add φ ψ η → IsTensorFamily₃ φ χ φ₁ → IsTensorFamily₃ ψ χ ψ₁ → IsTensorFamily₃ η χ η₁ → Add φ₁ ψ₁ η₁) ∧
  ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [Algebra F M] [IsScalarTower F K M] (φ : Fam F) (ψ : Fam K) (η : Fam M),
    (Res φ ψ → Res ψ η → Res φ η) ∧ (Ind η ψ → Ind ψ φ → Ind η φ)
def ArtinFamiliesStable : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ), letI := Top.alg h
  (∀ (A : Fam F) (A' : Fam K), ArtinRep F ρ → OfArtin F ρ A → Res A A' → OfArtin K ρ A') ∧
  (∀ (A' : Fam K) (θ : Fam F), ArtinRep K ρ → OfArtin K ρ A' → Ind A' θ → ∃ ρ₀ : AbsGaloisRat → GL (Fin θ.n) ℂ, ArtinRep F ρ₀ ∧
    OfArtin F ρ₀ θ ∧ ((∀ y : Fin n → ℂ, (∀ g ∈ DworkFamily.St.Gal K, (ρ g).val.mulVec y = y) → y = 0) →
      ∀ y : Fin θ.n → ℂ, (∀ g ∈ DworkFamily.St.Gal F, (ρ₀ g).val.mulVec y = y) → y = 0)) ∧
  (∀ (m : ℕ) (ρ' : AbsGaloisRat → GL (Fin m) ℂ) (A A' η : Fam F), ArtinRep F ρ → ArtinRep F ρ' → OfArtin F ρ A → OfArtin F ρ' A' →
    IsTensorFamily₃ A A' η ∨ Add A A' η ∨ Dual A η → ∃ ρ₀ : AbsGaloisRat → GL (Fin η.n) ℂ, ArtinRep F ρ₀ ∧ OfArtin F ρ₀ η) ∧
  ∀ A : Fam F, ArtinRep F ρ → OfArtin F ρ A → ∃ (k : ℕ) (d : Fin k → ℕ) (σ : ∀ i, AbsGaloisRat → GL (Fin (d i)) ℂ) (B : Fin k → Fam F),
    (∀ i, ArtinRep F (σ i) ∧ ArtinIrr F (σ i) ∧ OfArtin F (σ i) (B i)) ∧ SumEq (fun _ : Unit => A) B ∧
    ∀ g ∈ DworkFamily.St.Gal F, (ρ g).val.trace = ∑ i, (σ i g).val.trace
def FunctionalEquationOperations₂ : Prop := AllL fun _ ε _ => AllExt fun F K _ _ _ _ _ =>
  (∀ (k l : ℕ) (φ : Fam F) (θ : Fin k → Fam F) (θ' : Fin l → Fam F), SumEq (fun o : Option (Fin l) => o.elim φ θ') θ → Poly φ →
    (∀ i, Poly (θ i) ∧ FamilySelfFunctionalEquation ε (θ i)) → (∀ j, Poly (θ' j) ∧ FamilySelfFunctionalEquation ε (θ' j)) → FamilySelfFunctionalEquation ε φ) ∧
  (∀ φ ψ η : Fam F, (IsLocallyIsomorphicFamily φ ψ → Nice ε φ → Nice ε ψ) ∧ (Add φ ψ η → Poly φ → Poly ψ → Nice ε φ → Nice ε ψ → Nice ε η) ∧
    ∀ η', Add φ ψ η → (Add φ ψ η' ↔ IsLocallyIsomorphicFamily η η')) ∧
  (∀ (φ φ' : Fam F) (ψ ψ' : Fam K), Dual φ φ' → Dual ψ ψ' → (Ind ψ φ → Ind ψ' φ') ∧ (Res φ ψ → Res φ' ψ')) ∧
  ∀ φ ψ η φ' ψ' η' : Fam F, Dual φ φ' → Dual ψ ψ' → Dual η η' → IsTensorFamily₃ φ ψ η → IsTensorFamily₃ φ' ψ' η'
def Ops : Prop := OpsEx ∧ OpsKeep ∧ OpsProj ∧ ArtinFamiliesStable ∧ FunctionalEquationOperations₂

def ExactOf : Prop := AllExt fun F K _ _ _ _ _ =>
  (∀ (f : RamanujanSelberg.Form K) (S : RamanujanSelberg.RealIsobaricSum F), WeakInd f S → (AllL fun _ _ r => ∃ (φ : Fam K) (θ X : Fam F),
    OfForm r f φ ∧ Ind φ θ ∧ OfSum r S X ∧ SameSemisimplification X θ) → ExI f S) ∧
  ∀ (f : RamanujanSelberg.Form F) (S : RamanujanSelberg.RealIsobaricSum K), WeakBC f S → (AllL fun _ _ r => ∃ (φ : Fam F) (θ X : Fam K),
    OfForm r f φ ∧ Res φ θ ∧ OfSum r S X ∧ SameSemisimplification X θ) → ExB f S

def BaseChangeOfBoundedRankTwists (tw : ℕ → ℕ) : Prop := AllExt fun F K _ _ _ _ _ => ∀ τ : RamanujanSelberg.Form F, Sph τ.φ →
  ((∀ σ : RamanujanSelberg.Form K, Sph σ.φ → σ.n ≤ tw τ.n → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd σ S) → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC τ S) ∧
  ((∀ σ : RamanujanSelberg.Form K, Sph σ.φ → σ.n ≤ tw τ.n → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI σ S) → ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB τ S)
def CharacterInductionHypothesis (F : Fld) [NumberField F] : Prop := ∀ (E : Fld) [NumberField E] (h : F ≤ E), Layer E →
  ∀ χ : RamanujanSelberg.Form E, Sph χ.φ → χ.n = 1 → letI := Top.alg h; ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd χ S
def Monomial (r : LocalCorrespondence.Rec) {F : Fld} [NumberField F] (θ : Fam F) : Prop := ∃ (E : Fld) (_ : NumberField E) (h : F ≤ E)
  (χ : RamanujanSelberg.Form E) (c : Fam E), χ.n = 1 ∧ OfForm r χ c ∧ letI := Top.alg h; Ind c θ
def Mono (r : LocalCorrespondence.Rec) {F : Fld} [NumberField F] (V : Fam F) : Prop := (∀ v, (V.fin v).N = 0) ∧
  ∃ (k l : ℕ) (θ : Fin k → Fam F) (θ' : Fin l → Fam F), (∀ i, Monomial r (θ i)) ∧ (∀ j, Monomial r (θ' j)) ∧
    SumEq (fun o : Option (Fin l) => o.elim V θ') θ
def MonoIrr (r : LocalCorrespondence.Rec) {F : Fld} [NumberField F] (V : Fam F) : Prop := Mono r V ∧ 0 < V.n ∧ ∃ a, HasDat V a ∧ Bd (1 / 2) a ∧ Pair a a 1
def WeilDec : Prop := AllL fun _ _ r => ∀ (F E : Fld) [NumberField F] [NumberField E] (h : F ≤ E) (V' : Fam E) (θ : Fam F),
  MonoIrr r V' → (letI := Top.alg h; Ind V' θ) →
  ∃ (k : ℕ) (V : Fin k → Fam F), (∀ i, MonoIrr r (V i)) ∧ SumEq V fun _ : Unit => θ
def MonomialSmallFunctional : Prop := AllL fun _ ε r => ∀ (F : Fld) [NumberField F] (V : Fam F), Mono r V → Small V ∧ HasAutomorphicDeterminant r V ∧ Functional ε r V
def MonomialTensorDual : Prop := AllL fun _ _ r => ∀ (F : Fld) [NumberField F] (V V' η : Fam F), Mono r V →
  (Mono r V' → IsTensorFamily₃ V V' η → Mono r η) ∧ (Dual V η → Mono r η)
def ArtinFamilyMonomial : Prop := AllL fun _ _ r => ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ), ArtinRep F ρ →
  (∃ A, OfArtin F ρ A) ∧ ∀ A, OfArtin F ρ A → Mono r A ∧ (ArtinIrr F ρ → MonoIrr r A)
def MonoFun : Prop := MonomialSmallFunctional ∧ MonomialTensorDual ∧ ArtinFamilyMonomial
def IsVirtualSumOfLayers : Prop := AllL fun _ _ r => ∀ (F : Fld) [NumberField F], CharacterInductionHypothesis F → ∀ (V : Fam F) a, Mono r V → HasDat V a → IsVirtualSum a
def StrongArtinOfHypothesis : Prop := ∀ (F : Fld) [NumberField F], CharacterInductionHypothesis F → ∀ d, StrongArtinUpToDimension F d
def MonomialFactorComparison : Prop := AllL fun _ ε r => ∀ (F : Fld) [NumberField F] (φ ψ : Fam F), Par.Near φ ψ → HasAutomorphicDeterminant r φ → HasAutomorphicDeterminant r ψ →
  (∀ (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ) (A φ' ψ' : Fam F), ArtinRep F ρ → OfArtin F ρ A → IsTensorFamily₃ φ A φ' → IsTensorFamily₃ ψ A ψ' → GamEq ε r φ' ψ') →
  ∀ v, (φ.fin v).tr = (ψ.fin v).tr
def StrongArtinWeilGroup : Prop := AllL fun _ _ r => ∀ (F : Fld) [NumberField F], CharacterInductionHypothesis F →
  (∀ V : Fam F, MonoIrr r V → ∃ f : RamanujanSelberg.Form F, OfForm r f V) ∧
  ∀ (E : Fld) [NumberField E] (h : F ≤ E) (V' : Fam E) (θ : Fam F), MonoIrr r V' → (letI := Top.alg h; Ind V' θ) →
    ∃ S, IsSum S ∧ OfSum r S θ
def ArtinHolomorphyWeilGroup : Prop := AllL fun _ ε r => ∀ (F : Fld) [NumberField F] (V : Fam F), MonoIrr r V →
  ((∀ t : ℝ, ¬ HasDat V fun v m => ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I * m)) → Nice ε V) ∧ (V.n ≤ 3 → ∃ f : RamanujanSelberg.Form F, OfForm r f V)

section
variable {K : Type} [Field K] [NumberField K]
def IsTw (σ g : RamanujanSelberg.Form K) : Prop := Sph g.φ ∧ ∃ χ : RamanujanSelberg.Form K, χ.n = 1 ∧ Sph χ.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum σ * cuspFormDatum χ)
def HasTowerBaseChanges (σ : RamanujanSelberg.Form K) : Prop := ∀ g, IsTw σ g → ∀ (M : Type) [Field M] [NumberField M] [Algebra K M], SolubleTowers.IsTower K M →
  ∃ S : RamanujanSelberg.RealIsobaricSum M, IsSum S ∧ EqAtAlmostAllPlaces (isobaricSumDatum S) (res M (cuspFormDatum g)) ∧ ∀ (w : RamanujanSelberg.Pl M) i, Unr (w.under (𝓞 K)) g.φ → Unr w (S.f i).φ
def Gd (σ : RamanujanSelberg.Form K) : Prop := HasTowerBaseChanges σ ∧ ∀ g, IsTw σ g → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd g S
variable (K) in
def HasWeakBaseChangeFromRat : Prop := ∀ π : RamanujanSelberg.Form ℚ, Sph π.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC π S
end
def InductionHypothesisOverRat : Prop := ∀ h : NumberField (⊥ : Fld), @CharacterInductionHypothesis ⊥ h
def InducibleCompositumStep : Prop := AllL fun _ _ r => ∀ (K E : Fld) [NumberField K] [NumberField E], Inducible E →
  ∀ (l : RamanujanSelberg.Pl ℚ) (σ : RamanujanSelberg.Form K) (P : RamanujanSelberg.RealIsobaricSum ℚ) (PE : RamanujanSelberg.RealIsobaricSum E) (φ : Fam K) (φ₀ : Fam ℚ) (φ₁ X : Fam E), HasTowerBaseChanges σ →
  (∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = l → w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ Abel (φ.fin w)) → OfForm r σ φ →
  WeakInd σ P → IsSum PE → EqAtAlmostAllPlaces (isobaricSumDatum PE) (res E (isobaricSumDatum P)) → Ind φ φ₀ → Res φ₀ φ₁ → OfSum r PE X →
  ∀ u : RamanujanSelberg.Pl E, u.under (𝓞 ℚ) = l → ∀ μ, IsOpen {w | μ w = 1} → mult (X.fin u) μ = mult (φ₁.fin u) μ
def ForAllSubfieldExtensionPairs (P : ∀ (K K' M : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Field M] [NumberField M]
    [Algebra K K'] [Algebra K M], Prop) : Prop := ∀ (K K' M : Fld) [NumberField K] [NumberField K'] [NumberField M]
  (h : K ≤ K') (h' : K ≤ M), Inducible K → Top.GalQ M → Inducible M → HasWeakBaseChangeFromRat K → HasWeakBaseChangeFromRat M →
    (∀ π : RamanujanSelberg.Form K, Sph π.φ → Gd π) → letI := Top.alg h; letI := Top.alg h'; P K K' M
def CharacterTwistVirtualSum : Prop := ForAllSubfieldExtensionPairs fun K K' M _ _ _ _ _ _ _ _ => ∀ σ : RamanujanSelberg.Form K', Sph σ.φ → Gd σ →
  ∃ (k : ℕ) (c : Fin k → ℤ) (ξ : Fin k → RamanujanSelberg.Form M) (Δ : Dat M), (∀ i, (ξ i).n = 1 ∧ Sph (ξ i).φ) ∧
    (Δ = fun w m => ∑ i, (c i : ℂ) * cuspFormDatum (ξ i) w m) ∧ Inv ℚ Δ ∧ (∀ b, IsVirtualSum b → EqAtAlmostAllPlaces (Δ * b) 0 → EqAtAlmostAllPlaces b 0) ∧
    IsVirtualSum (Δ * res M (ind K (cuspFormDatum σ)))
def RestrictedInductionAutomorphic : Prop := ForAllSubfieldExtensionPairs fun K K' M _ _ _ _ _ _ _ _ => ∀ σ : RamanujanSelberg.Form K', Sph σ.φ → Gd σ → Auto (res M (ind K (cuspFormDatum σ)))
def BaseChangeFibresFinite : Prop := ForAllSubfieldExtensionPairs fun K _ M _ _ _ _ _ _ _ _ => ∀ P : RamanujanSelberg.Form M, Sph P.φ →
  (∃ (k : ℕ) (g : Fin k → RamanujanSelberg.Form K), ∀ π : RamanujanSelberg.Form K, Sph π.φ → ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum P) 0 → ∃ i, Pair.Near π (g i)) ∧
  ∀ (π : RamanujanSelberg.Form K) (P' : RamanujanSelberg.Form M), Sph π.φ → Sph P'.φ → ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum P) 0 →
    ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum P') 0 → ∃ s : M ≃ₐ[K] M, ConjTw s (cuspFormDatum P') (cuspFormDatum P)
def WeakInductionExists : Prop := ForAllSubfieldExtensionPairs fun K K' _ _ _ _ _ _ _ _ _ => ∀ σ : RamanujanSelberg.Form K', Sph σ.φ → Gd σ → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakInd σ S
def InducibleRelativeStep : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K'), Inducible K → Inducible K' →
  ∀ σ : RamanujanSelberg.Form K', Sph σ.φ → letI := Top.alg h; ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakInd σ S

def InducibleStrongArtinBaseChange : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), Inducible F →
  (∀ d, StrongArtinUpToDimension F d) ∧ (Inducible K → letI := Top.alg h
    (∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB f S) ∧ ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S)
def InducibleBaseInductionConclusion : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), Inducible F → letI := Top.alg h
  (∀ f : RamanujanSelberg.Form K, Sph f.φ → f.n = 1 → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S) ∧
  ∀ f : RamanujanSelberg.Form F, Sph f.φ → f.n ≤ 3 → ∃ S : RamanujanSelberg.RealIsobaricSum K, ExB f S
def StrongArtinDimThree : Prop := ∀ (F : Fld) [NumberField F], StrongArtinUpToDimension F 3
def IndChar : Prop := AllL fun _ _ r => ∀ (E : Fld) [NumberField E], Inducible E → ∀ (χ : RamanujanSelberg.Form E) (c : Fam E) (θ : Fam ℚ),
  χ.n = 1 → OfForm r χ c → Ind c θ → ∃ S, IsSum S ∧ OfSum r S θ

def UnramifiedParameterMatch : Prop := AllL fun _ _ r => ∀ (K₀ k' : Fld) [NumberField K₀] [NumberField k'] [IsAbelianGalois ℚ k'] (σ : RamanujanSelberg.Form K₀)
  (A : RamanujanSelberg.RealIsobaricSum ℚ) (φ : Fam K₀) (φ₀ θ η X : Fam ℚ) (o : RamanujanSelberg.Form k') (c : Fam k'), OfForm r σ φ → Ind φ φ₀ →
  o.n = 1 → EqAtAlmostAllPlaces (cuspFormDatum o) 1 → OfForm r o c → Ind c θ → IsTensorFamily₃ φ₀ θ η → IsSum A → OfSum r A X → Par.Near X η →
  ∀ l, (φ₀.fin l).Unr → (X.fin l).tr = (η.fin l).tr
def SingleFormBaseChange : Prop := ∀ (L₀ K₀ : Fld) [NumberField K₀], FiniteDimensional ℚ L₀ → Normal ℚ L₀ → K₀ ≤ L₀ →
  FieldTowers.InducibilityHypothesisPrimeRank L₀ K₀ → ∀ σ : RamanujanSelberg.Form K₀, Sph σ.φ → HasTowerBaseChanges σ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd σ S
end ArtinGalois.E
