import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Statement
namespace AbsoluteGrothendieck.DeterminantFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def grp {h : ℕ} (y : Fin h → ℤ_[p]) : padicIntMvPowerSeries p h := ∏ j, onePlusXPadicPow p j (y j)
def push {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p j) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun i : Fin j => grp p (y i) - 1) f
def ev {h : ℕ} (ξ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) : ℂ_[p] := evalPadicIntSeries p (fun i => ξ i - 1) f
def Tor {h : ℕ} (ξ : Fin h → ℂ_[p]) : Prop := ∃ n : ℕ, ∀ i, ξ i ^ p ^ n = 1
def lin {h : ℕ} (f : padicIntMvPowerSeries p h) : Fin h → ℤ_[p] := fun i => coeff (Finsupp.single i 1) f
def IsIntegralLogarithm {h : ℕ} (c ν : padicIntMvPowerSeries p h) : Prop :=
  (p : ℚ_[p]) • ν.map PadicInt.Coe.ringHom = (p : ℚ_[p]) • AbsoluteGrothendieck.ConfigurationProductFibres.formalLogarithm p (c.map PadicInt.Coe.ringHom) -
    AbsoluteGrothendieck.ConfigurationProductFibres.formalLogarithm p (AbsoluteGrothendieck.ConfigurationProductFibres.frob p (c.map PadicInt.Coe.ringHom))
def tw (j : ℕ) (σ : padicInertiaSubgroup p) : Matrix (Fin j) (Fin j) ℤ_[p] := inertiaCyclotomicCharVal p σ • (1 : Matrix (Fin j) (Fin j) ℤ_[p])
def Act {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ a 1 = 1 ∧ (∀ σ ∈ H, ∀ τ ∈ H, a (σ * τ) = a τ * a σ) ∧
    ∀ i j : Fin h, ContinuousOn (fun σ => a σ i j) H
def Cont {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : Prop :=
  ∀ I : Fin h →₀ ℕ, ContinuousOn (fun σ => coeff I (ν σ)) H
def IsAugmentationAddCocycle {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : Prop :=
  Cont p H ν ∧ (∀ σ ∈ H, constantCoeff (ν σ) = 0) ∧ ∀ σ ∈ H, ∀ τ ∈ H, ν (σ * τ) = ν σ + push p (a σ) (ν τ)
def IsOneUnitMulCocycle {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : Prop :=
  Cont p H c ∧ (∀ σ ∈ H, constantCoeff (c σ) = 1) ∧ ∀ σ ∈ H, ∀ τ ∈ H, c (σ * τ) = c σ * push p (a σ) (c τ)
def HasSenWeight (f : padicInertiaSubgroup p → ℂ_[p]) (γ : ℂ_[p]) : Prop :=
  ∃ (H' : Subgroup (padicInertiaSubgroup p)) (v : ℂ_[p]), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧
    ∀ σ ∈ H', f σ - γ * padicLogSeries p (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)) = σ • v - v
def HasCharacterSenWeights {h : ℕ} (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (γ : (Fin h → ℂ_[p]) → ℂ_[p]) : Prop :=
  ∀ ξ : Fin h → ℂ_[p], Tor p ξ → HasSenWeight p (fun σ => padicLogSeries p (ev p ξ (c σ))) (γ ξ)
def HasCocycleWeights {h : ℕ} (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (γ : (Fin h → ℂ_[p]) → ℂ_[p]) : Prop :=
  γ 1 = 0 ∧ ∀ ξ : Fin h → ℂ_[p], Tor p ξ → HasSenWeight p (fun σ => ev p ξ (ν σ)) (γ ξ - γ (ξ ^ p) / p)
def IsIntegralOnTorsionPoints {h : ℕ} (γ : (Fin h → ℂ_[p]) → ℂ_[p]) : Prop := ∀ ξ : Fin h → ℂ_[p], Tor p ξ → ∃ k : ℤ, γ ξ = k

def HomWeightExistsUnique : Prop := p ≠ 2 → ∀ (H : Subgroup (padicInertiaSubgroup p)) (la : padicInertiaSubgroup p → ℚ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
  ContinuousOn la H → (∀ σ ∈ H, ∀ τ ∈ H, la (σ * τ) = la σ + la τ) →
    (∃! w : ℂ_[p], HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) w) ∧
    (∀ w : ℂ_[p], HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) w → ∀ σ ∈ H, σ • w = w) ∧
    (HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) 0 → ∀ σ ∈ H, la σ = 0)
def LevelWeightCoefficients : Prop := p ≠ 2 → ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (n : ℕ), Act p H a → IsAugmentationAddCocycle p H a ν →
    ∃ (Gn : Subgroup (padicInertiaSubgroup p)) (ω : (Fin h → ZMod (p ^ n)) → padicInertiaSubgroup p → ℤ_[p]),
      IsOpen (Gn : Set (padicInertiaSubgroup p)) ∧ (∀ σ, σ ∈ Gn ↔ σ ∈ H ∧ isTrivialModPow p a n σ) ∧
      (∀ b, ContinuousOn (ω b) Gn ∧ ∀ σ ∈ Gn, ∀ τ ∈ Gn, ω b (σ * τ) = ω b σ + ω b τ) ∧
      (∀ σ ∈ H, ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ n = 1) →
        ev p ξ (ν σ) = ∑ᶠ b : Fin h → ZMod (p ^ n), padicIntToComplexPadic p (ω b σ) * ∏ i, ξ i ^ (b i).val) ∧
      ∀ w : (Fin h → ZMod (p ^ n)) → ℂ_[p], (∀ b, HasSenWeight p (fun σ => padicIntToComplexPadic p (ω b σ)) (w b)) →
        ∀ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ n = 1) → ∀ δ : ℂ_[p],
          HasSenWeight p (fun σ => ev p ξ (ν σ)) δ ↔ δ = ∑ᶠ b : Fin h → ZMod (p ^ n), w b * ∏ i, ξ i ^ (b i).val
def WeightDetermination : Prop := p ≠ 2 → ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (c ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h), Act p H a → IsOneUnitMulCocycle p H a c → (∀ σ ∈ H, IsIntegralLogarithm p (c σ) (ν σ)) →
    IsAugmentationAddCocycle p H a ν ∧ (∃ γ : (Fin h → ℂ_[p]) → ℂ_[p], HasCharacterSenWeights p c γ) ∧
      ∀ γ : (Fin h → ℂ_[p]) → ℂ_[p], HasCharacterSenWeights p c γ ↔ HasCocycleWeights p ν γ

def SpansSummandWithSumRelation {h n : ℕ} (x : Fin n → Fin h → ℤ_[p]) : Prop :=
  ∑ c, x c = 0 ∧ ∀ t : Fin n → ℤ_[p], ∑ c, t c = 0 → ∃ l : Fin h → ℤ_[p], ∀ c, l ⬝ᵥ x c = t c
def Cusps {h n : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (x : Fin n → Fin h → ℤ_[p]) : Prop := SpansSummandWithSumRelation p x ∧ ∀ σ ∈ H, ∀ c, x c ᵥ* a σ = inertiaCyclotomicCharVal p σ • x c
def cuspWeightSum {h n : ℕ} (x : Fin n → Fin h → ℤ_[p]) (φ : Fin n → ℂ_[p] → ℂ_[p]) (ξ : Fin h → ℂ_[p]) : ℂ_[p] :=
  ∑ c, φ c (ev p ξ (grp p (x c)))
def DetData {h n : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (x : Fin n → Fin h → ℤ_[p]) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (φ : Fin n → ℂ_[p] → ℂ_[p]) : Prop :=
  Act p H a ∧ Cusps p H a x ∧ IsOneUnitMulCocycle p H a c ∧ (∀ e, φ e 1 = 0) ∧ HasCharacterSenWeights p c (cuspWeightSum p x φ) ∧ IsIntegralOnTorsionPoints p (cuspWeightSum p x φ)
def IsFoxMatrixOfAction {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F) {d : ℕ}
    (b : Fin d → (⊤ : Subgroup F)) (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d)) : Prop :=
  isSemilinearModuleData p H0 a U ∧
  (∀ (σ : H0) (l : F → ℤ_[p]), IsHom p ⊤ l → ∀ i, l (ρ σ (b i : F)) = ∑ j, a σ i j * l (b j : F)) ∧
  ∀ (σ : H0) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ), IsPPowerOrderChar p ⊤ ψ → ∀ φ ∈ crossedHomSubmodule p ⊤ ψ, ∀ j,
    φ ⟨ρ σ (b j : F), Subgroup.mem_top _⟩ = ∑ i, φ (b i) * ev p (fun k => (ψ (b k) : ℂ_[p])) (U σ i j)
def Coord {F : Type} [Group F] [TopologicalSpace F] {d n : ℕ} (b : Fin d → (⊤ : Subgroup F)) (x : Fin n → F)
    (xv : Fin n → Fin d → ℤ_[p]) : Prop :=
  ∀ l : F → ℤ_[p], IsHom p ⊤ l → ∀ c, l (x c) = ∑ i, xv c i * l (b i : F)

def DeterminantStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → GaloisEigenclassElements p ρ ⊆ Cusp x →
    ∀ (d : ℕ) (b : Fin d → (⊤ : Subgroup F)), IsFreeProPBasis p ⊤ d b →
    (∃ a U xv, IsFoxMatrixOfAction p ρ b a U ∧ Coord p b x xv) ∧
    ∀ (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d))
      (xv : Fin n → Fin d → ℤ_[p]), IsFoxMatrixOfAction p ρ b a U → Coord p b x xv →
      ∃ (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p d) (φ : Fin n → ℂ_[p] → ℂ_[p]), H ≤ H0 ∧
        (∀ σ ∈ H, (U σ).det = C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * c σ) ∧ DetData p H a xv c φ ∧
        ∀ (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (r : ℕ) (ks : Fin r → ℤ), IsPPowerOrderChar p ⊤ ψ → HasCohomologyWeights p ρ ⊤ ψ r ks →
          ∑ e, φ e (ψ ⟨x e, Subgroup.mem_top _⟩ : ℂ_[p]) = ((∑ i, ks i - w : ℤ) : ℂ_[p])
def CocycleSupportDecomposition : Prop := p ≠ 2 → ∀ (h n : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (x : Fin n → Fin h → ℤ_[p]) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (φ : Fin n → ℂ_[p] → ℂ_[p]), 3 ≤ n →
    Act p H a → Cusps p H a x → IsAugmentationAddCocycle p H a ν → (∀ e, φ e 1 = 0) → HasCocycleWeights p ν (cuspWeightSum p x φ) →
    ∃ (μ : padicIntMvPowerSeries p h) (νc : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1), constantCoeff μ = 0 ∧
      (∀ e, IsAugmentationAddCocycle p H (tw p 1) (νc e) ∧ HasCocycleWeights p (νc e) fun ξ => φ e (ξ 0)) ∧
      ∀ σ ∈ H, ν σ = ∑ e, push p ![x e] (νc e σ) + (push p (a σ) μ - μ)
def IntegralWeightSums : Prop := ∀ (h n : ℕ) (x : Fin n → Fin h → ℤ_[p]) (φ : Fin n → ℂ_[p] → ℂ_[p]), 3 ≤ n → SpansSummandWithSumRelation p x →
    (∀ e, φ e 1 = 0) → IsIntegralOnTorsionPoints p (cuspWeightSum p x φ) → ∀ ζ ζ' : ℂ_[p], Tor p ![ζ, ζ'] → ∀ e e' : Fin n,
      (e ≠ e' → ∃ k : ℤ, φ e ζ + φ e' ζ⁻¹ = k) ∧
      (∀ e'' : Fin n, e ≠ e' → e ≠ e'' → e' ≠ e'' → ∃ k : ℤ, φ e ζ + φ e' ζ' + φ e'' (ζ * ζ')⁻¹ = k) ∧
      ∃ k : ℤ, φ e ζ - φ e' ζ = k

def LubinTateCharacterWeights : Prop := ∀ (n : ℕ) (ζ : ℂ_[p]), 0 < n → IsPrimitiveRoot ζ (p ^ n) →
  ∃ g : padicInertiaSubgroup p → padicIntMvPowerSeries p 1, (∀ σ : padicInertiaSubgroup p, σ • ζ = ζ → IsUnit (g σ)) ∧
    ∀ ζ' : ℂ_[p], IsPrimitiveRoot ζ' (p ^ n) →
      ContinuousOn (fun σ => ev p ![ζ'] (g σ)) {σ : padicInertiaSubgroup p | σ • ζ = ζ} ∧
      (∀ σ τ : padicInertiaSubgroup p, σ • ζ = ζ → τ • ζ = ζ → ev p ![ζ'] (g (σ * τ)) = ev p ![ζ'] (g σ) * ev p ![ζ'] (g τ)) ∧
      (ζ' = ζ → HasSenWeight p (fun σ => padicLogSeries p (ev p ![ζ'] (g σ))) 1) ∧
      (ζ' ≠ ζ → HasSenWeight p (fun σ => padicLogSeries p (ev p ![ζ'] (g σ))) 0)
def LinearTermTorsion : Prop := p ≠ 2 → LubinTateCharacterWeights p → ∀ (H : Subgroup (padicInertiaSubgroup p)) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p 1)
    (γ : (Fin 1 → ℂ_[p]) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → IsAugmentationAddCocycle p H (tw p 1) ν → HasCocycleWeights p ν γ → IsIntegralOnTorsionPoints p γ →
    ∃ (m : ℕ) (b : ℤ_[p]), ∀ σ ∈ H, (p : ℤ_[p]) ^ m * lin p (ν σ) 0 = (inertiaCyclotomicCharVal p σ - 1) * b

def IsIntegralWeightUnitCocycle {j : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (J : padicInertiaSubgroup p → padicIntMvPowerSeries p j) : Prop :=
  IsOneUnitMulCocycle p H (tw p j) J ∧ (∀ σ ∈ H, 2 ≤ (J σ - 1).order) ∧
    ∃ γ : (Fin j → ℂ_[p]) → ℂ_[p], HasCharacterSenWeights p J γ ∧ IsIntegralOnTorsionPoints p γ
def LogarithmCocycleRelations (ν : padicIntMvPowerSeries p 1) (J : padicIntMvPowerSeries p 2) (O : padicIntMvPowerSeries p 1) : Prop :=
  IsIntegralLogarithm p J (push p ![![1, 0]] ν + push p ![![0, 1]] ν + push p ![![-1, -1]] ν) ∧ IsIntegralLogarithm p O (ν + push p ![![-1]] ν)
def ps {h n : ℕ} (x : Fin n → Fin h → ℤ_[p]) (i : Fin n) : Fin h → ℤ_[p] := ∑ e ∈ Finset.univ.filter (· < i), x e
def HasPowerFactorisation {h n : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (x : Fin n → Fin h → ℤ_[p]) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h) : Prop :=
  ∃ (m : ℕ) (f : padicIntMvPowerSeries p h) (ν0 : padicInertiaSubgroup p → padicIntMvPowerSeries p 1) (J : padicInertiaSubgroup p → padicIntMvPowerSeries p 2) (O : padicInertiaSubgroup p → padicIntMvPowerSeries p 1)
    (Oc : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1), 2 ≤ (f - 1).order ∧ IsIntegralWeightUnitCocycle p H J ∧ IsIntegralWeightUnitCocycle p H O ∧ (∀ e, IsIntegralWeightUnitCocycle p H (Oc e)) ∧
    IsAugmentationAddCocycle p H (tw p 1) ν0 ∧ ∀ σ ∈ H, LogarithmCocycleRelations p (ν0 σ) (J σ) (O σ) ∧
      c σ ^ p ^ m * f * ∏ i ∈ Finset.univ.filter (fun i : Fin n => 2 ≤ i.val ∧ i.val + 1 < n), push p ![ps p x i] (O σ) =
        grp p (lin p (c σ ^ p ^ m)) * push p (a σ) f *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val + 1 < n), push p ![ps p x i, x i] (J σ)) *
          ∏ e, push p ![x e] (Oc e σ)
def FactorisationProperty : Prop := p ≠ 2 → LubinTateCharacterWeights p → ∀ (h n : ℕ) (H : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (x : Fin n → Fin h → ℤ_[p]) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h)
    (φ : Fin n → ℂ_[p] → ℂ_[p]), 3 ≤ n → DetData p H a x c φ → HasPowerFactorisation p H a x c
def AbelRelationForCocycles : Prop := LubinTateCharacterWeights p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → NoStableNoncuspidalClass p ρ x →
    ∀ (V : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V), IsOpen (V : Set F) → MarkSys p α' β' y →
      AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y → 3 ≤ n' → ∀ (d : ℕ) (b : Fin d → (⊤ : Subgroup V)), IsFreeProPBasis p ⊤ d b →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h1 : H1 ≤ H0) (ρ1 : H1 →* MulAut V)
        (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d))
        (yv : Fin n' → Fin d → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (w : ℤ) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p d),
        (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h1 σ.2⟩ v) ∧ IsFoxMatrixOfAction p ρ1 b a U ∧ Coord p b y yv ∧
        IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H1 ∧
        (∀ σ ∈ H, (U σ).det = C ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) * c σ) ∧ IsOneUnitMulCocycle p H a c ∧ HasPowerFactorisation p H a yv c
def FourthAuxiliaryStatement : Prop := ∀ (ν : padicIntMvPowerSeries p 1) (J : padicIntMvPowerSeries p 2) (O : padicIntMvPowerSeries p 1), constantCoeff ν = 0 →
    2 ≤ (J - 1).order → 2 ≤ (O - 1).order → LogarithmCocycleRelations p ν J O →
    push p ![![1, 0, 0], ![0, 1, 0]] J * push p ![![1, 1, 0], ![0, 0, 1]] J * push p ![![0, 1, 1]] O =
      push p ![![0, 1, 0], ![0, 0, 1]] J * push p ![![1, 0, 0], ![0, 1, 1]] J * push p ![![1, 1, 0]] O
end
end AbsoluteGrothendieck.DeterminantFactorization
