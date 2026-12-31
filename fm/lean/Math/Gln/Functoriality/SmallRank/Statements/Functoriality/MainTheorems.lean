import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.Statement
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
structure Fam (k : Fld) [NumberField k] where
  fin : ∀ v : AdelicSymplecticBasics.Pl k, Par (ptV k v)
  re : RP k → Multiset (SymmetricPowerDeduction.RI × ℝ)
  co : CP k → Multiset (ℤ × ℂ)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
def cuspidalLocalParameters (π : UC k) : Fam k := ⟨fun v => π.1.2.par (ptV k v), π.1.2.parR, π.1.2.parC⟩
abbrev FormalIsobaricSum (k : Fld) [NumberField k] : Type := Multiset (UC k × ℝ)
def Unitary (S : FormalIsobaricSum k) : Prop := ∀ p ∈ S, p.2 = 0
def rank (S : FormalIsobaricSum k) : ℕ := (S.map fun p => p.1.1.1).sum
def isobaricLocalParameters (S : FormalIsobaricSum k) : Fam k where
  fin v := S.bind fun p => shift p.2 ((cuspidalLocalParameters p.1).fin v)
  re w := S.bind fun p => ((cuspidalLocalParameters p.1).re w).map fun a => (a.1, a.2 + p.2)
  co w := S.bind fun p => ((cuspidalLocalParameters p.1).co w).map fun a => (a.1, a.2 + p.2)
def IsInd (h : k ≤ k') (φ' : Fam k') (φ : Fam k) : Prop := (∀ v, φ.fin v = indFin h φ'.fin v) ∧
  ∀ v, φ.re v = ∑ w : RP k' with w.1.comap (incl h) = v.1, φ'.re w +
    ∑ w : CP k' with w.1.comap (incl h) = v.1, weilInductionComplexReal (φ'.co w)
def IsRes (h : k ≤ k') (φ : Fam k) (φ' : Fam k') : Prop :=
  (∀ v w, PlaceLiesOver₆ h v w → φ'.fin w = resP (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) (φ.fin v)) ∧
  (∀ (v : RP k) (w : RP k'), w.1.comap (incl h) = v.1 → φ'.re w = φ.re v) ∧
  ∀ (v : RP k) (w : CP k'), w.1.comap (incl h) = v.1 → φ'.co w = restrictRealParameterToComplex (φ.re v)
def Tempered (π : UC k) : Prop := (∀ v, ∀ a ∈ (cuspidalLocalParameters π).fin v, a.2 = 0) ∧
  (∀ w, ∀ a ∈ (cuspidalLocalParameters π).re w, a.2 = 0) ∧ ∀ w, ∀ a ∈ (cuspidalLocalParameters π).co w, a.2.re = 0
def IsTemperedAlmostEverywhere (π : UC k) : Prop := ∀ᶠ v in cofinite, ∀ a ∈ (cuspidalLocalParameters π).fin v, a.2 = 0
end
def symPowerMatrix (k : ℕ) (g : Mat 2 ℂ) : Mat (k + 1) ℂ := Matrix.of fun i j =>
  ((C (g 0 0) + C (g 1 0) * X) ^ (k - j.val) * (C (g 0 1) + C (g 1 1) * X) ^ j.val).coeff i
def symPowerDerivation (k : ℕ) (N : Mat 2 ℂ) : Mat (k + 1) ℂ := Matrix.of fun i j =>
  (C ((k - j.val : ℕ) : ℂ) * (C (N 0 0) + C (N 1 0) * X) * X ^ j.val +
    C (j.val : ℂ) * (C (N 0 1) + C (N 1 1) * X) * X ^ (j.val - 1)).coeff i
def IsSymPowerFinitePlace (x : Pt) (k : ℕ) (φ ψ : Par x) : Prop := ∃ (V : WeilDeligneRep₂ x.k x.P ℂ 2) (U : WeilDeligneRep₂ x.k x.P ℂ (k + 1)),
  V.IsFrobeniusSemisimple ∧ V.par = φ ∧ (∀ w, U.ρ w = symPowerMatrix k (V.ρ w)) ∧ U.N = symPowerDerivation k V.N ∧ U.par = ψ
def IsSymPowerRealPlace (k : ℕ) (φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Prop :=
  (∃ (e e' : Bool) (t t' x x' : ℝ), φ = {(.inl (e, t), x), (.inl (e', t'), x')} ∧
    ψ = (Multiset.range (k + 1)).map fun j : ℕ => (.inl (decide (Odd ((k - j) * e.toNat + j * e'.toNat)),
      ((k : ℝ) - j) * t + j * t'), ((k : ℝ) - j) * x + j * x')) ∨
  ∃ (m : ℕ+) (t x : ℝ), φ = {(.inr (m, t), x)} ∧
    ψ = (((Multiset.range ((k + 1) / 2)).bind fun j : ℕ => SymmetricPowerDeduction.RI.D ((m : ℕ) * (k - 2 * j)) (k * t)) +
      if Even k then {.inl (decide (Odd ((m : ℕ) * (k / 2))), k * t)} else 0).map fun c => (c, k * x)

def PrimeRankGaloisRepresentations : Prop := ∀ (m : ℕ) (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K]
  (τ : Cusp F (Fin m)), m.Prime → Odd m → F ≤ K → τ.IsRegularAlgebraic → τ.dual = τ →
  (∃ B : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), l ∉ B →
    Irr (Gal F) (gen (FC.r ⟨F, inferInstance, τ⟩ l ι))) →
  ∃ τK : Cusp K (Fin m), τK.IsRegularAlgebraic ∧ τK.dual = τK ∧ ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
    Iso (Gal K) (gen (FC.r ⟨K, inferInstance, τK⟩ l ι)) (gen (FC.r ⟨F, inferInstance, τ⟩ l ι))
def C1 (P : ∀ (K : Fld) [NumberField K], Prop) : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F]
  [NumberField K] (h : F ≤ K), P K → ∀ σ : UC K, ∃ S : FormalIsobaricSum F, Unitary S ∧ IsInd h (cuspidalLocalParameters σ) (isobaricLocalParameters S)
def C2 : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (π₁ π₂ : UC F), ∃ S : FormalIsobaricSum F,
  rank S = π₁.1.1 * π₂.1.1 ∧
  (∀ v, sup ((isobaricLocalParameters S).fin v) = sup (tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v))) ∧
  (IsTemperedAlmostEverywhere π₁ ∨ IsTemperedAlmostEverywhere π₂ → Unitary S ∧
    (∀ v, (isobaricLocalParameters S).fin v = tenP ((cuspidalLocalParameters π₁).fin v) ((cuspidalLocalParameters π₂).fin v)) ∧
    ∀ w, (isobaricLocalParameters S).re w = tenP (l := locR) ((cuspidalLocalParameters π₁).re w) ((cuspidalLocalParameters π₂).re w))
def RamanujanRankLeFive : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (π : UC F), π.1.1 ≤ 5 → Tempered π
def SolubleExtensionFieldCase : Prop := ∀ (F K L : Fld) [NumberField F] [IsTotallyReal F] [NumberField K], F ≤ K → K ≤ L →
  SolStep F L → ∀ π : UC K, π.1.1 ≤ 5 → Tempered π
def TemperedOfUnitarySupportAtOnePlace : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (π : UC F),
  (∃ v, ∀ a ∈ sup ((cuspidalLocalParameters π).fin v), a.2 = 0) ∨ (∃ w, ∀ a ∈ (cuspidalLocalParameters π).re w, a.1.isLeft ∧ a.2 = 0) →
  Tempered π
def SymmetricPowerFunctorialityGL2 : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (π : UC F), π.1.1 = 2 → ∀ k : ℕ,
  ∃ S : FormalIsobaricSum F, Unitary S ∧ (∀ v, IsSymPowerFinitePlace (ptV F v) k ((cuspidalLocalParameters π).fin v) ((isobaricLocalParameters S).fin v)) ∧
    ∀ w, IsSymPowerRealPlace k ((cuspidalLocalParameters π).re w) ((isobaricLocalParameters S).re w)
def ArtinAutomorphyTotallyReal : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (N : ℕ) (ρ : Gal F →* Mat N ℂ),
  Continuous ρ → Irred ρ → (∀ (v : InfinitePlace F) (c : Gal F), IsConjAt F v c → ∃ a : ℂ, ρ c = a • 1) →
  ∃ π : UC F, π.1.1 = N ∧
    (∀ v, ∃ V : WeilDeligneRep₂ F (ptV F v).P ℂ N, V.N = 0 ∧ (∀ w (g : Gal F), (g : G) = w.1 → V.ρ w = ρ g) ∧
      (cuspidalLocalParameters π).fin v = V.par) ∧
    ∀ (w : RP F) (c : Gal F), IsConjAt F w.1 c →
      (ρ c = 1 → (cuspidalLocalParameters π).re w = Multiset.replicate N (.inl (false, 0), 0)) ∧
      (ρ c = -1 → (cuspidalLocalParameters π).re w = Multiset.replicate N (.inl (true, 0), 0))
def IsobaricBaseChange (P : ∀ (K : Fld) [NumberField K], Prop) : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F]
  [NumberField K] (h : F ≤ K), P K → ∀ π : UC F, ∃ S : FormalIsobaricSum K, Unitary S ∧ IsRes h (cuspidalLocalParameters π) (isobaricLocalParameters S)
def IsTotallyRealField (K : Fld) [NumberField K] : Prop := IsTotallyReal K
def IsCMNumberField (K : Fld) [NumberField K] : Prop := IsCMField K
structure FunctorialityTheorems : Prop where
  firstClauseTotallyReal : C1 IsTotallyRealField
  firstClauseCM : C1 IsCMNumberField
  c2 : C2
  c3a : RamanujanRankLeFive
  c3b : SolubleExtensionFieldCase
  c3c : TemperedOfUnitarySupportAtOnePlace
  c4 : SymmetricPowerFunctorialityGL2
  c5 : ArtinAutomorphyTotallyReal
  c6_totallyReal : IsobaricBaseChange IsTotallyRealField
  isobaricBaseChangeCM : IsobaricBaseChange IsCMNumberField
end TotallyRealAndCMFunctoriality
