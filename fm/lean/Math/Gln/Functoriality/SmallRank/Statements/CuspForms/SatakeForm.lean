import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld Qb Zb)
open WeilDeligneTheory (ptV)
section defs
variable {K : Type} [Field K] [NumberField K]
abbrev IsobaricMultiset (K : Type) [Field K] [NumberField K] := Multiset (UC K × ℝ)
abbrev sph (π : UC K) (v : Pl K) : Prop := (π.1.2.loc v).Sph
abbrev sat (π : UC K) (v : Pl K) : Multiset ℂ := satR π.1.2 v
abbrev inf (π : UC K) (τ : K →+* ℂ) : Multiset ℂ := π.1.2.inf τ
def IsUnitaryIsobaric (S : IsobaricMultiset K) : Prop := ∀ p ∈ S, p.2 = 0
def HasIsobaricSatake (S : IsobaricMultiset K) (v : Pl K) (a : Multiset ℂ) : Prop := (∀ p ∈ S, sph p.1 v) ∧
  a = S.bind fun p => (sat p.1 v).map fun z : ℂ => z * (q v ^ (-p.2) : ℝ)
def isobaricInfChar (S : IsobaricMultiset K) (τ : K →+* ℂ) : Multiset ℂ := S.bind fun p => (inf p.1 τ).map fun z : ℂ => z + p.2
def TpV (π : UC K) (v : Pl K) : Prop := sph π v ∧ ∀ z ∈ sat π v, ‖z‖ = 1
def TpR (π : UC K) : Prop := (∀ v, sph π v → TpV π v) ∧ (∀ v, CasselmanExponentBound₂ (π.1.2.loc v)) ∧ ∀ τ, ∀ z ∈ inf π τ, ∃ m : ℤ, 2 * z.re = m
def IsTemperedAlmostEverywhere₄ (π : UC K) : Prop := ∀ᶠ v in cofinite, TpV π v
end defs
section clauses
variable (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K]
def R1 : Prop := ∀ π : UC K, ∃ S : IsobaricMultiset F, IsUnitaryIsobaric S ∧
  (∀ v : Pl F, (∀ w : Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ sph π w) →
    HasIsobaricSatake S v (∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (sat π w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))))) ∧
  ∀ τ : F →+* ℂ, isobaricInfChar S τ = ∑ τ' : K →+* ℂ with τ'.comp (algebraMap F K) = τ, inf π τ'
def R6 : Prop := ∀ π : UC F, ∃ S : IsobaricMultiset K, IsUnitaryIsobaric S ∧
  (∀ w : Pl K, sph π (w.under (𝓞 F)) → HasIsobaricSatake S w ((sat π (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
  ∀ τ : K →+* ℂ, isobaricInfChar S τ = inf π (τ.comp (algebraMap F K))
def R2 : Prop := ∀ π π' : UC F, ∃ S : IsobaricMultiset F,
  (∀ v, sph π v → sph π' v → HasIsobaricSatake S v ((sat π v).bind fun z => (sat π' v).map (z * ·))) ∧
  (IsTemperedAlmostEverywhere₄ π ∨ IsTemperedAlmostEverywhere₄ π' → IsUnitaryIsobaric S ∧ ∀ τ, isobaricInfChar S τ = (inf π τ).bind fun z => (inf π' τ).map (z + ·))
def R3 : Prop := ∀ π : UC F, π.1.1 ≤ 5 → TpR π
def R3' : Prop := ∀ π : UC F, (∃ v, TpV π v) ∨ (∃ v, AutomorphicRepresentationsGL.SCusp (π.1.2.loc v)) ∨ (∃ τ, ∀ z ∈ inf π τ, z.re = 0) → TpR π
def R4 : Prop := ∀ π : UC F, π.1.1 = 2 → ∀ k : ℕ, ∃ S : IsobaricMultiset F, IsUnitaryIsobaric S ∧
  (∀ v α β, sph π v → sat π v = {α, β} → HasIsobaricSatake S v ((Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j)) ∧
  ∀ τ s t, inf π τ = {s, t} → isobaricInfChar S τ = (Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t
def R5 : Prop := ∀ (N : ℕ) (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin N) ℂ), Continuous ρ → 0 < N →
  (∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∀ c (ι : AlgebraicClosure F →+* ℂ), (∀ z, ι (c z) = star (ι z)) → ∃ a : ℂ, (ρ c).val = a • 1) →
  ∃ π : UC F, π.1.1 = N ∧
    (∀ (v : Pl F) (P : Ideal (𝓞 (AlgebraicClosure F))) σ, P.IsPrime → P.under (𝓞 F) = v.asIdeal →
      (∀ s, (∀ x, s • x - x ∈ P) → ρ s = 1) → (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) →
      sph π v ∧ sat π v = (ρ σ).val.charpoly.roots) ∧ ∀ τ, inf π τ = Multiset.replicate N 0
end clauses
def R5q (F : Fld) [NumberField F] : Prop := ∀ (N : ℕ) (ρ : CharactersWithLocalConditions.Gal F →* WeilDeligneTheory.Mat N ℂ), Continuous ρ → WeilDeligneTheory.Irred ρ →
  (∀ (v : InfinitePlace F) (c : CharactersWithLocalConditions.Gal F), WeilDeligneTheory.IsConjAt F v c → ∃ a : ℂ, ρ c = a • 1) → ∃ π : UC F, π.1.1 = N ∧
    (∀ (v : Pl F) (P : Ideal Zb) (σ : CharactersWithLocalConditions.Gal F), P.IsMaximal → P.under (𝓞 F) = v.asIdeal →
      (∀ s : CharactersWithLocalConditions.Gal F, s.1 ∈ CharactersWithLocalConditions.Ine P → ρ s = 1) → CharactersWithLocalConditions.IsFrob F P σ.1 → sph π v ∧ sat π v = (ρ σ).charpoly.roots) ∧
    ∀ τ, inf π τ = Multiset.replicate N 0
def Inc (F K : Fld) [Algebra F K] : Prop := ∀ x : F, ((algebraMap F K x : K) : Qb) = x
def UnramifiedParameterSatakeMatch : Prop := ∀ (k : Fld) [NumberField k] (π : UC k) (v : Pl k),
  (sph π v ↔ SymmetricPowerDeduction.Loc.Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧ (sph π v → SymmetricPowerDeduction.Loc.sat ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) = sat π v)
def IsobaricParameterSatakeMatch : Prop := UnramifiedParameterSatakeMatch → ∀ (k : Fld) [NumberField k] (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k),
  (∀ v, SymmetricPowerDeduction.Loc.Unr ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v) → HasIsobaricSatake S v (SymmetricPowerDeduction.Loc.sat ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin v))) ∧
  (∀ (τ : k →+* ℂ) (h : (InfinitePlace.mk τ).IsReal), isobaricInfChar S τ = pz (restrictRealParameterToComplex ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re ⟨_, h⟩))) ∧
  ∀ (τ : k →+* ℂ) (h : (InfinitePlace.mk τ).IsComplex), isobaricInfChar S τ =
    if τ = (InfinitePlace.mk τ).embedding then pz ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).co ⟨_, h⟩) else antiholomorphicExponents ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).co ⟨_, h⟩)
def UnramifiedParameterInduction₂ : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] [Algebra F K] (h : F ≤ K), Inc F K →
  ∀ (φ : ∀ w : Pl K, WeilDeligneTheory.Par (ptV K w)) (v : Pl F),
  (∀ w : Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ SymmetricPowerDeduction.Loc.Unr (φ w)) →
  SymmetricPowerDeduction.Loc.Unr (indFin h φ v) ∧ SymmetricPowerDeduction.Loc.sat (indFin h φ v) =
    ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (SymmetricPowerDeduction.Loc.sat (φ w)).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))
def UnramifiedParameterRestriction₂ : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] [Algebra F K] (h : F ≤ K), Inc F K → ∀ w : Pl K,
  PlaceLiesOver₆ h (w.under (𝓞 F)) w ∧ ∀ φ : WeilDeligneTheory.Par (ptV F (w.under (𝓞 F))), SymmetricPowerDeduction.Loc.Unr φ →
    SymmetricPowerDeduction.Loc.Unr (resP (ptV F (w.under (𝓞 F))) (ptV K w) (WeilDeligneTheory.mv (ptV F (w.under (𝓞 F))) (ptV K w)) φ) ∧
    SymmetricPowerDeduction.Loc.sat (resP (ptV F (w.under (𝓞 F))) (ptV K w) (WeilDeligneTheory.mv (ptV F (w.under (𝓞 F))) (ptV K w)) φ) =
      (SymmetricPowerDeduction.Loc.sat φ).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))
def B1 : Prop := UnramifiedParameterSatakeMatch → IsobaricParameterSatakeMatch → UnramifiedParameterInduction₂ → ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [Algebra F K], Inc F K →
  IsTotallyReal K ∨ IsCMField K → TotallyRealAndCMFunctoriality.FunctorialityTheorems → R1 F K
def B6 : Prop := UnramifiedParameterSatakeMatch → IsobaricParameterSatakeMatch → UnramifiedParameterRestriction₂ → ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [Algebra F K], Inc F K →
  IsTotallyReal K ∨ IsCMField K → TotallyRealAndCMFunctoriality.FunctorialityTheorems → R6 F K
def B2 : Prop := UnramifiedParameterSatakeMatch → IsobaricParameterSatakeMatch → SatakeLocalComponentProperties → ∀ (F : Fld) [NumberField F] [IsTotallyReal F], TotallyRealAndCMFunctoriality.C2 → TensorProductLocalParameters.T2 → R2 F
def B4 : Prop := UnramifiedParameterSatakeMatch → IsobaricParameterSatakeMatch → ∀ (F : Fld) [NumberField F] [IsTotallyReal F], TotallyRealAndCMFunctoriality.SymmetricPowerFunctorialityGL2 → R4 F
def B5 : Prop := UnramifiedParameterSatakeMatch → ∀ (F : Fld) [NumberField F] [IsTotallyReal F], TotallyRealAndCMFunctoriality.ArtinAutomorphyTotallyReal → R5q F
def JacquetTemperedCasselmanBound : Prop := ∀ (k : Fld) [NumberField k] (π : UC k) (v : Pl k), SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) → CasselmanExponentBound₂ (π.1.2.loc v)
def B3 : Prop := UnramifiedParameterSatakeMatch → JacquetTemperedCasselmanBound → (∀ (k : Fld) [NumberField k] (π : UC k), TotallyRealAndCMFunctoriality.Tempered π → TpR π) ∧
  ∀ (F : Fld) [NumberField F] [IsTotallyReal F], TotallyRealAndCMFunctoriality.TemperedOfUnitarySupportAtOnePlace → R3' F
def Tr : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K),
  ∃ pl : Pl K ≃ Pl k, (∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* K) x ∈ v.asIdeal) ∧
    ∀ π : UC K, ∃ π' : UC k, π'.1.1 = π.1.1 ∧ (∀ τ : K →+* ℂ, inf π' (τ.comp (σ : k →+* K)) = inf π τ) ∧
      ∀ v, (sph π' (pl v) ↔ sph π v) ∧ (sph π v → sat π' (pl v) = sat π v) ∧
        (AutomorphicRepresentationsGL.SCusp (π'.1.2.loc (pl v)) ↔ AutomorphicRepresentationsGL.SCusp (π.1.2.loc v)) ∧ (CasselmanExponentBound₂ (π'.1.2.loc (pl v)) ↔ CasselmanExponentBound₂ (π.1.2.loc v))
def TransportAlongFieldIso : Prop := Tr → ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K),
  (R2 k → R2 K) ∧ (R3 k → R3 K) ∧ (R3' k → R3' K) ∧ (R4 k → R4 K)
def FieldTowerTransport : Prop := Tr → ∀ (f k F K : Type) [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K), (∀ x, σ (algebraMap f k x) = algebraMap F K (s x)) →
  (R1 f k → R1 F K) ∧ (R6 f k → R6 F K)
def G5 : Prop := Tr → (∀ (F : Fld) [NumberField F] [IsTotallyReal F], R5q F) →
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], R5 F
def Mod : Prop := (∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K],
    ∃ (f k : Fld) (_ : NumberField f) (_ : IsTotallyReal f) (_ : NumberField k) (_ : Algebra f k) (s : f ≃+* F) (σ : k ≃+* K),
      Inc f k ∧ (∀ x, σ (algebraMap f k x) = algebraMap F K (s x)) ∧ (IsTotallyReal K → IsTotallyReal k) ∧ (IsCMField K → IsCMField k)) ∧
  ∀ (F K L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K] [Field L] [NumberField L]
    [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L], Group.IsSolvable (L ≃ₐ[F] L) →
    ∃ (f k l : Fld) (_ : NumberField f) (_ : IsTotallyReal f) (_ : NumberField k), Nonempty (k ≃+* K) ∧ f ≤ k ∧ k ≤ l ∧ CharactersWithLocalConditions.SolStep f l
def UpS : Prop := Up → ∀ (K : Type) [Field K] [NumberField K] (S : IsobaricMultiset K), ∃ S' : RealIsobaricSum K, (IsUnitaryIsobaric S → S'.Unitary) ∧
  (∀ v a, HasIsobaricSatake S v a → S'.HasIsobaricSatakeParameters v a) ∧ ∀ τ, S'.HasIsobaricInfinitesimalCharacter τ (isobaricInfChar S τ)
def Dn : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : Form K), ∃ π : UC K, π.1.1 = f.n ∧
  (∀ v a, Sat v f.φ a → sph π v ∧ sat π v = a) ∧ (∀ τ l, HasInfinitesimalCharacter τ f.φ l → inf π τ = l) ∧
  (∀ v, IsSupercuspidalFormAt v f.φ → AutomorphicRepresentationsGL.SCusp (π.1.2.loc v)) ∧ (TpR π → f.Bounds)
def AsDn : Prop := Down → HkL → SatakeLocalComponentProperties → LinkedFormLocalComparison → JacquetContractingOperatorEigenvalueBound → Dn
end RamanujanSelberg
