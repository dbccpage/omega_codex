import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AutomorphyTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc
def LL : Sp.LocalLanglandsFunction := Classical.epsilon Sp.IsLocalLift
def StdPsi {K : TotallyRealSubfield} {S0 : Finset (TotallyRealFieldFinitePlace K)} (ψ : SymplecticTransfer.GlobalAddCharacter K.K S0) : Prop :=
  ∀ v, Sp.locPsi ψ v = WeilDeligneTheory.psi (WeilDeligneTheory.pt K v)
structure GlobalData (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K) where
  ψ : SymplecticTransfer.GlobalAddCharacter K.K {v₀}
  std : StdPsi ψ
  m : SymplecticTransfer.SymplecticMeasureData K.K {v₀} n
  σ0 : SymplecticTransfer.Sigma0 K.K {v₀} n 0
  ds : ∀ w, Sp.IsDiscreteSeries (σ0.re w) (lam w)
  gen : SymplecticTransfer.IsGenericAtExceptionalPlaces ψ m σ0
  a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter (WeilDeligneTheory.pt K v₀).k (WeilDeligneTheory.pt K v₀).P
  sc : ∀ σ, SymplecticTransfer.InT ψ m σ0 σ → ∃ 𝒲, Sp.IsWhittakerComponent ψ m σ v₀ 𝒲 ∧
    LL K v₀ n (Sp.locPsi ψ v₀) 𝒲 = {((a, 0), 0)}
def GlobalData.IsTau {K n lam v₀} (D : GlobalData K n lam v₀) (σ : Submodule ℂ (SymplecticTransfer.GA K.K {v₀} n → ℂ)) (τ : UC K.K) : Prop :=
  Sp.Form n {τ} ∧ Sp.Lift LL D.ψ D.m σ {τ}
def TT (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K) : Set (UC K.K) :=
  if h : Nonempty (GlobalData K n lam v₀) then
    {τ | ∃ σ, SymplecticTransfer.InT h.some.ψ h.some.m h.some.σ0 σ ∧ h.some.IsTau σ τ} else ∅
def IsWeaklyCompatibleUpToIso {K : TotallyRealSubfield} (R : ∀ ι : PrimeWithPadicComplexIso, MatrixGaloisRep ι K) : Prop :=
  ∃ (n : ℕ) (ρ : ∀ (l : ℕ) [Fact l.Prime], (AutomorphyLiftingStatement.Ql l ≃+* ℂ) → AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol l)) (H : _),
    IsWeaklyCompatibleFamily K.K ρ H ∧ (∀ τ, (H τ).card = n) ∧ ∀ ι : PrimeWithPadicComplexIso, (R ι).Iso (toG ι (AutomorphyLiftingStatement.gen (ρ ι.l ι.e)))
def galoisHodgeTateData₂ : GaloisHodgeTateData where
  T := TT
  gal := galoisRepOfUnitaryCusp
  IsHodgeTate₂ {_ K} r := PadicHodge.isHodgeTateAboveEll K.K (ofG r)
  HT {ι K} r v := PadicHodge.ht K.K (ofG r) (ι.e.symm.toRingHom.comp v.embedding)
  IsWeaklyCompatible := IsWeaklyCompatibleUpToIso
abbrev W0 [Fact CharCusp] : AutomorphicData := world galoisHodgeTateData₂
structure WeilGroupTheorems : Prop where
  weil : WeilDeligneTheory.T.Weil
  dec : WeilDeligneTheory.T.Dec
  rc : WeilDeligneTheory.T.Rec
  psi : WeilDeligneTheory.T.Psi
  hecke : WeilDeligneTheory.T.Hecke
  eps : WeilDeligneTheory.T.Eps
  par : WeilDeligneTheory.T.ParFacts
  groth : WeilDeligneTheory.T.GrothendieckMonodromyTheorem
  laws : ∀ x : WeilDeligneTheory.Pt, (WeilDeligneTheory.locOf x).Laws
  cheb : CharactersWithLocalConditions.Chebotarev
structure Bas : Prop where
  inv : T.Inv
  cusps : T.Cusps
  abs : T.HeckeAbs
  conj : T.Conj
  gl1 : T.GL1CuspFormsAreHeckeCharacters
  cc : T.CentralCharacterExistsUnique
  locF : T.LocalComponentsAdmissible
  locInf : T.LocInf
  locCj : T.ComplexConjLocalComponents
  locConj : T.LocConj
  recX : T.LocalLanglandsCompatibilities
def ArchimedeanLanglandsClassification : Prop := T.LocInf ∧ T.ComplexConjLocalComponents
structure GlobalGLTheorems : Prop where
  flath : FlathTheorem
  lang : ArchimedeanLanglandsClassification
  loc : LocalGLRepresentationTheorems
  smo : StrongMultiplicityOne₃
  jacquetShalikaMultiplicityOne : JacquetShalikaStrongMultiplicityOne
  sha : ShalikaCuspidalComponentsGeneric
  exp : Exp
  jacquetShalikaConvergence : JacquetShalikaRankinSelbergConvergence
  rs : RS
  sym2 : Sym2
  ac : ArthurClozelCyclicBaseChange
structure GalP : Prop where
  polarizedGaloisRepExistence₂ : PolarizedGaloisRepExistence
  b2 : B2
  clozel : Clozel
  automorphyTwist₂ : AutomorphyTwist
  automorphySolubleDescent₂ : AutomorphySolubleDescent
  automorphyInduction₂ : AutomorphyInduction
  potDiagonalizableLifting : PotDiagonalizableAutomorphyLifting
  changeOfWeightAndLevel₂ : ChangeOfWeightAndLevel
  residualIrreducibilityDensityOne₂ : ResidualIrreducibilityDensityOne
  potentialAutomorphy₃ : CompatibleSystemPotentialAutomorphy
  minimalAutomorphyLifting₂ : ThorneMinimalAutomorphyLifting
  steinbergOrdinary₂ : GeraghtySteinbergOrdinary
  ordinaryAutomorphyLifting₂ : ThorneOrdinaryAutomorphyLifting
  chev : ChevalleyTensorSemisimple₂
end AutomorphicRepresentationsGL
end
end
section
open NumberField
open scoped Pointwise
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m d : ℕ}
def IsWeakLifting (π : Cusp k (Fin n)) (Pi : Fin d → Cusp k' (Fin m)) : Prop := ∃ B : Finset ℕ, ∀ P hP, Off B P →
  resP (ptk k P hP) (ptk k' P hP) 1 (π.par (ptk k P hP)) = ∑ j, (Pi j).par (ptk k' P hP)
def IsStrongLifting (h : k ≤ k') (π : Cusp k (Fin n)) (Pi : Fin d → Cusp k' (Fin m)) : Prop :=
  (∀ P hP, resP (ptk k P hP) (ptk k' P hP) 1 (π.par (ptk k P hP)) = ∑ j, (Pi j).par (ptk k' P hP)) ∧
  (∀ φ, π.parameterAtEmbedding (φ.comp (incl h)) = ∑ j, (Pi j).parameterAtEmbedding φ) ∧
  ∀ (w' : RP k') (w : RP k), w'.1.comap (incl h) = w.1 → π.parR w = ∑ j, (Pi j).parR w'
end
def CyclicBaseChangeWeak : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → d.Prime →
  (∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary → π.tw η ≠ π →
    ∃ π' : Cusp k' (Fin n), π'.Unitary ∧ IsWeakLifting π ![π'] ∧ π'.cj σ = π') ∧
  (∀ (n : ℕ) (π' : Cusp k' (Fin n)), 0 < n → π'.Unitary → π'.cj σ = π' →
    (∃ π : Cusp k (Fin n), π.Unitary ∧ IsWeakLifting π ![π']) ∧ ∀ π₁ π₂ : Cusp k (Fin n), π₁.Unitary → π₂.Unitary →
      IsWeakLifting π₁ ![π'] → IsWeakLifting π₂ ![π'] → ∃ i : ℕ, π₂ = (fun π => π.tw η)^[i] π₁) ∧
  ∀ (m : ℕ) (π' : Cusp k' (Fin m)), 0 < m → π'.Unitary → π'.cj σ ≠ π' → ∃ π : Cusp k (Fin (m * d)),
    π.Unitary ∧ IsWeakLifting π (fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm) ∧ π.tw η = π
def WeakLiftingIsStrong : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η (C : CycExt k k' d s σ η),
  d.Prime → ∀ (n m r : ℕ) (π : Cusp k (Fin n)) (Pi : Fin r → Cusp k' (Fin m)), 0 < m → n = m * r → π.Unitary →
    (∀ j, (Pi j).Unitary) → IsWeakLifting π Pi → IsStrongLifting C.le π Pi
structure GlobP0 : Prop where
  flath : FlathTheorem
  lang : ArchimedeanLanglandsClassification
  loc : LocalGLRepresentationTheorems
  smo : StrongMultiplicityOne₃
instance : Coe GlobalGLTheorems GlobP0 := ⟨fun G => ⟨G.flath, G.lang, G.loc, G.smo⟩⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
def polyOf (M : Multiset ℂ) : Polynomial ℂ := (M.map fun α => Polynomial.X - Polynomial.C α).prod
def FC.sat (π : FC n) (P : Ideal Zb) : Multiset ℂ := if h : P.IsMaximal then SymmetricPowerDeduction.Loc.sat (π.normalizedTwistParameter P h) else 0
def HasFr (k : Fld) (ι : Ql l ≃+* ℂ) (R : Rep n (Ql l)) (t : Ideal Zb → Multiset ℂ) : Prop :=
  ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R ∧
    ∀ φ, IsFrob k P φ → (R φ⁻¹).val.charpoly.map ι.toRingHom = polyOf (t P)
def ForAlmostAllPrimes₂ (p : Ideal Zb → Prop) : Prop := ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → p P
def IsRepQ (H : Subgroup G) (R : Rep n (Ql l)) : Prop := IsHom H R ∧ ContinuousOn (fun g => (R g).val) H
def relativeResidueDegree₂ (k k' : Fld) (P : Ideal Zb) : ℕ := Nat.log (GaloisComparison.qq k P) (GaloisComparison.qq k' P)
namespace T
def ChebotarevBrauerNesbitt : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) ι (R R' : Rep n (Ql l)) t, FiniteDimensional ℚ k →
  IsRepQ (Gal k) R → IsRepQ (Gal k) R' → IsSemisimpleOn₂ (Gal k) R → IsSemisimpleOn₂ (Gal k) R' → HasFr k ι R t →
  HasFr k ι R' t → Iso (Gal k) R R'
def Cliff : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k k' : Fld) (R : Rep n (Ql l)), FiniteDimensional ℚ k' →
  k ≤ k' → IsHom (Gal k) R → IsSemisimpleOn₂ (Gal k) R → IsSemisimpleOn₂ (Gal k') R
def Lat : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : Fld), FiniteDimensional ℚ k →
  (∀ R : Rep n (Ql l), IsRepQ (Gal k) R → ∃ ρ : Rep n (Ol l), IsRep (Gal k) ρ ∧ Iso (Gal k) R (gen ρ)) ∧
  ∀ (H : Subgroup G) (ρ ρ' : Rep n (Ol l)), IsHom H ρ → IsHom H ρ' → Iso H (gen ρ) (gen ρ') →
    (Irr H (red ρ) → Iso H ρ ρ') ∧ (Irr H (red ρ) → Irr H (gen ρ))
def CompositumIsCMField₂ : Prop := ∀ F E₀ : Fld, TR F → ImaginaryQuadratic E₀ → ∃ (_ : FiniteDimensional ℚ ↥(F ⊔ E₀))
  (_ : NumberField ↥(F ⊔ E₀)) (_ : IsCMField ↥(F ⊔ E₀)), (∀ c, IsCx c → c ∈ Gal F ∧ c ∉ Gal E₀ ∧ c * c = 1) ∧
  (∃ c, IsCx c) ∧ (∀ s ∈ Gal F, ∀ s' ∈ Gal F, s ∉ Gal E₀ → s' ∉ Gal E₀ → s * s' ∈ Gal E₀) ∧
  (∀ s ∈ Gal F, ∀ g ∈ Gal (F ⊔ E₀), s * g * s⁻¹ ∈ Gal (F ⊔ E₀)) ∧
  ∀ s ∈ Gal F, s ∉ Gal E₀ → ∀ a : ↥(F ⊔ E₀), (IsCMField.complexConj ↥(F ⊔ E₀) a : Qb) = s a
def PolarizationComparison : Prop := ∀ (n l : ℕ) [Fact l.Prime] (F E₀ : Fld) (R : Rep n (Ol l)), TR F → ImaginaryQuadratic E₀ →
  IsHom (Gal (F ⊔ E₀)) R → (PolOdd (F ⊔ E₀) (gen R) → Polar F E₀ R) ∧
  (Odd n → Irr (Gal (F ⊔ E₀)) (gen R) → Polar F E₀ R → PolOdd (F ⊔ E₀) (gen R))
def FrOps : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) ι (R : Rep n (Ql l)) t, FiniteDimensional ℚ k →
  IsRepQ (Gal k) R → HasFr k ι R t →
  (∀ R', Iso (Gal k) R R' → HasFr k ι R' t) ∧ (∀ t', ForAlmostAllPrimes₂ (fun P => t P = t' P) → HasFr k ι R t') ∧
  (∀ t', HasFr k ι R t' → ForAlmostAllPrimes₂ fun P => t P = t' P) ∧
  (∀ k', k ≤ k' → FiniteDimensional ℚ k' → HasFr k' ι R fun P => (t P).map (· ^ relativeResidueDegree₂ k k' P)) ∧
  (∀ a : ℤ, IsRepQ (Gal k) (twE R a) ∧ (IsSemisimpleOn₂ (Gal k) R → IsSemisimpleOn₂ (Gal k) (twE R a)) ∧
    HasFr k ι (twE R a) fun P => (t P).map (· * (GaloisComparison.qq k P : ℂ) ^ (-a))) ∧
  (∀ s : G, (∀ g, g ∈ Gal k ↔ s * g * s⁻¹ ∈ Gal k) → HasFr k ι (fun g => R (s * g * s⁻¹)) fun P => t (s • P)) ∧
  (∀ R' : Rep n (Ql l), (∀ g ∈ Gal k, (R' g).val = (R g)⁻¹.valᵀ) → HasFr k ι R' fun P => (t P).map (·⁻¹)) ∧
  ∀ σ : ℂ ≃+* ℂ, HasFr k (ι.trans σ) R fun P => (t P).map σ
def SatGal : Prop :=
  (∀ (n : ℕ) (π : FC n), ForAlmostAllPrimes₂ fun P => ∀ hP, (π.loc P hP).Sph ∧ Unr (π.normalizedTwistParameter P hP) ∧ (π.sat P).card = n ∧
    ∀ α ∈ π.sat P, α ≠ 0) ∧
  ∀ (n l : ℕ) [Fact l.Prime] (π : FC n) ι (R : Rep n (Ql l)), IsRepQ (Gal π.k) R →
    ForAlmostAllPrimes₂ (fun P => ∀ hP, wdPar (π.pt P hP) ι (fun g => (R g).val) = π.normalizedTwistParameter P hP) → HasFr π.k ι R π.sat
def SatSMO : Prop := ∀ (n : ℕ) (k : Fld) (fd : FiniteDimensional ℚ k) π π',
  ForAlmostAllPrimes₂ (fun P => FC.sat (n := n) ⟨k, fd, π⟩ P = FC.sat ⟨k, fd, π'⟩ P) → π = π'
def ParOps : Prop := ∀ (n : ℕ) (x : Pt) (π : Cusp x.k (Fin n)),
  π.dual.par x = dualP (π.par x) ∧ (∀ χ : Hecke x.k, (π.tw χ).par x = tenP (π.par x) (parameterOfQuasicharacter x (χ.loc x.v))) ∧
  (∀ t : ℝ, (π.twAbs t).par x = shift t (π.par x)) ∧
  rec' x _ ((π.loc x.v).tw ((1 - (n : ℂ)) / 2)) = shift ((1 - (n : ℝ)) / 2) (π.par x) ∧
  parameterDim (π.par x) = n ∧ ((π.loc x.v).Sph ↔ Unr (π.par x)) ∧
  ∀ (y : Pt) (s : G) (σ : x.k ≃+* y.k) (π' : Cusp y.k (Fin n)), y.P = s • x.P → (∀ a, (σ a : Qb) = s a) →
    IsConj σ π π' → π'.par y = resP x y s (π.par x)
def SatOps : Prop := ∀ (n : ℕ) (k : Fld) (fd : FiniteDimensional ℚ k),
  letI : NumberField k := { to_finiteDimensional := fd }
  ∀ π : Cusp k (Fin n),
  ForAlmostAllPrimes₂ (fun P => FC.sat ⟨k, fd, π.dual⟩ P = (FC.sat ⟨k, fd, π⟩ P).map fun α => α⁻¹ * (GaloisComparison.qq k P : ℂ) ^ (n - 1)) ∧
  (∀ t : ℝ, ForAlmostAllPrimes₂ fun P => FC.sat ⟨k, fd, π.twAbs t⟩ P =
    (FC.sat ⟨k, fd, π⟩ P).map (· * (GaloisComparison.qq k P : ℂ) ^ (-(t : ℂ)))) ∧
  (∀ (s : G) (σ : k ≃+* k), (∀ a, (σ a : Qb) = s a) →
    ForAlmostAllPrimes₂ fun P => FC.sat ⟨k, fd, π.cj σ⟩ P = FC.sat ⟨k, fd, π⟩ (s • P)) ∧
  (∀ (χ : Gal k →* ℂˣ) (η : Hecke k) (N : Fld), FiniteDimensional ℚ N → (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) →
    IsArt χ η → ForAlmostAllPrimes₂ fun P => ∀ φ : Gal k, IsFrob k P φ →
      FC.sat ⟨k, fd, π.tw η⟩ P = (FC.sat ⟨k, fd, π⟩ P).map (· * (χ φ⁻¹ : ℂ))) ∧
  (∀ (σ : ℂ ≃+* ℂ) π', (∀ v, IsAutC σ (π.loc v) (Cusp.loc π' v)) →
    ForAlmostAllPrimes₂ fun P => FC.sat ⟨k, fd, π'⟩ P = (FC.sat ⟨k, fd, π⟩ P).map σ) ∧
  ∀ π' : FC n, (WBC ⟨k, fd, π⟩ π' ↔ k ≤ π'.k ∧
    ForAlmostAllPrimes₂ fun P => π'.sat P = (FC.sat ⟨k, fd, π⟩ P).map (· ^ relativeResidueDegree₂ k π'.k P))
def WtOps : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)),
  (∀ τ, π.inf τ = pz (π.parameterAtEmbedding τ) ∧ (π.parameterAtEmbedding τ).card = n ∧ π.dual.parameterAtEmbedding τ = (π.parameterAtEmbedding τ).map (fun a => (-a.1, -a.2)) ∧
    π.parameterAtEmbedding ((starRingEnd ℂ).comp τ) = (π.parameterAtEmbedding τ).map (fun a => (-a.1, a.2)) ∧
    (∀ z : ℂ, (π.twAbs z).parameterAtEmbedding τ = (π.parameterAtEmbedding τ).map fun a => (a.1, a.2 + z)) ∧
    ∀ σ : K ≃+* K, (π.cj σ).parameterAtEmbedding (τ.comp σ.toRingHom) = π.parameterAtEmbedding τ) ∧
  (∀ a b, π.Wt a → π.Wt b → a = b) ∧ (∀ a, π.Wt a → π.dual.Wt fun τ i => -a τ i.rev) ∧
  (π.IsRegularAlgebraic ↔ ∀ τ, ∃ M : Multiset ℤ, M.Nodup ∧ π.inf τ = M.map fun j : ℤ => (j : ℂ) + ((n : ℂ) - 1) / 2) ∧
  (∀ (η : Hecke K) (N : ℕ), 0 < N → (∀ x, η.χ x ^ N = 1) → ∀ τ, (π.tw η).parameterAtEmbedding τ = π.parameterAtEmbedding τ)
end T
end AutomorphicRepresentationsGL
end
end
section
open scoped Pointwise
namespace AutomorphicRepresentationsGL.T
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
def SatRes : Prop := (∀ (x y : Pt) (φ : Par x), x.IsLocalExtension y → Unr φ → Unr (resP x y 1 φ) ∧
    sat (resP x y 1 φ) = (sat φ).map (· ^ relativeResidueDegree₂ x.k y.k x.P)) ∧
  (∀ (x y : Pt) (s : G) (φ : Par x), y.P = s • x.P → (∀ g, g ∈ Gal x.k ↔ s * g * s⁻¹ ∈ Gal y.k) → Unr φ →
    sat (resP x y s φ) = sat φ ∧ y.q = x.q) ∧
  ∀ (x : Pt) (φ φ' : Par x), Unr φ → Unr φ' → sat φ = sat φ' → φ = φ'
end AutomorphicRepresentationsGL.T
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL.T
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable [Fact CharCusp]
def ArtinFiniteOrderGaloisToHeckeCharacter : Prop := (∀ X : GaloisHodgeTateData, WeilDeligneTheory.ArtinMapCompatible (rest X)) ∧
  ∀ (k : Fld) [NumberField k] (χ : Gal k →* ℂˣ) (N : Fld), FiniteDimensional ℚ N →
    (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) → ∃ η : Hecke k, IsArt χ η ∧
    (∃ r : ℕ, 0 < r ∧ ∀ x, η.χ x ^ r = 1) ∧ (∀ r : ℕ, (∀ g, χ g ^ r = 1) → ∀ x, η.χ x ^ r = 1) ∧
    (∀ P hP, parameterOfQuasicharacter (ptk k P hP) (η.loc (ptk k P hP).v) =
      parameterOfCharacter (ptk k P hP) (restrictConjCharacter (WW k P) 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ)))) ∧
    ∀ (w : RP k) (c : Gal k), IsConjAt k w.1 c → η.re w (-1) = χ c ∧ ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1
def CycOf : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) (ξ : G → Multiplicative (ZMod d))
  (s : G), d.Prime → k ≤ k' → IsHom (Gal k) ξ → (∀ g ∈ Gal k, ξ g = 1 ↔ g ∈ Gal k') → s ∈ Gal k →
  ξ s = Multiplicative.ofAdd 1 → ∃ σ η, CycExt k k' d s σ η
def Norm : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') (χ : Hecke k),
  ∃ χ' : Hecke k', IsStrongBaseChange h χ.cusp χ'.cusp
def HeckeCM : Prop := ∀ (k : Fld) (fd : FiniteDimensional ℚ k),
  letI : NumberField k := { to_finiteDimensional := fd }
  ∀ [IsCMField k] (a : (k →+* ℂ) → ℤ), (∀ τ, a ((starRingEnd ℂ).comp τ) = -a τ) →
  ∃ ψ : Hecke k, ψ.cusp.Unitary ∧ ψ.cusp.IsRegularAlgebraicConjSelfDual ∧ ψ.cusp.Wt (fun τ _ => a τ) ∧
    (∀ τ, ψ.cusp.parameterAtEmbedding τ = {(-2 * a τ, 0)}) ∧
    ∀ c, IsCx c → ForAlmostAllPrimes₂ fun P => Same k P (c • P) → FC.sat ⟨k, fd, ψ.cusp⟩ P = {1}
def DyadicQuadraticCharacter : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K) (m : ℕ), m.Prime → m ≠ 2 → SymmetricPowerDeduction.Dv v₀ 2 →
  ∃ (M : SymmetricPowerDeduction.TotallyRealSubfield) (ξ : G → Multiplicative (ZMod m)) (θ : Gal M.K →* ℂˣ) (N : Fld) (t : G), K.K ≤ M.K ∧
    IsHom (Gal K.K) ξ ∧ (∀ g ∈ Gal K.K, ξ g = 1 ↔ g ∈ Gal M.K) ∧ FiniteDimensional ℚ N ∧
    (∀ g : Gal M.K, (g : G) ∈ Gal N → θ g = 1) ∧ (∀ g, θ g ^ 2 = 1) ∧ t ∈ (pt K v₀).W ∧
    ξ t = Multiplicative.ofAdd 1 ∧ ∃ g g' : Gal M.K, (g : G) ∈ (pt K v₀).W ∧ (g' : G) = t * g * t⁻¹ ∧
      θ g' ≠ θ g
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.Loc in
def HeckeF : Prop := ∀ X : GaloisHodgeTateData,
  (∀ {F K : TotallyRealSubfield} (h : F ≤ K) (μ : (world X).Cusp F), (world X).rank μ = 1 →
    ∃ μ' : (world X).Cusp K, (world X).par μ' = RestrictFamily h ((world X).par μ)) ∧
  (∀ K : TotallyRealSubfield, ∃ Λ : AddSubgroup (TotallyRealFieldInfinitePlace K → ℝ),
    (∀ t : TotallyRealFieldInfinitePlace K → ℝ, ∑ v, t v = 0 → t ∈ Submodule.span ℝ (Λ : Set (TotallyRealFieldInfinitePlace K → ℝ))) ∧
    ∀ t ∈ Λ, ∀ j : TotallyRealFieldInfinitePlace K → Bool, ∃ μ : (world X).Cusp K, (world X).rank μ = 1 ∧
      ∀ v, reP ((world X).par μ) v = {(.inl (j v, t v), 0)}) ∧
  (∀ (K : TotallyRealSubfield) (j : TotallyRealFieldInfinitePlace K → Bool), ∃ χ : (world X).Cusp K, (world X).rank χ = 1 ∧
    (∀ v, reP ((world X).par χ) v = {(.inl (j v, 0), 0)}) ∧
    ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, tr ((world X).par χ) v 2 = 1) ∧
  ∀ (K : TotallyRealSubfield) (l : ℕ), l.Prime → l ≠ 2 → ∃ χ : (world X).Cusp K, (world X).rank χ = 1 ∧
    (∀ v, reP ((world X).par χ) v = {(.inl (false, 0), 0)}) ∧
    (∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, tr ((world X).par χ) v l = 1) ∧
    ∃ᶠ v : TotallyRealFieldFinitePlace K in cofinite, tr ((world X).par χ) v 1 ≠ 1
end AutomorphicRepresentationsGL.T
end
end
section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction
structure PadicHodgeGaloisLaws [Fact CharCusp] : Prop where
  iso : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.Iso r' → W0.IsHT r → W0.IsHT r' ∧ ∀ v, W0.HT r v = W0.HT r' v
  res : ∀ {ι F K} (h : F ≤ K) (r : MatrixGaloisRep ι F), W0.IsHT r →
    W0.IsHT (r.res h) ∧ ∀ w, W0.HT (r.res h) w = W0.HT r (w.comap (SymmetricPowerDeduction.incl h))
  ten : ∀ {ι K} (r r' : MatrixGaloisRep ι K), W0.IsHT r → W0.IsHT r' → W0.IsHT (r.kroneckerTensorProduct r') ∧
    ∀ v, W0.HT (r.kroneckerTensorProduct r') v = (W0.HT r v).bind fun a => (W0.HT r' v).map (a + ·)
  sen : ∀ {ι K} (r r' : MatrixGaloisRep ι K) (v : TotallyRealFieldInfinitePlace K), W0.IsHT r → W0.IsHT r' →
    ∃ g g', HasPrimePowerEigenvalues g (W0.HT r v) ∧ HasPrimePowerEigenvalues g' (W0.HT r' v) ∧
      ∀ (U : Subgroup (GG K)), IsOpen (U : Set (GG K)) →
      ∀ p : MvPolynomial ((Fin r.n × Fin r.n) ⊕ (Fin r'.n × Fin r'.n)) ι.k,
        (∀ u ∈ U, p.eval (Sum.elim (fun x => r.ρ u x.1 x.2) fun x => r'.ρ u x.1 x.2) = 0) →
        p.eval (Sum.elim (fun x => g x.1 x.2) fun x => g' x.1 x.2) = 0
end AutomorphicRepresentationsGL
end
