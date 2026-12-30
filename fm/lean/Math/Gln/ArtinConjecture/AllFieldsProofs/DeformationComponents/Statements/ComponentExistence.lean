import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

def Presents (𝒦 : PField p) (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb) (j : DworkFamily.St.Qb →+* PadicAlgCl p) : Prop :=
  ArtinGalois.Loc.IsPadicPlace p k P ∧ DworkFamily.St.Ind j P ∧ DworkFamily.St.localGaloisSubgroup j k P = 𝒦.fixingSubgroup

def ofIntegers {E : PField p} (a : IntegerSubring₂ E) : E := ⟨a.1, a.2.1⟩

structure KisinCrystallineLiftingRing (𝒦 : PField p) (n : ℕ) (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) (E : PField p) where
  R : Type
  [ring : CommRing R]
  [cnl : CA.IsCNL R]
  [alg : Algebra (IntegerSubring₂ E) R]
  [loc : IsLocalHom (algebraMap (IntegerSubring₂ E) R)]
  [fin : Finite (IsLocalRing.ResidueField R)]
  ρ : 𝒦.fixingSubgroup → Mat n R
  lift : IsLift ρ
  reduced : IsReduced R
  flat : ∀ r : R, (p : R) * r = 0 → r = 0
  gen : ∀ (a : R) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c : R | ∃ s i j, c = ρ s i j},
    a - q ∈ IsLocalRing.maximalIdeal R ^ k
  crys : ∀ f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, IsCrys 𝒦 m (toL fun s => (ρ s).map f)
  ofRep : ∀ V : PadicHodge.LRep p (n + 1), IsCrys 𝒦 m V → IsLiftQ (fun s : 𝒦.fixingSubgroup => (V s).val) →
    ∃ f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, ∀ s, (ρ s).map f = (V s.1).val
  univ : ∀ E' ≥ E, ∀ (B : Dom E') (ρ' : 𝒦.fixingSubgroup → Mat n B), IsLift ρ' →
    (∀ b : B.Pt, IsCrys 𝒦 m (toL (pt ρ' b))) →
    ∃ f : R →+* B, (∀ (a : IntegerSubring₂ E) (a' : IntegerSubring₂ E'), a.1 = a'.1 → f (algebraMap _ R a) = algebraMap _ B a') ∧
      ∀ s, (ρ s).map f = ρ' s
  closed : ∀ E' ≥ E, ∀ (B : Dom E') (ρ' : 𝒦.fixingSubgroup → Mat n B), IsLift ρ' →
    B.Dense (fun b => IsCrys 𝒦 m (toL (pt ρ' b))) → ∀ b : B.Pt, IsCrys 𝒦 m (toL (pt ρ' b))

namespace KisinCrystallineLiftingRing
attribute [instance] ring cnl alg loc fin
end KisinCrystallineLiftingRing

section
variable {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

def HasArtinianLifting (kr : KisinCrystallineLiftingRing 𝒦 n m E) : Prop :=
  ∀ (B C : Type) [CommRing B] [Algebra E B] [IsLocalRing B] [IsArtinianRing B] [Module.Finite E B]
    [CommRing C] [Algebra E C] [IsLocalRing C] [IsArtinianRing C] [Module.Finite E C] (φ : B →ₐ[E] C),
    Function.Surjective φ → ∀ f : kr.R →+* C, (∀ a : IntegerSubring₂ E, f (algebraMap _ kr.R a) = algebraMap E C (ofIntegers a)) →
    ∃ f' : kr.R →+* B, (∀ a : IntegerSubring₂ E, f' (algebraMap _ kr.R a) = algebraMap E B (ofIntegers a)) ∧ (φ : B →+* C).comp f' = f

def KSmooth (kr : KisinCrystallineLiftingRing 𝒦 n m E) : Prop :=
  ∀ (L : PField p), FiniteDimensional ℚ_[p] L → ∀ f : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p, (∀ a, f a ∈ L) →
    ∃ (d : ℕ) (ψ : kr.R →+* MvPowerSeries (Fin d) L),
      (∀ 𝔮 ∈ minimalPrimes kr.R, 𝔮 ≤ RingHom.ker f ↔ 𝔮 = RingHom.ker ψ) ∧
      ∀ a, ((MvPowerSeries.constantCoeff (ψ a) : L) : PadicAlgCl p) = f a
end

def geometricPointOfAlgHom {E : PField p} {R : Type} [CommRing R] [Algebra (IntegerSubring₂ E) R] (f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p) :
    PadicAlgCl p ⊗[IntegerSubring₂ E] R →ₐ[PadicAlgCl p] PadicAlgCl p :=
  Algebra.TensorProduct.lift (AlgHom.id (PadicAlgCl p) (PadicAlgCl p)) f fun _ _ => Commute.all _ _

def GeomIrrQ (E : PField p) {R : Type} [CommRing R] [Algebra (IntegerSubring₂ E) R] (𝔮 : Ideal R) : Prop :=
  ∀ c d : PadicAlgCl p ⊗[IntegerSubring₂ E] R,
    (∀ f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, 𝔮 ≤ RingHom.ker f → geometricPointOfAlgHom f c * geometricPointOfAlgHom f d = 0) →
    (∀ f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, 𝔮 ≤ RingHom.ker f → geometricPointOfAlgHom f c = 0) ∨
      ∀ f : R →ₐ[IntegerSubring₂ E] PadicAlgCl p, 𝔮 ≤ RingHom.ker f → geometricPointOfAlgHom f d = 0

def FrobeniusPolyOfCoeffs (C : Const p) (w : ℕ) (a : Fin C.N → PadicAlgCl p) : Polynomial (PadicAlgCl p) :=
  Polynomial.X ^ C.N - ∑ i : Fin C.N, Polynomial.C (a i * (p : PadicAlgCl p) ^ (-Hsum C w (i.val + 1))) *
    Polynomial.X ^ (C.N - (i.val + 1))

def RamifiedTowerField (C : Const p) (π : ℕ → PadicAlgCl p) (j : ℕ) : PField p :=
  UnramifiedQuadraticBase C ⊔ IntermediateField.adjoin ℚ_[p] {π j}

def ST.localFieldGlobalPresentation : Prop := ∀ (𝒦 : PField p), FiniteDimensional ℚ_[p] 𝒦 →
  ∃ (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb) (j : DworkFamily.St.Qb →+* PadicAlgCl p), Presents 𝒦 k P j

def ST.crystallineConditionComparison : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb)
    (j : DworkFamily.St.Qb →+* PadicAlgCl p), FiniteDimensional ℚ_[p] 𝒦 → Presents 𝒦 k P j →
  ∃ h : LocalLiftingRing.HodgeTateWeightFamily p, ∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
    (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)))

def ST.kisinRingSmoothGenericFibre : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb)
    (j : DworkFamily.St.Qb →+* PadicAlgCl p) (h : LocalLiftingRing.HodgeTateWeightFamily p), FiniteDimensional ℚ_[p] 𝒦 → Presents 𝒦 k P j →
  (∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
    (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)))) →
  ∀ V : PadicHodge.LRep p C.N, IsCrys 𝒦 (hodge C w) V → IsLiftQ (fun s : 𝒦.fixingSubgroup => (V s).val) →
  ∃ E₀ : PField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ E ≥ E₀, FiniteDimensional ℚ_[p] E →
    Nonempty (KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E)

def ST.kisinRingArtinianLifting : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) (k : DworkFamily.St.Fld) (P : Ideal DworkFamily.St.Zb)
    (j : DworkFamily.St.Qb →+* PadicAlgCl p) (h : LocalLiftingRing.HodgeTateWeightFamily p), FiniteDimensional ℚ_[p] 𝒦 → Presents 𝒦 k P j →
  (∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
    (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)))) →
  ∃ E₀ : PField p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ E ≥ E₀, FiniteDimensional ℚ_[p] E →
    ∀ kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E, HasArtinianLifting kr

def ST.smoothAtPointsOfFormallySmooth : Prop := ∀ {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p},
  FiniteDimensional ℚ_[p] E → ∀ kr : KisinCrystallineLiftingRing 𝒦 n m E, HasArtinianLifting kr → KSmooth kr

def ST.kisinRingGeometricComponents : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E₀ : PField p),
  FiniteDimensional ℚ_[p] E₀ → (∀ E ≥ E₀, FiniteDimensional ℚ_[p] E → Nonempty (KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E)) →
  (∀ E ≥ E₀, FiniteDimensional ℚ_[p] E → ∀ kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E, KSmooth kr) →
  ∀ V : PadicHodge.LRep p C.N, IsCrys 𝒦 (hodge C w) V → IsLiftQ (fun s : 𝒦.fixingSubgroup => (V s).val) →
  ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ E₀ ≤ E₁ ∧ ∀ E ≥ E₁, FiniteDimensional ℚ_[p] E →
    ∀ (kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E) (f : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p), (∀ s, (kr.ρ s).map f = (V s.1).val) →
      ∀ 𝔮 ∈ minimalPrimes kr.R, 𝔮 ≤ RingHom.ker f → GeomIrrQ E 𝔮

def ST.componentOfMinimalPrime₃ : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p),
  FiniteDimensional ℚ_[p] E → ∀ kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E, KSmooth kr → ∀ 𝔮 ∈ minimalPrimes kr.R,
    GeomIrrQ E 𝔮 → ∃ (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w) X ρ ∧
      ∀ f : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p, 𝔮 ≤ RingHom.ker f → ∃ x : X.Pt, pt ρ x = fun s => (kr.ρ s).map f

def ST.componentStableSmallConj : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {E : PField p}
  (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w) X ρ →
  ∀ (V W : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)) (γ : Mat (2 * C.b) (PadicAlgCl p)),
    (∀ i k, ‖(γ - 1) i k‖ < 1) → (∀ s, W s * γ = γ * V s) → (∃ x : X.Pt, pt ρ x = V) → ∃ x : X.Pt, pt ρ x = W

def ST.componentStableResiduallyTrivialConj : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {E : PField p},
  FiniteDimensional ℚ_[p] E → KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E → ∀ (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X),
    IsComp 𝒦 (hodge C w) X ρ → ∀ V W : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p), IsLiftQ W → IsLiftQ V →
      Conj W V → (∃ x : X.Pt, pt ρ x = V) → ∃ x : X.Pt, pt ρ x = W

def ST.frobeniusRootsUniqueUpToOrder : Prop := ∀ (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {n : ℕ}
  (V : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)) (α α' : Fin (n + 1) → PadicAlgCl p),
  Roots 𝒦 V α → Roots 𝒦 V α' → ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i, α' i = α (σ i)

def ST.towerUniformizerBinomialIrreducible : Prop := ∀ (C : Const p) (E : PField p), FiniteDimensional ℚ_[p] E →
  ∃ π : ℕ → PadicAlgCl p, π 0 = p ∧ (∀ j, π (j + 1) ^ C.N = π j) ∧ ∃ j, 1 ≤ j ∧
    ∀ ζ : PadicAlgCl p, ζ ^ C.N = 1 → ∃ σ ∈ (E ⊔ RamifiedTowerField C π j).fixingSubgroup, σ (π (j + 1)) = ζ * π (j + 1)

def ST.frobeniusPolynomialShiftedPowerPoint : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦)
    (E : PField p) (π : ℕ → PadicAlgCl p) (j : ℕ), FiniteDimensional ℚ_[p] E → π 0 = p →
    (∀ j, π (j + 1) ^ C.N = π j) → 1 ≤ j →
    (∀ ζ : PadicAlgCl p, ζ ^ C.N = 1 → ∃ σ ∈ (E ⊔ RamifiedTowerField C π j).fixingSubgroup, σ (π (j + 1)) = ζ * π (j + 1)) →
  FiniteDimensional ℚ_[p] (RamifiedTowerField C π j) ∧ UnramifiedQuadraticBase C ≤ RamifiedTowerField C π j ∧ resDeg (RamifiedTowerField C π j) = resDeg (UnramifiedQuadraticBase C) ∧
    ∃ a : Fin C.N → PadicAlgCl p, (∀ i, a i ∈ RamifiedTowerField C π j ∧ ‖a i‖ ≤ 1) ∧ ‖a (Fin.last _)‖ = 1 ∧
      (∀ i ≠ Fin.last _, ‖a i‖ < 1) ∧ ∃ β : Fin C.N → PadicAlgCl p,
        ∏ i, (Polynomial.X - Polynomial.C (β i)) = FrobeniusPolyOfCoeffs C w a ∧
        Function.Injective (fun i => β i ^ (resDeg 𝒦 / 2)) ∧
        ∀ i i', ∃ σ ∈ (E ⊔ RamifiedTowerField C π j).fixingSubgroup, σ (β i ^ (resDeg 𝒦 / 2)) = β i' ^ (resDeg 𝒦 / 2)

def ST.componentCompletionPowerSeries : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {E : PField p}
  (kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E), KSmooth kr → ∀ (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X),
    IsComp 𝒦 (hodge C w) X ρ → ∀ (x : X.Pt) (L : PField p), FiniteDimensional ℚ_[p] L → (∀ c, x.f c ∈ L) →
      ∃ (d : ℕ) (ψ : X →+* MvPowerSeries (Fin d) L), Function.Injective ψ ∧
        ∀ c, ((MvPowerSeries.constantCoeff (ψ c) : L) : PadicAlgCl p) = x.f c

def ST.powerSeriesEmbeddingPolynomialCriterion : Prop := ∀ {E : PField p} (X : Dom E) (P : Polynomial X) (L : PField p) (x : X.Pt) (d n : ℕ)
  (ψ : X →+* MvPowerSeries (Fin d) L) (α : Fin (n + 1) → PadicAlgCl p), P.Monic → (∀ c, x.f c ∈ L) →
  Function.Injective ψ → (∀ c, ((MvPowerSeries.constantCoeff (ψ c) : L) : PadicAlgCl p) = x.f c) →
  P.map x.f = ∏ i, (Polynomial.X - Polynomial.C (α i)) → Function.Injective α →
  (∀ i i', ∃ σ ∈ L.fixingSubgroup, σ (α i) = α i') → IsDomain (Polynomial X ⧸ Ideal.span {P})

def ST.frobeniusRootSmallSlopePoint : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦)
  (c : ℝ), c < 1 → ∃ (E' : PField p) (a β : Fin C.N → PadicAlgCl p), FiniteDimensional ℚ_[p] E' ∧ UnramifiedQuadraticBase C ≤ E' ∧
    resDeg E' = resDeg (UnramifiedQuadraticBase C) ∧ (∀ i, a i ∈ E' ∧ ‖a i‖ ≤ 1) ∧ ‖a (Fin.last _)‖ = 1 ∧ (∀ i ≠ Fin.last _, ‖a i‖ < 1) ∧
    ∏ i, (Polynomial.X - Polynomial.C (β i)) = FrobeniusPolyOfCoeffs C w a ∧ ∃ i₀, c < rsize C 𝒦 w (β i₀ ^ (resDeg 𝒦 / 2)) ∧
      ‖∑ i, β i ^ (resDeg 𝒦 / 2)‖ = ‖β i₀ ^ (resDeg 𝒦 / 2)‖

def ST.nearbyPointsZariskiDense : Prop := ∀ {E : PField p} (X : Dom E) (x₀ : X.Pt) (L : PField p), FiniteDimensional ℚ_[p] L →
  (∀ a, x₀.f a ∈ L) → ∀ ε : ℝ, 0 < ε → X.Dense fun y => ∀ a, ‖y.f a - x₀.f a‖ < ε

def ST.frobeniusTraceSizeNearPoint : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (w : ℕ) {E : PField p}
  (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (P : Polynomial X) (k : ℕ), FrobPoly C 𝒦 ρ P k →
  ∀ (x₀ : X.Pt) (γ : Fin C.N → PadicAlgCl p) (i₀ : Fin C.N) (c : ℝ), Roots 𝒦 (pt ρ x₀) γ →
    c < rsize C 𝒦 w (γ i₀) → ‖∑ i, γ i‖ = ‖γ i₀‖ →
    ∃ ε > (0 : ℝ), ∀ y : X.Pt, (∀ a, ‖y.f a - x₀.f a‖ < ε) → ∃ α, Roots 𝒦 (pt ρ y) α ∧ ∃ i, c < rsize C 𝒦 w (α i)

end ArtinAllFieldsProofs.CrystallinePath
