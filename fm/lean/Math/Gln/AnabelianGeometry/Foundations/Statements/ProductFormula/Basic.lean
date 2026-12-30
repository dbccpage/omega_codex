import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Correspondence
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
abbrev ClosureValuationSubring (K : Type) [Field K] := ValuationSubring (Cl K)
abbrev PadicAlgClosure₃ (l : ℕ) [Fact l.Prime] := PadicAlgCl l
abbrev PadicAlgClosureIntegers₅ (l : ℕ) [Fact l.Prime] := integralClosure ℤ_[l] (PadicAlgCl l)
abbrev MatrixValuedFunction (G R : Type) (d : ℕ) := G → Matrix (Fin d) (Fin d) R
def IsFunctionFieldCharPrimeToEll (l p : ℕ) (ka K : Type) [Field ka] [Field K] [Algebra ka K] : Prop := p.Prime ∧ l ≠ p ∧ Finite ka ∧ CharP ka p ∧ B.IsFunField ka K
section G
variable {G R : Type} [Group G] [CommRing R] {d d' : ℕ}
def IsMultiplicativeOn₄ (H : Subgroup G) (f : MatrixValuedFunction G R d) : Prop := f 1 = 1 ∧ ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h
def k1 (f : MatrixValuedFunction G R d) (g : G) : R[X] := (f g).charpolyRev
def k2 (f : MatrixValuedFunction G R d) (f' : MatrixValuedFunction G R d') (g : G) : R[X] := (f g ⊗ₖ f' g).charpolyRev
def ik (H' H : Subgroup G) (κ : G → R[X]) (g : H) : R[X] := ∏ᶠ o : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (H ⧸ H'.subgroupOf H),
  expand R (Function.minimalPeriod (g • ·) o.out) (κ (o.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) o.out * o.out.out : H))
def sc (χ : G → R) (f : MatrixValuedFunction G R d) : MatrixValuedFunction G R d := fun g => χ g • f g
def o1 (χ : G → R) : MatrixValuedFunction G R 1 := fun g => !![χ g]
end G
section K
variable {K R : Type} [Field K] [CommRing R] (p : ℕ) (H : Subgroup (GK K)) {d d' : ℕ}
def IsOpenGaloisSubgroup₂ : Prop := IsOpen (H : Set (GK K))
def PlaceOrbitQuotient := Quot fun s s' : ClosureValuationSubring K => ∃ g ∈ H, act g s = s'
def dg (s : ClosureValuationSubring K) : ℕ := sInf {n | ∃ g ∈ H, Fr p g s n}
def fr (s : ClosureValuationSubring K) : GK K := epsilon fun g => g ∈ H ∧ Fr p g s (dg p H s)
def IsPlaceOff (Z : ValuationSubringSet K) (s : ClosureValuationSubring K) : Prop := s ≠ ⊤ ∧ below s ∉ Z
def InertiaGroupAt (s : ClosureValuationSubring K) : Subgroup (GK K) := Subgroup.closure {g | InertAt g s}
def ee (s : ClosureValuationSubring K) : ℕ := H.relIndex (InertiaGroupAt s)
def InertiaOff₂ (Z : ValuationSubringSet K) : Set (GK K) := {g | ∃ s, IsPlaceOff Z s ∧ InertAt g s}
def WildInertiaOver (Z : ValuationSubringSet K) : Set (GK K) := {g | (∃ s : ClosureValuationSubring K, s ≠ ⊤ ∧ below s ∈ Z ∧ InertAt g s) ∧ ∀ N : OpenNormalSubgroup (GK K), ∃ n, g ^ p ^ n ∈ N}
def IsOpenKernelRepresentation (J : Set (GK K)) (f : MatrixValuedFunction (GK K) R d) : Prop := IsMultiplicativeOn₄ H f ∧ IsOpen {g | g ∈ H ∧ f g = 1} ∧ ∀ g ∈ H, g ∈ J → f g = 1
def IsLFunctionQuotient (Z : ValuationSubringSet K) (κ : GK K → R[X]) (P Q : R[X]) : Prop := Q.coeff 0 = 1 ∧ ∀ n, X ^ n ∣
  P * (∏ᶠ (o : PlaceOrbitQuotient H) (_ : IsPlaceOff Z o.out ∧ dg p H o.out < n), expand R (dg p H o.out) (κ (fr p H o.out)⁻¹)) - Q
def HasLFunctionTopTerm (Z : ValuationSubringSet K) (κ : GK K → R[X]) (n : ℤ) (t : R) : Prop := ∃ P Q, IsLFunctionQuotient p H Z κ P Q ∧ IsUnit P.leadingCoeff ∧ IsUnit Q.leadingCoeff ∧
  n = P.natDegree - Q.natDegree ∧ P.leadingCoeff = t * Q.leadingCoeff
def IsInvariantDivisorOff (S : ValuationSubringSet K) (c : ClosureValuationSubring K → ℤ) : Prop := (∀ g ∈ H, ∀ s, c (act g s) = c s) ∧ {o : PlaceOrbitQuotient H | c o.out ≠ 0}.Finite ∧ ∀ s, c s ≠ 0 → IsPlaceOff S s
def dv (W : MatrixValuedFunction (GK K) R d) (c : ClosureValuationSubring K → ℤ) : R := ∏ᶠ o : PlaceOrbitQuotient H, (W (fr p H o.out ^ (-c o.out))).det
def TopTermTwistingFormula (Z : ValuationSubringSet K) (σ : MatrixValuedFunction (GK K) R d) (W : MatrixValuedFunction (GK K) R d') (c : ClosureValuationSubring K → ℤ) : Prop := ∃ n t, HasLFunctionTopTerm p H Z (k1 σ) n t ∧ HasLFunctionTopTerm p H Z (k2 σ W) (d' * n) (t ^ d' * dv p H W c)
def sn (Z : ValuationSubringSet K) (y : GK K → R) (n : ℕ) : R := ∑ᶠ (o : PlaceOrbitQuotient H) (_ : IsPlaceOff Z o.out ∧ dg p H o.out ∣ n), dg p H o.out * y ((fr p H o.out)⁻¹ ^ (n / dg p H o.out))
variable {l : ℕ} [Fact l.Prime]
def IsEllAdicRepUnramifiedOff (Z : ValuationSubringSet K) (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) : Prop := IsMultiplicativeOn₄ H f ∧ ContinuousOn f H ∧ (∃ E : IntermediateField ℚ_[l] (PadicAlgClosure₃ l), FiniteDimensional ℚ_[l] E ∧ ∀ g ∈ H, ∀ i j, f g i j ∈ E) ∧
  ∀ g ∈ H, g ∈ InertiaOff₂ Z → f g = 1
def du (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d := fun g => (f g⁻¹).transpose
def IsInertiaInvariantRoots (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (s : ClosureValuationSubring K) (Y : Multiset (PadicAlgClosure₃ l)) : Prop := ∃ (k : ℕ) (b : Matrix (Fin d) (Fin k) (PadicAlgClosure₃ l)) (A : Matrix (Fin k) (Fin k) (PadicAlgClosure₃ l)),
  Function.Injective b.mulVec ∧ (∀ v, v ∈ Set.range b.mulVec ↔ ∀ g ∈ H, InertAt g s → (f g).mulVec v = v) ∧ f (fr p H s)⁻¹ * b = b * A ∧ Y = A.charpoly.roots
def pp (B : Multiset (PadicAlgClosure₃ l)) : (PadicAlgClosure₃ l)[X] := (B.map fun b => 1 - C b * X).prod
def lc (Z : ValuationSubringSet K) (Y : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l)) : (PadicAlgClosure₃ l)[X] := ∏ᶠ (o : PlaceOrbitQuotient H) (_ : o.out ≠ ⊤ ∧ below o.out ∈ Z), expand _ (dg p H o.out) (pp (Y o.out))
def TraceSumsEqPowerSumDifference (Z : ValuationSubringSet K) (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) (B B' : Multiset (PadicAlgClosure₃ l)) : Prop := (∀ b ∈ B + B', ‖b‖ = 1) ∧ ∀ n, 1 ≤ n → sn p H Z (fun g => (f g).trace) n = psm B' n - psm B n
end K
def Rec : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (pi : B.HPlace ka K → Kˣ) (M : Finset (B.HPlace ka K)) (et : GK K →* (PadicAlgClosure₃ l)ˣ), (∀ V, B.IsUnif V (pi V : K)) → IsOpen (et.ker : Set (GK K)) →
  (∀ s : ClosureValuationSubring K, s ≠ ⊤ → (∀ x ∈ M, below s ≠ x.1) → ∀ i, InertAt i s → et i = 1) → ∃ f ch, FunctionFieldLFunctionRoots₂.PrD f ch ∧ f.support ⊆ M ∧ FunctionFieldLFunctionRoots.GalOf pi f.support ch et
def LFunctionRationality : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) Z d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d), IsOpenGaloisSubgroup₂ H → Z.Finite → (∃ V ∈ Z, V ≠ ⊤) → IsEllAdicRepUnramifiedOff H Z f → ∃ B B', TraceSumsEqPowerSumDifference p H Z f B B' ∧
  ((∀ v, (∀ g ∈ barPart p H, Matrix.vecMul v (f g) = v) → v = 0) → B' = 0 ∧ ∀ R (Y : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l)), R ⊆ Z → (∃ V ∈ Z \ R, V ≠ ⊤) → (∀ s ≠ ⊤, IsInertiaInvariantRoots p H f s (Y s)) → lc p H R Y ∣ pp B)
def LFunctionDuality : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) Z d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) B B' Bv Bv' (Y Yv : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l)), IsOpenGaloisSubgroup₂ H → Z.Finite → IsEllAdicRepUnramifiedOff H Z f → TraceSumsEqPowerSumDifference p H Z f B B' → TraceSumsEqPowerSumDifference p H Z (du f) Bv Bv' →
  (∀ s ≠ ⊤, IsInertiaInvariantRoots p H f s (Y s) ∧ IsInertiaInvariantRoots p H (du f) s (Yv s)) → pp B * pp (Bv'.map ((p : PadicAlgClosure₃ l) / ·)) * lc p H Z (fun s => (Yv s).map ((p : PadicAlgClosure₃ l) ^ dg p H s / ·)) =
    pp (Bv.map ((p : PadicAlgClosure₃ l) / ·)) * pp B' * lc p H Z Y
def DualityForAllSystems : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K) (R R' : Sys C l S), IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → R'.c = R.c →
  (∀ n, ∀ z ∈ RationalChartPoints C S n, R'.ev n z = (R.ev n z).map (·⁻¹)) → (∀ s : ClosureValuationSubring K, s ≠ ⊤ → below s ∈ S → ∀ v, (∀ g : ConstantExtensionFixingSubgroup C R.c, InertAt g.1 s → (R.ρ g).val.mulVec v = v) → v = 0) →
  ∃ B : Multiset (PadicAlgClosure₃ l), 0 ∉ B ∧ ∀ n, 1 ≤ n → R.c ∣ n → ∑ᶠ z ∈ RationalChartPoints C S n, R.tr n z = -psm B (n / R.c) ∧
    ∑ᶠ z ∈ RationalChartPoints C S n, R'.tr n z = -psm (B.map ((((C.p ^ C.f) ^ R.c : ℕ) : PadicAlgClosure₃ l) / ·)) (n / R.c)
def ArtinSchreierExistence := All fun l _ ka K _ _ _ C _ S _ _ => ∀ (T : Finset (P ka K)) m₀, (∀ x ∈ T, x.1 ∉ S) → ∃ m, m₀ ≤ m ∧ ∃ ch D, IsArtinSchreierCharacter l ka C S m ch D ∧ ∀ x ∈ T, D x = 0
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
