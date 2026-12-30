import Gln.Functoriality.Statements.Statements.CompletedLFunctions.Statement
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspidalRepresentationStatement
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV psi locR epsPsi)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC)
open AdmissibleField.In (atEm tenC IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsRepresentationOfModelCuspForm ExtendsToCompletion AutomorphicHypotheses AdmissibleModelClauses)
open WeilDeligneDictionary (ForAllNumberFieldModels ForAllExtensionModels)
open CompletedLFunctionResults (pol edge Growth Aux)
open AutomorphicRepresentation (Rep Fam)
open LocalCorrespondence (lf)
def LR (φ : RealParameter₃) (s : ℂ) : ℂ := ParameterLFactorInv (l := locR) φ s
def eR (c : ℝ) (φ : RealParameter₃) (s : ℂ) : ℂ := (φ.map fun a => Sum.elim
  (fun p : Bool × ℝ => I ^ p.1.toNat * chR p.1.toNat (a.2 + p.2 * I + s - 1 / 2) c)
  (fun p : ℕ+ × ℝ => I ^ ((p.1 : ℕ) + 1) * chR ((p.1 : ℕ) + 1) (2 * (a.2 + p.2 * I + s - 1 / 2)) c) a.1).prod
def LC (φ : ComplexParameter₄) (s : ℂ) : ℂ := (φ.map fun a => RankinSelbergTheory.iC a.1 (s + a.2)).prod
def eC (c : ℂ) (φ : ComplexParameter₄) (s : ℂ) : ℂ := (φ.map fun a => I ^ a.1.natAbs * chC a.1 (a.2 + s - 1 / 2) c).prod
def gam (X : Multiset ℂ) (s : ℂ) : ℂ := (X.map fun u => (Gammaℝ (s + u))⁻¹).prod
section
variable {k : Fld} [NumberField k]
def dualF (φ : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => dualP (φ.fin v), fun w => dualP (l := locR) (φ.re w), fun w => (φ.co w).map fun a => (-a.1, -a.2)⟩
def tenF (φ ψ : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => tenP (φ.fin v) (ψ.fin v), fun w => tenP (l := locR) (φ.re w) (ψ.re w), fun w => tenC (φ.co w) (ψ.co w)⟩
def familySum {ι : Type} [Fintype ι] (φ : ι → TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => ∑ i, (φ i).fin v, fun w => ∑ i, (φ i).re w, fun w => ∑ i, (φ i).co w⟩
def InfinitePlaceLFactor (φ : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) (s : ℂ) : ℂ :=
  if h : w.IsReal then LR (φ.re ⟨w, h⟩) s else LC (φ.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩) s
def eW (c : kˣ) (φ : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) (s : ℂ) : ℂ :=
  if h : w.IsReal then eR (w.embedding c).re (φ.re ⟨w, h⟩) s
  else eC (w.embedding c) (φ.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩) s
def LI (φ : TotallyRealAndCMFunctoriality.Fam k) (s : ℂ) : ℂ := ∏ w, InfinitePlaceLFactor φ w s
def eI (c : kˣ) (φ : TotallyRealAndCMFunctoriality.Fam k) (s : ℂ) : ℂ := ∏ w, eW c φ w s
def scaledAddChar (c : kˣ) (v : AdelicSymplecticBasics.Pl k) : AddChar (ptV k v).K Circle := (psi (ptV k v)).mulShift (AdelicSymplecticBasics.toV v c.val)
def LF (φ : TotallyRealAndCMFunctoriality.Fam k) (v : AdelicSymplecticBasics.Pl k) (s : ℂ) : ℂ := ParameterLFactorInv (φ.fin v) s
def eF (c : kˣ) (φ : TotallyRealAndCMFunctoriality.Fam k) (v : AdelicSymplecticBasics.Pl k) (s : ℂ) : ℂ := epsPsi (ptV k v) (scaledAddChar c v) (φ.fin v) s
def eG (c : kˣ) (φ : TotallyRealAndCMFunctoriality.Fam k) (s : ℂ) : ℂ := (∏ᶠ v, eF c φ v s) * eI c φ s
def EuI (x : ℝ) (φ : TotallyRealAndCMFunctoriality.Fam k) (Q f : ℂ → ℂ) : Prop := ∀ s : ℂ, x < s.re →
  ∃ y, HasProd (fun v => (LF φ v s)⁻¹) y ∧ f s = Q s * y
def IsEntireFinitePart (φ : TotallyRealAndCMFunctoriality.Fam k) (T : Multiset ℝ) (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧
  EuI 1 φ (pol (T.map fun t => 1 + t * I)) f ∧ ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0
def HasFunctionalEquationWithPoles (φ : TotallyRealAndCMFunctoriality.Fam k) (T : Multiset ℝ) : Prop := ∃ (f f' : ℂ → ℂ) (a : ℂ) (B : ℝ), IsEntireFinitePart φ T f ∧ IsEntireFinitePart (dualF φ) (T.map (-·)) f' ∧
  a ≠ 0 ∧ 0 < B ∧ (∀ c, (∀ᶠ v in cofinite, eF c φ v = 1) ∧ ∀ s, eG c φ s = a * (B : ℂ) ^ s) ∧
  ∀ s, pol (T.map fun t => t * I) s * f s * LI (dualF φ) (1 - s) =
    a * (B : ℂ) ^ s * (pol (T.map fun t => -(t * I)) (1 - s) * f' (1 - s)) * LI φ s
def HasBoundedInfiniteExponents (φ : TotallyRealAndCMFunctoriality.Fam k) (b : ℝ) : Prop := ∀ t, ∀ p ∈ atEm φ t, |p.2.re| < b
def IsTemperedAtEmbedding (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : Prop := ∀ p ∈ atEm φ t, p.2.re = 0
end
def AllK (P : ∀ (k : Fld) [NumberField k], Prop) : Prop := ∀ (k : Fld) [NumberField k], P k
def ForallUnitaryCuspPairs (P : ∀ (k : Fld) [NumberField k] (n m : ℕ), Cusp k (Fin n) → Cusp k (Fin m) → TotallyRealAndCMFunctoriality.Fam k → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] (n m : ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)), 0 < n → 0 < m → π.Unitary → π'.Unitary →
    P k n m π π' (tenF (famC π) (famC π'))
def Decay : Prop := ∀ (x y : ℝ) (N : ℕ), ∃ C : ℝ, ∀ s : ℂ, x ≤ s.re → s.re ≤ y → 1 ≤ |s.im| → ‖Gammaℝ s‖ * |s.im| ^ N ≤ C
def Glue : Prop := Decay → ∀ (X X' : Multiset ℂ) (F F' : ℂ → ℂ) (a : ℂ) (B : ℝ), X ≠ 0 → (∀ u ∈ X, -1 < u.re) → (∀ u ∈ X', -1 < u.re) →
  Differentiable ℂ F → Differentiable ℂ F' → RankinSelbergTheory.Poly F → a ≠ 0 → 0 < B → (∀ s : ℂ, 1 ≤ s.re → F s ≠ 0 ∧ F' s ≠ 0) →
  (∀ s, F s * gam X' (1 - s) = a * (B : ℂ) ^ s * F' (1 - s) * gam X s) →
  ∃ (r : Multiset ℂ) (E E' : ℂ → ℂ), (∀ z ∈ r, 0 < z.re ∧ z.re < 1 ∧ gam X z = 0 ∧ gam X' (1 - z) = 0) ∧
    Differentiable ℂ E ∧ Differentiable ℂ E' ∧ Growth E 0 ∧ Growth E' 0 ∧ (∀ s, E s * gam X s = pol r s * F s) ∧
    (∀ s, E' s * gam X' s = pol r (1 - s) * F' s) ∧ (∀ s, E s = a * (B : ℂ) ^ s * E' (1 - s)) ∧
    ∀ s : ℂ, s.re ≤ 0 ∨ 1 ≤ s.re → E s ≠ 0
def InfiniteLFactorGammaRealProduct : Prop := AllK fun k _ => ∀ (φ : TotallyRealAndCMFunctoriality.Fam k) (b : ℝ), (HasBoundedInfiniteExponents φ b → HasBoundedInfiniteExponents (dualF φ) b ∧ (∀ z, LI φ z = 0 → z.re < b) ∧
    (∃ X, (∀ s, LI φ s = gam X s) ∧ (∀ u ∈ X, -b < u.re) ∧ ((∃ t, atEm φ t ≠ 0) → X ≠ 0)) ∧
    ∀ ψ, (∀ b', HasBoundedInfiniteExponents ψ b' → HasBoundedInfiniteExponents (tenF φ ψ) (b + b')) ∧
      (HasBoundedInfiniteExponents ψ b → (∀ t, IsTemperedAtEmbedding φ t ∨ IsTemperedAtEmbedding ψ t) → HasBoundedInfiniteExponents (tenF φ ψ) b)) ∧
  (∀ (ι : Type) [Fintype ι] (ψ : ι → TotallyRealAndCMFunctoriality.Fam k), (∀ i, HasBoundedInfiniteExponents (ψ i) b) → HasBoundedInfiniteExponents (familySum ψ) b) ∧ Differentiable ℂ (LI φ) ∧ LI φ ≠ 0 ∧
  ∀ n (π : Cusp k (Fin n)), 0 < n → π.Unitary → HasBoundedInfiniteExponents (famC π) (1 / 2) ∧ (n = 1 → ∀ t, IsTemperedAtEmbedding (famC π) t)
def ArchimedeanGammaFactorExact : Prop := ForallUnitaryCuspPairs fun k _ n m π π' χ => ∃ e u l z e' u' l' z', RankinSelbergTheory.Ind π e u l z ∧ RankinSelbergTheory.Ind π' e' u' l' z' ∧
  BaseChangeAndInduction.MeromorphicEq (TotallyRealFunctoriality.gP e u l z e' u' l' z') fun s => eI 1 χ s * LI χ s / LI (dualF χ) (1 - s)
def StandardFunctionalEquation : Prop := SupercuspidalCorrespondenceExists → ArchimedeanGammaFactorExact → InfiniteLFactorGammaRealProduct → ForallUnitaryCuspPairs fun k _ n m π π' χ => (∀ᶠ v in cofinite, eF 1 χ v = 1) ∧
  ∀ (x : ℝ) (Q Q' f f' : ℂ → ℂ), Differentiable ℂ Q → Differentiable ℂ Q' → Differentiable ℂ f → Differentiable ℂ f' →
    EuI x χ Q f → EuI x (dualF χ) Q' f' →
    ∀ s, f s * Q' (1 - s) * LI (dualF χ) (1 - s) = eG 1 χ s * (f' (1 - s) * Q s) * LI χ s
def Eul : Prop := SupercuspidalCorrespondenceExists → ForallUnitaryCuspPairs fun k _ n m π π' χ => ((∀ t, ¬ RankinSelbergTheory.Du π π' t) → ∃ f, IsEntireFinitePart χ 0 f) ∧
  ∀ t, RankinSelbergTheory.Du π π' t → ∃ f, IsEntireFinitePart χ {t} f
def DuD : Prop := SupercuspidalCorrespondenceExists → AllK fun k _ => (∀ φ ψ : TotallyRealAndCMFunctoriality.Fam k, dualF (tenF φ ψ) = tenF (dualF φ) (dualF ψ) ∧ dualF (dualF φ) = φ) ∧
  (∀ n (π : Cusp k (Fin n)), famC π.dual = dualF (famC π) ∧ (π.Unitary → π.dual.Unitary)) ∧
  (∀ n m (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) t, 0 < n → (RankinSelbergTheory.Du π π' t ↔ RankinSelbergTheory.Du π.dual π'.dual (-t)) ∧
    (RankinSelbergTheory.Du π π' t → ∀ t', RankinSelbergTheory.Du π π' t' → t = t')) ∧
  ∃ o : Cusp k (Fin 1), o.Unitary ∧ (∀ φ, tenF φ (famC o) = φ) ∧ ∀ v, (o.loc v).Sph ∧ RamanujanSelberg.satR o v = {1}
def Shape : Prop := AllK fun k _ => ∀ φ : TotallyRealAndCMFunctoriality.Fam k, (∀ᶠ v in cofinite, eF 1 φ v = 1) →
  ∃ (a : ℂ) (B : ℝ), a ≠ 0 ∧ 0 < B ∧ ∀ s, eG 1 φ s = a * (B : ℂ) ^ s
def IndF : Prop := SupercuspidalCorrespondenceExists → ForallUnitaryCuspPairs fun k _ n m π π' χ => ∀ (c : kˣ) ω ω' v s, π.IsCC ω → π'.IsCC ω' →
  eF c χ v s = (ω.loc v (Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c) : ℂ) ^ m * (ω'.loc v (Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c) : ℂ) ^ n *
    (‖AdelicSymplecticBasics.toV v c.val‖ : ℂ) ^ ((n * m : ℂ) * (s - 1 / 2)) * eF 1 χ v s
def Indep : Prop := IndF → SupercuspidalCorrespondenceExists → ForallUnitaryCuspPairs fun k _ n m π π' χ => (∀ᶠ v in cofinite, eF 1 χ v = 1) →
  ∀ c, (∀ᶠ v in cofinite, eF c χ v = 1) ∧ eG c χ = eG 1 χ
def IndepC : Prop := ForallUnitaryCuspPairs fun k _ n m π π' χ => (∀ᶠ v in cofinite, eF 1 χ v = 1) →
  ∀ c, (∀ᶠ v in cofinite, eF c χ v = 1) ∧ eG c χ = eG 1 χ
def RankinSelbergPairFunctionalEquation : Prop := ForallUnitaryCuspPairs fun k _ n m π π' χ => ((∀ t, ¬ RankinSelbergTheory.Du π π' t) → HasFunctionalEquationWithPoles χ 0) ∧ ∀ t, RankinSelbergTheory.Du π π' t → HasFunctionalEquationWithPoles χ {t}
def RankinSelbergPairReduction : Prop := SupercuspidalCorrespondenceExists → ArchimedeanGammaFactorExact → InfiniteLFactorGammaRealProduct → StandardFunctionalEquation → Eul → DuD → Shape → IndepC → RankinSelbergPairFunctionalEquation
def FamilySumProperties : Prop := AllK fun k _ => ∀ (ι : Type) [Fintype ι] (φ : ι → TotallyRealAndCMFunctoriality.Fam k),
  (∀ T : ι → Multiset ℝ, (∀ i, HasFunctionalEquationWithPoles (φ i) (T i)) → HasFunctionalEquationWithPoles (familySum φ) (∑ i, T i)) ∧
  ∀ (ι' : Type) [Fintype ι'] (ψ : ι' → TotallyRealAndCMFunctoriality.Fam k), tenF (familySum φ) (familySum ψ) = familySum fun p : ι × ι' => tenF (φ p.1) (ψ p.2)
def IsobaricSumPairProperties : Prop := AllK fun k _ => ∀ r (m : Fin r → ℕ) (ρ : ∀ i, Cusp k (Fin (m i))) r' (m' : Fin r' → ℕ)
  (ρ' : ∀ i, Cusp k (Fin (m' i))), (∀ i, 0 < m i ∧ (ρ i).Unitary) → (∀ i, 0 < m' i ∧ (ρ' i).Unitary) →
  ∃ T, HasFunctionalEquationWithPoles (tenF (sumParameterFamily fun i => famC (ρ i)) (sumParameterFamily fun i => famC (ρ' i))) T ∧
    ∀ t, T.count t = {p : Fin r × Fin r' | RankinSelbergTheory.Du (ρ p.1) (ρ' p.2) t}.ncard
def IsobaricSumPairReduction : Prop := SupercuspidalCorrespondenceExists → DuD → RankinSelbergPairFunctionalEquation → FamilySumProperties → IsobaricSumPairProperties
end CompletedLFunctionTheory
