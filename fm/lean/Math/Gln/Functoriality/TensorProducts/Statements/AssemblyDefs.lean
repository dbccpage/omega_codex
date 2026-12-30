import Gln.Functoriality.TensorProducts.Statements.IntermediateStatements
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open CyclicBaseChange.C (CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI HasDeterminantExponent MatchI ExtendsToCompletion FamPar tw)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
section defs
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] {n : ℕ}
def Cons (N : ℕ) (ψ : TotallyRealAndCMFunctoriality.Fam k) : Prop := ∃ (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Cusp k (Fin (m i))) (V₀ V₁ : Submodule ℂ (Fa k (∑ i, m i))),
  N = ∑ i, m i ∧ (∀ i, 0 < m i) ∧ IsIrreducibleAdelicSubquotient V₀ V₁ ∧ (∀ f ∈ V₁, InIndI σ f) ∧ HasOff ∅ V₀ V₁ ψ
def shF (x : ℝ) (ψ : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => SymmetricPowerDeduction.Loc.shift x (ψ.fin v), fun w => (ψ.re w).map fun a => (a.1, a.2 + x), fun w => (ψ.co w).map fun a => (a.1, a.2 + x)⟩
def tensorFamily₄ (φ φ' : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k := ⟨fun v => SymmetricPowerDeduction.Loc.tenP (φ.fin v) (φ'.fin v),
  fun w => SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) (φ.re w) (φ'.re w), fun w => AdmissibleField.In.tenC (φ.co w) (φ'.co w)⟩
def pu (σ : K ≃+* L) (U : Submodule ℂ (Fa K n)) : Submodule ℂ (Fa L n) := U.map (LinearMap.funLeft ℂ ℂ (cjG σ.symm))
end defs
def InducingDataSpherical : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → ∀ (n n' r : ℕ) (m : Fin r → ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin n'))
  (σ : ∀ i, Cusp k (Fin (m i))) (u : AutomorphicTensorProduct.Pl k) V₀ V₁, 0 < n → 0 < n' → (∀ i, 0 < m i) → π.Unitary → π'.Unitary →
  (π.loc u).Sph → (π'.loc u).Sph → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI σ f) → HasOff {u} V₀ V₁ (tensorFamily₄ (famC π) (famC π')) →
  (∀ i, ((σ i).loc u).Sph) ∧ ∑ i, (σ i).par (ptV k u) = (tensorFamily₄ (famC π) (famC π')).fin u
def SphericalConstituentParameter : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → ∀ (k : Fld) [NumberField k] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, Cusp k (Fin (m i))) (u : AutomorphicTensorProduct.Pl k) V₀ V₁,
  (∀ i, 0 < m i ∧ ((σ i).loc u).Sph) → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI σ f) → HasSubquotientSatakeParameter V₀ V₁ u (∑ i, RamanujanSelberg.satR (σ i) u) →
  ∃ ρ : Rp (GLv (Fin (∑ i, m i)) u), ρ.Good ∧ IsSubquotientLocalComponent V₀ V₁ u ρ.π ∧ rec' (ptV k u) _ ρ = ∑ i, (σ i).par (ptV k u)
def TensorConstituentOfUnitary (k : Fld) [NumberField k] : Prop := ∀ (n n' : ℕ) (π : Cusp k (Fin n)) (π' : Cusp k (Fin n')), 2 ≤ n → 2 ≤ n' →
  π.Unitary → π'.Unitary → Cons (n * n') (tensorFamily₄ (famC π) (famC π'))
def AsCore : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → StandardModuleConverseTheorem → JacquetMapOnStandardModule → BlkEx → TensorDatumIsNice → ExactU → SphericalComponentReplacement → InducingDataSpherical → SphericalConstituentParameter →
  ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → CriticalStripHolomorphy k → TensorConstituentOfUnitary k
def TwistCompatibility : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → ∀ (k : Fld) [NumberField k], (∀ N (ψ : TotallyRealAndCMFunctoriality.Fam k) (x : ℝ), Cons N ψ → Cons N (shF x ψ)) ∧
  (∀ n (π : Cusp k (Fin n)), 0 < n → ∃ (x : ℝ) (π₀ : Cusp k (Fin n)), π₀.Unitary ∧ famC π = shF x (famC π₀)) ∧
  ∀ (φ φ' : TotallyRealAndCMFunctoriality.Fam k) x x', tensorFamily₄ (shF x φ) (shF x' φ') = shF (x + x') (tensorFamily₄ φ φ')
def TrRep : Prop := ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] (σ : K ≃+* L) (n : ℕ)
  (W V : Submodule ℂ (Fa K n)), IsRep W V → IsRep (pu σ W) (pu σ V)
def TrPar : Prop := WeilDeligneDictionary.ForAllNumberFieldModels fun k _ F _ _ σ => ∀ (N : ℕ) (W V : Submodule ℂ (Fa k N)) (ψ : TotallyRealAndCMFunctoriality.Fam k), HasOff ∅ W V ψ →
  (∀ v c, ExtendsToCompletion σ v c → ∃ ρ : Rp (GLv (Fin N) v), ρ.Good ∧ IsSubquotientLocalComponent (pu σ W) (pu σ V) v ρ.π ∧
    rec' (WeilDeligneDictionary.ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c ρ) = ψ.fin (plE σ v)) ∧
  ∃ re co, MatchI σ ψ re co ∧ ∀ w, StdAt (pu σ W) (pu σ V) w re co
def AsTop : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → TwistCompatibility → TrRep → TrPar → AutomorphicRepComparison.AllL fun rec k _ F _ _ σ => SolubleTowers.Admissible F → TensorConstituentOfUnitary k → AutomorphicRepresentation.TensorAll F rec
end FontaineMazurTheory
