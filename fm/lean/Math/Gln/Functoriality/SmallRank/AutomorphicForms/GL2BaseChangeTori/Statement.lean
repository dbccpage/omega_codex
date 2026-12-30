import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
section gen
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev SquareMatrix₅ (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev AdelicRowColumn (K : Type) [Field K] [NumberField K] (n : ℕ) := AdelicRowVector K (Fin n ⊕ Fin n)
def AdelicCentraliser (γ : SquareMatrix₅ K n) : Subgroup (G K n) where
  carrier := {x | Commute (adelicMatrixHom₂ x) (γ.map (φK K))}
  mul_mem' {a b} h h' := by simp only [Set.mem_setOf_eq, map_mul] at *; exact h.mul_left h'
  one_mem' := by simp only [Set.mem_setOf_eq, map_one]; exact Commute.one_left _
  inv_mem' {a} h := by
    have e : adelicMatrixHom₂ a⁻¹ = ((jG a)⁻¹).val := by rw [← map_inv]; rfl
    simp only [Set.mem_setOf_eq, e] at *; exact Commute.units_inv_left (u := jG a) h
abbrev RationalCentraliser (γ : SquareMatrix₅ K n) := {a : GL (Fin n) K // Commute a.val γ}
def TorusSum (C : UnitaryIdeleCharacterPair K) (γ : SquareMatrix₅ K n) (ν : Measure (AdelicCentraliser γ)) (v₀ w₀ : Fin n → K) (Ψ : AdelicRowColumn K n → ℂ) : ℂ := ∑' a : RationalCentraliser γ,
  rv1 C.χ₁ a.1.val.det * ∫ t, Ψ (Sum.elim (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀)) * C.mu t.1 ∂ν
def RowColumnPairFourier (c : K) (Ψ : AdelicRowColumn K n → ℂ) (p : AdelicRowColumn K n) : ℂ :=
  ∫ q, Ψ q * χK K (φK K c * (p ∘ .inl ⬝ᵥ q ∘ .inr + q ∘ .inl ⬝ᵥ p ∘ .inr)) ∂μV K _
def gL (v : Pl K) (γ : SquareMatrix₅ K n) : SquareMatrix₅ (Fv K v) n := γ.map (algebraMap K (Fv K v))
def IsTorusUnitEquivariant (v : Pl K) (η : (Fv K v)ˣ →* ℂˣ) (γ : SquareMatrix₅ K n) (Ψ : AdelicRowColumn K n → ℂ) : Prop := ∀ t : GLv (Fin n) v, Commute t.val (gL v γ) →
  (∀ z ∈ t.val.charpoly.roots, ‖z‖ = 1) → ∀ x y : AdelicRowVector K (Fin n),
    Ψ (Sum.elim (x ᵥ* adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)) y) = η (GeneralLinearGroup.det t) * Ψ (Sum.elim x y) ∧
    Ψ (Sum.elim x (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t) *ᵥ y)) = η (GeneralLinearGroup.det t) * Ψ (Sum.elim x y)
def TorusVoronoiFormula (C : UnitaryIdeleCharacterPair K) (S : Finset (Pl K)) (γ : SquareMatrix₅ K n) : Prop := ∀ (η : ∀ v : Pl K, (Fv K v)ˣ →* ℂˣ) v₀ w₀ (ν : Measure (AdelicCentraliser γ)) Ψ (c : K),
  Reg (mk γ v₀ w₀) → ν.IsHaarMeasure → IsAdelicSchwartzBruhat Ψ → (∀ v ∈ S, Ram (η v) ∧ IsTorusUnitEquivariant v (η v) γ Ψ) → c ≠ 0 →
  TorusSum C γ ν v₀ w₀ Ψ = TorusSum C γ ν v₀ w₀ (RowColumnPairFourier c Ψ)
def slc (Φ : X (AdeleRingProduct K) n → ℂ) (γ : SquareMatrix₅ K n) (x : G K n) (p : AdelicRowColumn K n) : ℂ :=
  Φ (act (jG x) (mk (γ.map (φK K)) (p ∘ .inl) (p ∘ .inr)))
def ForAllNumberFieldsAndRanks (P : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Prop) : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), P K n
end gen
def GeometricSumAbsolutelyConvergent : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (μ : Measure (G K n)) (Φ : X (AdeleRingProduct K) n → ℂ), μ.IsHaarMeasure → IsAdelicSchwartzBruhat Φ →
  (∀ p : X K n, Reg p → Integrable (fun x => Φ (act (jG x) (toA p))) μ) ∧
  Summable fun o : Orb K n => ∫ x, ‖Φ (act (jG x) (toA o.out.1))‖ ∂μ
def GeometricReductionExtension : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (C : UnitaryIdeleCharacterPair K) (T : Top K n) (μ : Measure (G K n)), 0 < n →
  μ.IsHaarMeasure → ∃ Φ, IsAdelicSchwartzBruhat Φ ∧ IsRed C μ T.S' T.f Φ ∧ SR C μ (Red C μ T.f) = OrbitDeterminantSum C μ (thS T.S') Φ ∧
    SR C μ (VectorPairFourier (Red C μ T.f)) = OrbitDeterminantSum C μ (thS T.S') (RowColumnFourierTransform 1 Φ)
def SchwartzClosure : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
  (∀ (Φ : AdelicRowVector K ι → ℂ) (g : GA K ι), IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat fun x => Φ (x ᵥ* adelicMatrixHom₂ g)) ∧
  (∀ (Φ : AdelicRowVector K ι → ℂ) (e : κ ≃ ι), IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat fun x : AdelicRowVector K κ => Φ (x ∘ e.symm)) ∧
  (∀ (Φ : AdelicRowVector K (ι ⊕ κ) → ℂ), IsAdelicSchwartzBruhat Φ → (∀ y, IsAdelicSchwartzBruhat fun x => Φ (Sum.elim x y)) ∧
    IsAdelicSchwartzBruhat fun p : AdelicRowVector K (ι ⊕ κ) => RankinSelbergTheory.FT (fun x => Φ (Sum.elim x (p ∘ .inr))) (p ∘ .inl)) ∧
  (∀ Φ : AdelicRowVector K ι → ℂ, IsAdelicSchwartzBruhat Φ → Continuous Φ ∧ RankinSelbergTheory.RapidDecayWithFourier Φ) ∧
  ∀ (S : Finset (AdelicSymplecticBasics.Pl K)) g (Φ : AdelicRowVector K ι → ℂ), (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v)) → Away S Φ → IsAdelicSchwartzBruhat (tn S g Φ)
def SchwartzSliceFourier : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (Φ : X (AdeleRingProduct K) n → ℂ) (γ : SquareMatrix₅ K n) (c : K), IsAdelicSchwartzBruhat Φ → c ≠ 0 → IsAdelicSchwartzBruhat (RowColumnFourierTransform c Φ) ∧
  ∀ x, IsAdelicSchwartzBruhat (slc Φ γ x) ∧ IsAdelicSchwartzBruhat (RowColumnPairFourier c (slc Φ γ x)) ∧ slc (RowColumnFourierTransform c Φ) γ x = RowColumnPairFourier c (slc Φ γ x)
def TorusSumAbsolutelyConvergent : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (γ : SquareMatrix₅ K n) v₀ w₀ (ν : Measure (AdelicCentraliser γ)) (Ψ : AdelicRowColumn K n → ℂ), γ.charpoly.Separable →
  Reg (mk γ v₀ w₀) → ν.IsHaarMeasure → IsAdelicSchwartzBruhat Ψ →
  (∀ a : RationalCentraliser γ, Integrable (fun t : AdelicCentraliser γ => Ψ (Sum.elim (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀))) ν) ∧
  Summable fun a : RationalCentraliser γ => ∫ t : AdelicCentraliser γ, ‖Ψ (Sum.elim (rv (v₀ ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w₀))‖ ∂ν
def OrbitUnfolding : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) (γ : SquareMatrix₅ K n) v₀ w₀ (μ : Measure (G K n)) (ν : Measure (AdelicCentraliser γ)) Φ,
  γ.charpoly.Separable → Reg (mk γ v₀ w₀) → μ.IsHaarMeasure → ν.IsHaarMeasure → IsAdelicSchwartzBruhat Φ →
  Integrable (fun x => C.mu x * TorusSum C γ ν v₀ w₀ (slc Φ γ x)) (SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ) ∧
  ∑' o : {o : Orb K n // (mt o.out.1).charpoly = γ.charpoly}, Psi C μ Φ o.1.out.1 =
    rv1 C.χ₁ (D1 (mk γ v₀ w₀)) * rv1 C.χ₂ (D2 (mk γ v₀ w₀)) *
      ∫ x, C.mu x * TorusSum C γ ν v₀ w₀ (slc Φ γ x) ∂SimpleTraceFormula.qm (AdelicCentraliser γ).subtype ν μ
def HVa : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) (S : Finset (AdelicSymplecticBasics.Pl K)), S.Nonempty →
  (∀ γ : SquareMatrix₅ K n, γ.charpoly.Separable → (∀ v ∈ S, SplSep (gL v γ)) → TorusVoronoiFormula C S γ) → VoronoiFormula C S n
def VTc : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) S (γ : SquareMatrix₅ K n) (x : GL (Fin n) K), TorusVoronoiFormula C S γ → TorusVoronoiFormula C S ((x⁻¹).val * γ * x.val)
def VTp : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b : ℕ) (C : UnitaryIdeleCharacterPair K) S (γ : SquareMatrix₅ K a) (δ : SquareMatrix₅ K b),
  (γ.charpoly * δ.charpoly).Separable → (∀ v ∈ S, SplSep (gL v γ) ∧ SplSep (gL v δ)) → TorusVoronoiFormula C S γ → TorusVoronoiFormula C S δ →
  TorusVoronoiFormula C S (reindex finSumFinEquiv finSumFinEquiv (fromBlocks γ 0 0 δ))
def VTi : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) S, (∀ m ≤ n, ∀ γ : SquareMatrix₅ K m, Irreducible γ.charpoly → (∀ v ∈ S, SplSep (gL v γ)) →
  TorusVoronoiFormula C S γ) → ∀ γ : SquareMatrix₅ K n, γ.charpoly.Separable → (∀ v ∈ S, SplSep (gL v γ)) → TorusVoronoiFormula C S γ
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ}
abbrev nP (h : k ≤ L) (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl L) : (Fv L w)ˣ →* (Fv k v)ˣ := LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV L w) h
structure Fr (h : k ≤ L) (θ : L) (γ : SquareMatrix₅ k n) where
  R : AdelicRowVector k (Fin n) ≃ₜ+ AdeleRingProduct L
  Cc : AdelicRowVector k (Fin n) ≃ₜ+ AdeleRingProduct L
  τ : IdeleGroup₃ L ≃ₜ* AdelicCentraliser γ
  v₀ : Fin n → k
  w₀ : Fin n → k
  reg : Reg (mk γ v₀ w₀)
  R1 : R (rv v₀) = 1
  C1 : Cc (rv w₀) = 1
  Rτ : ∀ x t, R (x ᵥ* adelicMatrixHom₂ (τ t).1) = R x * ideleToAdele t
  Cτ : ∀ y t, Cc (adelicMatrixHom₂ (τ t).1 *ᵥ y) = Cc y * ideleToAdele t
  Rγ : ∀ x, R (x ᵥ* γ.map (φK k)) = R x * φK L θ
  RowColumnMapSmul : ∀ (c : k) x, R (φK k c • x) = φK L (incl h c) * R x ∧ Cc (φK k c • x) = φK L (incl h c) * Cc x
  pair : ∀ x y, χK k (x ⬝ᵥ y) = χK L (R x * Cc y)
  mp : MeasurePreserving (fun p : AdelicRowColumn k n => (![R (p ∘ .inl), Cc (p ∘ .inr)] : V2 L)) (μV k _) (μV L _)
  det : ∀ t, adelicDet (τ t).1 = (letI := (incl h).toAlgebra; nmI k t)
  rat : ∃ e : Lˣ ≃ RationalCentraliser γ, ∀ a, rationalToAdelicGL₄ k _ (e a).1 = (τ (principalIdele₂ L a)).1
  sch : ∀ Φ : V2 L → ℂ, IsAdelicSchwartzBruhat Φ ↔ IsAdelicSchwartzBruhat fun p : AdelicRowColumn k n => Φ ![R (p ∘ .inl), Cc (p ∘ .inr)]
  RI : ArchimedeanRowVector k (Fin n) ≃L[ℝ] ArchimedeanCompletionProduct L
  CI : ArchimedeanRowVector k (Fin n) ≃L[ℝ] ArchimedeanCompletionProduct L
  inf : ∀ x, (R x).1 = RI (RankinSelbergTheory.inf x) ∧ (Cc x).1 = CI (RankinSelbergTheory.inf x)
  loc : ∀ v x y, cv v x = cv v y ↔ ∀ w ∈ ov h v, ev w (R x).2 = ev w (R y).2
  locC : ∀ v x y, cv v x = cv v y ↔ ∀ w ∈ ov h v, ev w (Cc x).2 = ev w (Cc y).2
  int : ∀ᶠ v in cofinite, ∀ x, (‖cv v x‖ ≤ 1 ↔ ∀ w ∈ ov h v, ‖ev w (R x).2‖ ≤ 1) ∧ (‖cv v x‖ ≤ 1 ↔ ∀ w ∈ ov h v, ‖ev w (Cc x).2‖ ≤ 1)
  τv : ∀ v, ∀ w ∈ ov h v, ∀ u, ∃ t, (τ (localIdeleEmbedding₂ w u)).1 = finitePlaceEmbeddingGL v t ∧ GeneralLinearGroup.det t = nP h v w u
  spl : ∀ v, SplSep (gL v γ) ↔ SplitIn h v
  existsLocalDiagonalisation : ∀ v (e : Fin n ≃ ov h v) (θ' : Lˣ), (θ' : L) = θ → ∃ (y : GLv (Fin n) v) (ρ : Fin n → (Fv k v)ˣ), ∀ a : IdeleGroup₃ L,
    act y (mk (gL v γ) (cv v (R.symm (ideleToAdele a))) (cv v (rv w₀))) =
      mk (diagonal fun i => (nP h v (e i) (Units.map (algebraMap L (Fv L (e i).1)).toMonoidHom θ')).val)
        (fun i => (nP h v (e i) (Units.map (ev (e i).1).toMonoidHom a.2) * ρ i).val) 1
def Fr.pull {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n} (F : Fr h θ γ) (Ψ : AdelicRowColumn k n → ℂ) (p : V2 L) : ℂ :=
  Ψ (Sum.elim (F.R.symm (p 0)) (F.Cc.symm (p 1)))
end fr
def FrEx : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L) (n : ℕ) (θ : L) (γ : SquareMatrix₅ k n), k.relfinrank L = n →
  Irreducible γ.charpoly → γ.charpoly.eval₂ (incl h) θ = 0 → Nonempty (Fr h θ γ)
def TorusSumEqVoronoiSum : Prop := ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L) (n : ℕ) (θ : L) (γ : SquareMatrix₅ k n) (F : Fr h θ γ) (C : UnitaryIdeleCharacterPair k) C'
  (m : Measure (IdeleGroup₃ L)) (Ψ : AdelicRowColumn k n → ℂ), IsNormPullbackCharacters h C C' → TorusSum C γ (m.map F.τ) F.v₀ F.w₀ Ψ = ∑' a : Lˣ, VoronoiWhittakerFunction C' m (F.pull Ψ) (principalIdele₂ L a) ∧
    F.pull (RowColumnPairFourier 1 Ψ) = swappedFourierTransform (F.pull Ψ)
def IrreducibleTorusStatement : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (C : UnitaryIdeleCharacterPair k) (S : Finset (AutomorphicTensorProduct.Pl k)) (n : ℕ) (γ : SquareMatrix₅ k n),
  Irreducible γ.charpoly → (∀ v ∈ S, SplSep (gL v γ)) →
  (∀ (L : Fld) [NumberField L] (h : k ≤ L), k.relfinrank L = n → (∀ v ∈ S, SplitIn h v) → VoronoiFormulaOfType h C S) → TorusVoronoiFormula C S γ
end CyclicBaseChange.E
