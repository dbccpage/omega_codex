import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
section defs
variable (n : ℕ) {E : Type} [Field E] [NumberField E] (B : Type) [DivisionRing B] [Algebra E B]
structure Arch where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  φ : I → (E →+* ℂ)
  bij : Function.Bijective fun i => InfinitePlace.mk (φ i)
  ψ : I → (B →+* Matrix (Fin n) (Fin n) ℂ)
  scal : ∀ i a, ψ i (algebraMap E B a) = Matrix.scalar _ (φ i a)
attribute [instance] Arch.fin Arch.dec
variable {n B}
def Arch.of [IsCMField E] [StarRing B] [StarModule E B] (A : UnitaryTraceComparison.Arch n (E := E) B) : Arch n (E := E) B :=
  { I := A.I, φ := A.φ, bij := A.bij, ψ := A.ψ, scal := A.scal }
variable (E B) in
abbrev FiniteAdelicUnits₂ : Type := (Ad E ⊗[E] B)ˣ
variable (A : Arch n (E := E) B)
abbrev DivisionAlgebraAdelicUnits : Type := (A.I → GL (Fin n) ℂ) × FiniteAdelicUnits₂ E B
scoped instance (priority := high) mHB : MeasurableSpace (DivisionAlgebraAdelicUnits A) := borel _
scoped instance (priority := high) mBw (w : Pl E) : MeasurableSpace (LocalAlgebraAt B w)ˣ := borel _
def rationalUnits : Bˣ →* DivisionAlgebraAdelicUnits A := (MonoidHom.pi fun i => Units.map (A.ψ i).toMonoidHom).prod
  (Units.map (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B)).toRingHom.toMonoidHom)
def two : DivisionAlgebraAdelicUnits A := (fun _ => Matrix.GeneralLinearGroup.scalar _ (Units.mk0 2 two_ne_zero), 1)
def RationalUnitsLattice : Subgroup (DivisionAlgebraAdelicUnits A) := (rationalUnits A).range ⊔ Subgroup.zpowers (two A)
def prB (w : Pl E) : FiniteAdelicUnits₂ E B →* (LocalAlgebraAt B w)ˣ := Units.map (DefiniteUnitaryGroup.pr B w).toRingHom.toMonoidHom
def Arch.ix (w : CP E) : A.I := (A.bij.2 w.1).choose
def iI (g : A.I → GL (Fin n) ℂ) : ArchimedeanGL₄ E n := (1, fun w => if A.φ (A.ix w) = AutomorphicRepresentationsGL.coE w then g (A.ix w)
    else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g (A.ix w)))
def spl {w : Pl E} (ψ : Spl B n w) : (LocalAlgebraAt B w)ˣ →* GLv (Fin n) w := Units.map ψ.toRingEquiv.toRingHom.toMonoidHom
variable {A}
def IsLocalComponentSplit (σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)) {w : Pl E} (ψ : Spl B n w) (ρ : Rp (GLv (Fin n) w)) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] (DivisionAlgebraAdelicUnits A → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ x : FiniteAdelicUnits₂ E B, (∀ u, u ≠ w → prB u x = 1) →
    ∀ y, j (ρ.π (spl ψ (prB w x)) y) = SymplecticTransfer.rt ((1, x) : DivisionAlgebraAdelicUnits A) (j y)
def IsLocalComponentDivision (σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)) (w : Pl E) {d : ℕ} (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) : Prop :=
  IsOpen {g | r g = 1} ∧ WeilDeligneTheory.Irred r ∧ ∃ j : (Fin d → ℂ) →ₗ[ℂ] (DivisionAlgebraAdelicUnits A → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧
    ∀ x : FiniteAdelicUnits₂ E B, (∀ u, u ≠ w → prB u x = 1) → ∀ y, j (r (prB w x) *ᵥ y) = SymplecticTransfer.rt ((1, x) : DivisionAlgebraAdelicUnits A) (j y)
def IsJacquetLanglandsComponent (σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)) (w : Pl E) [FiniteDimensional E B] (π : Rp (GLv (Fin n) w)) : Prop :=
  AutomorphicRepresentationsGL.SC π ∧ ∃ (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ), IsLocalComponentDivision σ w r ∧ JLs (v := w) (fun g => (r g).trace) π
def Off (μ : Measure (DivisionAlgebraAdelicUnits A)) (D : Set (DivisionAlgebraAdelicUnits A)) (σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)) (Pi : Cusp E (Fin n)) : Prop :=
  (∀ (w : Pl E) (ψ : Spl B n w), ∃ ρ, IsLocalComponentSplit σ ψ ρ ∧ Pi.IsLoc w ρ) ∧ ∃ X : SymplecticTransfer.URep (A.I → GL (Fin n) ℂ),
    UnitaryTraceComparison.OccursIn X (fun g => ((g, 1) : DivisionAlgebraAdelicUnits A)) σ (fun f => eLpNorm f 2 (μ.restrict D)) ∧
    ∃ (μ₁ : Measure (AutomorphicRepresentationsGL.G1 E (Fin n))) (D₁ : Set (AutomorphicRepresentationsGL.G1 E (Fin n))), μ₁.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin n)) D₁ μ₁ ∧
      UnitaryTraceComparison.OccursIn X (fun g => ((iI A g, 1) : GA E (Fin n))) Pi.1 fun f => eLpNorm (AutomorphicRepresentationsGL.res1 f) 2 (μ₁.restrict D₁)
variable (A) in
structure Fr (S : Finset (Pl E)) where
  ψ : ∀ w ∉ S, Spl B n w
  e : DivisionAlgebraAdelicUnits A ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, (LocalAlgebraAt B w.1)ˣ
  inf : ∀ x, (e x).1.1 = iI A x.1
  fin : ∀ x w (h : w ∉ S), cp w (e x).1.2.1 = spl (ψ w h) (prB w x.2)
  ram : ∀ x (w : S), (e x).2 w = prB w.1 x.2
def IsSplA {K : Type} [Field K] [NumberField K] (S : Finset (Pl K))
    (e : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1) : Prop :=
  ∀ g, (e g).1.1 = g.1 ∧ (∀ w ∉ S, cp w (e g).1.2.1 = cp w g.2) ∧ ∀ w : S, (e g).2 w = cp w.1 g.2
end defs
def GlB (P : ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] (B : Type) [DivisionRing B] [Algebra E B]
    [FiniteDimensional E B], Arch n (E := E) B → Finset (Pl E) → Prop) : Prop :=
  ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (B : Type) [DivisionRing B] [Algebra E B]
    [FiniteDimensional E B] (A : Arch n (E := E) B) (S : Finset (Pl E)), 1 < n → Algebra.IsCentral E B →
    Module.finrank E B = n ^ 2 → (∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) → (∀ w ∉ S, Nonempty (Spl B n w)) →
    P n E B A S
def ArchimedeanDataExist₂ : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] (B : Type) [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B], Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → Nonempty (Arch n (E := E) B)
def DivisionIdeleGroupProperties : Prop := GlB fun n E _ _ B _ _ _ A S => Nonempty (Fr A S) ∧ LG (DivisionAlgebraAdelicUnits A) ∧ (∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ) ∧
  (∀ w : Pl E, IsModuleTopology (Fv E w) (LocalAlgebraAt B w)) ∧
  (∀ w : Pl E, Algebra.IsCentral (Fv E w) (LocalAlgebraAt B w) ∧ Module.finrank (Fv E w) (LocalAlgebraAt B w) = n ^ 2) ∧
  (∀ μ : Measure (DivisionAlgebraAdelicUnits A), μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ) ∧ (∀ w ∈ S, ∀ μ : Measure (LocalAlgebraAt B w)ˣ, μ.IsHaarMeasure → IsTwoSidedHaarMeasure μ) ∧
  Countable (RationalUnitsLattice A) ∧ (∀ Q, IsCompact Q → (Q ∩ RationalUnitsLattice A : Set (DivisionAlgebraAdelicUnits A)).Finite) ∧
  (∀ g, g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2) ∧
  (∃ D : Set (DivisionAlgebraAdelicUnits A), MeasurableSet D ∧ (∃ Q, IsCompact Q ∧ D ⊆ Q) ∧ ∀ μ, IsFundamentalDomain (RationalUnitsLattice A) D μ) ∧
  (∀ x y : FiniteAdelicUnits₂ E B, (∀ w, prB w x = prB w y) → x = y) ∧
  (DenseRange fun b : Bˣ => fun w : S => prB w.1 (rationalUnits A b).2) ∧
  ∀ (w : Pl E) (ψ ψ' : Spl B n w), ∃ g : GLv (Fin n) w, ∀ x, spl ψ' x = g * spl ψ x * g⁻¹
def Cmp (P : ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] (B : Type) [DivisionRing B] [Algebra E B]
    [FiniteDimensional E B] (A : Arch n (E := E) B) (S : Finset (Pl E)) [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)]
    (μ' : Measure (DivisionAlgebraAdelicUnits A)) [IsTwoSidedHaarMeasure μ'] (D' : Set (DivisionAlgebraAdelicUnits A)), IsFundamentalDomain (RationalUnitsLattice A) D' μ' → Fr A S → Prop) : Prop :=
  GlB fun n E _ _ B _ _ _ A S => ∀ [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] (μ' : Measure (DivisionAlgebraAdelicUnits A)) [IsTwoSidedHaarMeasure μ'] (D' : Set (DivisionAlgebraAdelicUnits A))
    (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (f : Fr A S), P n E B A S μ' D' hD' f
def Fr.j {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
    {A : Arch n (E := E) B} {S : Finset (Pl E)} (f : Fr A S) : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S →* DivisionAlgebraAdelicUnits A :=
  f.e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _)
def FiniteMultiplicityAwayFromS : Prop := Cmp fun n E _ _ _ _ _ _ _ S _ _ _ _ _ hD' f => ∀ X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S),
  (∃ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) = 1 ∧ X.ρ g ≠ 1) →
  FiniteDimensional ℂ (LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j)
def JacquetLanglandsGeometricSidesEqual : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ μ' _ D' _ fr =>
  ∀ (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1), IsSplA S e →
  ∀ (μ : Measure (GA E (Fin n))) (D : Set (GA E (Fin n))), IsFundamentalDomain (Gam E n (Real.log 2)) D μ →
  ∀ (m₀ : Measure (ArchimedeanGL₄ E n)) (m₁ : Measure (FiniteAdelicGLAwayFrom₂ n S)) (m : ∀ w : S, Measure (GLv (Fin n) w.1))
    (m' : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ), m₀.IsHaarMeasure → m₁.IsHaarMeasure → (∀ w, (m w).IsHaarMeasure) →
    (∀ w, (m' w).IsHaarMeasure) → μ.map e = (m₀.prod m₁).prod (Measure.pi m) →
    μ'.map fr.e = (m₀.prod m₁).prod (Measure.pi m') →
  ∀ (h : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (f : ∀ w : S, GLv (Fin n) w.1 → ℂ) (f' : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ),
    Continuous h → HasCompactSupport h → (∀ w, IsLocallyConstantCompactSupport₂ (f w) ∧ IsLocallyConstantCompactSupport₂ (f' w) ∧ AreMatchingFunctions (v := w.1) (m w) (m' w) (f w) (f' w)) →
    (∃ w, (∀ g, f w g ≠ 0 → Ell g) ∧ ∀ g, f' w g ≠ 0 → IsEllipticRegularDivision w.1 n g) →
    ∫ x in D, AutomorphicKernel (Gam E n (Real.log 2)) (fun g => h (e g).1 * ∏ w, f w ((e g).2 w)) x x ∂μ =
      ∫ x in D', AutomorphicKernel (RationalUnitsLattice A) (fun g => h (fr.e g).1 * ∏ w, f' w ((fr.e g).2 w)) x x ∂μ'
def SupercuspidalGlobalises : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) (S : Finset (Pl K))
  (ρ : ∀ v : Pl K, Rp (GLv (Fin n) v)), 0 < n → 0 < c → S.Nonempty → (∀ v ∈ S, AutomorphicRepresentationsGL.SC (ρ v)) →
  ∃ π : Cusp K (Fin n), Triv c π ∧ π.Unitary ∧ (∀ v ∈ S, DefiniteUnitaryGroup.IsUnramifiedTwist (π.loc v) (ρ v)) ∧ ∀ v ∉ S, (π.loc v).Sph
def GlobalJacquetLanglandsTransfer : Prop := GlB fun n E _ _ B _ _ _ A S => 2 ≤ S.card → ∀ (μ : Measure (DivisionAlgebraAdelicUnits A)) (D : Set (DivisionAlgebraAdelicUnits A)),
  μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (RationalUnitsLattice A) D μ →
  (∀ σ, SymplecticTransfer.CuspRep (RationalUnitsLattice A) ∅ μ D σ → (∃ w ∈ S, ∃ π, IsJacquetLanglandsComponent σ w π) → ∃ Pi : Cusp E (Fin n), Triv (Real.log 2) Pi ∧
    Off μ D σ Pi ∧ ∀ w ∈ S, ∀ π, IsJacquetLanglandsComponent σ w π → Pi.IsLoc w π) ∧
  (∀ Pi : Cusp E (Fin n), Triv (Real.log 2) Pi → (∀ w ∈ S, AutomorphicRepresentationsGL.SC (Pi.loc w)) → ∃ σ, SymplecticTransfer.CuspRep (RationalUnitsLattice A) ∅ μ D σ ∧
    Off μ D σ Pi ∧ ∀ w ∈ S, IsJacquetLanglandsComponent σ w (Pi.loc w)) ∧
  ∀ σ σ', SymplecticTransfer.CuspRep (RationalUnitsLattice A) ∅ μ D σ → SymplecticTransfer.CuspRep (RationalUnitsLattice A) ∅ μ D σ' → (∀ w ∈ S, ∃ π, IsJacquetLanglandsComponent σ w π) →
    (∃ w ∈ S, ∃ π, IsJacquetLanglandsComponent σ' w π) →
    (∀ᶠ w : Pl E in cofinite, ∃ (ψ : Spl B n w) (ρ : Rp (GLv (Fin n) w)), IsLocalComponentSplit σ ψ ρ ∧ IsLocalComponentSplit σ' ψ ρ) → σ = σ'
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
section loc
variable {F : Type} [Field F] [NumberField F]
def nm (v : Pl F) {D : Type} [Ring D] [Algebra (Fv F v) D] (x : D) : ℝ := ‖Algebra.norm (Fv F v) x‖
def PrincipalUnitSet (v : Pl F) {D : Type} [Ring D] [Algebra (Fv F v) D] (m : ℕ) : Set D :=
  {x | nm v (x - 1) ≤ (SymplecticTransfer.qv v ^ m)⁻¹}
def FT {D : Type} [Ring D] [MeasurableSpace D] (ψ : AddChar D ℂ) (μ : Measure D) (Φ : D → ℂ) (y : D) : ℂ :=
  ∫ x, Φ x * ψ (x * y) ∂μ
def auxiliaryTransform (v : Pl F) {D : Type} [Ring D] [Algebra (Fv F v) D] [MeasurableSpace D] (ψ : AddChar D ℂ) (μ : Measure D)
    (m : ℕ) (k : ℤ) (x : Dˣ) : ℂ :=
  if nm v (x : D) = SymplecticTransfer.qv v ^ k then FT ψ μ ((PrincipalUnitSet v m).indicator 1) ((x⁻¹ : Dˣ) : D) else 0
def shellCoefficient (v : Pl F) {D : Type} [Ring D] [Algebra (Fv F v) D] [MeasurableSpace D] [MeasurableSpace Dˣ]
    (ψ : AddChar D ℂ) (μ : Measure D) (ν : Measure Dˣ) {d : ℕ} (r : Dˣ →* Mat d ℂ) (m : ℕ) (k : ℤ) : Mat d ℂ :=
  fun i j => ∫ x, auxiliaryTransform v ψ μ m k x * r x i j ∂ν
def GoodPsi {D : Type} [Ring D] [TopologicalSpace D] (ψ : AddChar D ℂ) : Prop :=
  Continuous ψ ∧ (∀ x y, ψ (x * y) = ψ (y * x)) ∧ ∀ y : D, y ≠ 0 → ∃ x, ψ (x * y) ≠ 1
end loc
def LocalGaussShells : Prop := ForAllLocalDivisionAlgebras fun F _ _ v n D _ _ _ _ _ =>
  ∀ [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Dˣ] [BorelSpace Dˣ] (ψ : AddChar D ℂ) (μ : Measure D)
    (ν : Measure Dˣ), GoodPsi ψ → μ.IsAddHaarMeasure → ν.IsHaarMeasure →
  ∃ (e : ℕ) (c : ℤ), 0 < e ∧ ∀ (d : ℕ) (r : Dˣ →* Mat d ℂ) (m : ℕ), IsIrreducibleSmoothDivisionRep r → 1 ≤ m →
    (∀ g : Dˣ, (g : D) ∈ PrincipalUnitSet v m → r g = 1) → (2 ≤ m → ∃ g : Dˣ, (g : D) ∈ PrincipalUnitSet v (m - 1) ∧ r g ≠ 1) →
    (∀ k (g x : Dˣ), auxiliaryTransform v ψ μ m k (g * x * g⁻¹) = auxiliaryTransform v ψ μ m k x) ∧ (∀ k, ∃ b : ℂ, shellCoefficient v ψ μ ν r m k = b • (1 : Mat d ℂ)) ∧ (∀ k, shellCoefficient v ψ μ ν r m k ≠ 0 → -((e * m : ℕ) : ℤ) - c ≤ k) ∧
    (∀ k, shellCoefficient v ψ μ ν r m k ≠ 0 → ∃ k', k' ≤ -((e * (m - 1) : ℕ) : ℤ) + c ∧ shellCoefficient v ψ μ ν r m k' ≠ 0)
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)}
scoped instance (priority := high) measurableSpace_localAlgebra (w : Pl E) : MeasurableSpace (LocalAlgebraAt B w) := borel _
def jS (f : Fr A S) : (∀ w : S, (LocalAlgebraAt B w.1)ˣ) →* DivisionAlgebraAdelicUnits A :=
  f.e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _)
def LocalConvolutionAction [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ'] {D' : Set (DivisionAlgebraAdelicUnits A)}
    (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (f : Fr A S) (w : S) (ν : Measure (LocalAlgebraAt B w.1)ˣ)
    (φ : (LocalAlgebraAt B w.1)ˣ → ℂ) (y : (LC ∅ hD').E) : (LC ∅ hD').E :=
  ∫ x, φ x • (LC ∅ hD').ρ (jS f (Pi.mulSingle w x)) y ∂ν
def ProductConvolutionAction [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ'] {D' : Set (DivisionAlgebraAdelicUnits A)}
    (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (f : Fr A S) (ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ)
    (φ : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ) (y : (LC ∅ hD').E) : (LC ∅ hD').E :=
  (Finset.univ : Finset S).toList.foldr (fun w z => LocalConvolutionAction hD' f w (ν w) (φ w) z) y
end glob
def FourierOperatorIdentity : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ μ' _ D' hD' f => ∀ X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S),
  (∃ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) = 1 ∧ X.ρ g ≠ 1) →
  ∃ ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ, (∀ w, GoodPsi (ψ w)) ∧
  ∀ (μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)) (ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ),
    (∀ w, (μ w).IsAddHaarMeasure) → (∀ w, (ν w).IsHaarMeasure) →
  ∃ F G : ℝ → X.E →L[ℂ] X.E, F 0 ≠ 0 ∧ (∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ C, ∀ s, ‖G s‖ ≤ C * Real.exp (-(N * s))) ∧
    ∀ m : S → ℕ, (∀ w, 1 ≤ m w) → ∀ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j, ∀ s u,
      HasSum (fun k : S → ℤ => ProductConvolutionAction hD' f ν (fun w => auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w))
          (T (G (s + ∑ w, (k w : ℝ) * Real.log (SymplecticTransfer.qv w.1)) u)))
        (ProductConvolutionAction hD' f ν (fun w x => (PrincipalUnitSet w.1 (m w)).indicator 1 (x : LocalAlgebraAt B w.1)) (T (F s u)))
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace PoissonOperatorIdentity
open BoundedConductorFiniteness
def IntertwinerOrthogonalFixedVectors : Prop := ∀ {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (X : SymplecticTransfer.URep G)
  (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (j : G →* H) (N : Subgroup G), N.Normal → (∃ g ∈ N, X.ρ g ≠ 1) → ∀ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X π j,
  ∀ f : π.E, (∀ h ∈ N, π.ρ (j h) f = f) → ∀ u, ⟪T u, f⟫_ℂ = 0
def KernelDifferenceOperator : Prop := ∀ {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] {Γ : Subgroup H}
  [Countable Γ] {μ : Measure H} [IsTwoSidedHaarMeasure μ] {D : Set H} (hD : IsFundamentalDomain Γ D μ), μ D < ⊤ →
  ∀ ℓ : H → ℝ, Continuous ℓ → (∀ x y, ℓ (x * y) = ℓ x + ℓ y) → ∀ (φ φ' : H → ℂ), Measurable φ → Measurable φ' → Integrable φ μ →
  Integrable φ' μ → ∀ κ : ℝ → ℂ, Continuous κ → (∃ C, ∀ t, ‖κ t‖ ≤ C) →
  (∀ x y, AutomorphicKernel Γ φ x y - AutomorphicKernel Γ φ' x y = κ (ℓ (x⁻¹ * y))) →
  ∀ v : (LC ∅ hD).E, (∀ f : (LC ∅ hD).E, (∀ h, ℓ h = 0 → (LC ∅ hD).ρ h f = f) → ⟪v, f⟫_ℂ = 0) →
  Op (LC ∅ hD) μ φ v = Op (LC ∅ hD) μ φ' v
def HaarMeasureSplitting : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ μ' _ D' _ f =>
  ∀ ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ, (∀ w, (ν w).IsHaarMeasure) →
  ∃ m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S), IsTwoSidedHaarMeasure m₀ ∧ μ'.map f.e = m₀.prod (Measure.pi ν)
def TensorOperatorSplitting : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ μ' _ D' hD' f => ∀ X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S),
  ∀ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j, ∀ (ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ) (m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)),
  (∀ w, (ν w).IsHaarMeasure) → IsTwoSidedHaarMeasure m₀ → μ'.map f.e = m₀.prod (Measure.pi ν) →
  ∀ (α : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (β : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ), Measurable α → Integrable α m₀ →
  (∀ w, Measurable (β w) ∧ Integrable (β w) (ν w)) → ∀ u,
  Op (LC ∅ hD') μ' (fun z => α (f.e z).1 * ∏ w, β w ((f.e z).2 w)) (T u) =
    ProductConvolutionAction hD' f ν β (T (∫ g, α g • X.ρ g u ∂m₀))
def LocalDivisionUnitsFacts : Prop := ForAllLocalDivisionAlgebras fun F _ _ v n D _ _ _ _ _ =>
  ∀ [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Dˣ] [BorelSpace Dˣ] (ψ : AddChar D ℂ) (μ : Measure D)
    (ν : Measure Dˣ), GoodPsi ψ → μ.IsAddHaarMeasure → ν.IsHaarMeasure →
  1 < SymplecticTransfer.qv v ∧ (∀ x : Dˣ, ∃ k : ℤ, nm v (x : D) = SymplecticTransfer.qv v ^ k) ∧
  ∀ m, 1 ≤ m → (∀ x : Dˣ, (x : D) ∈ PrincipalUnitSet v m → nm v (x : D) = 1) ∧ Measurable (fun x : Dˣ => (PrincipalUnitSet v m).indicator 1 (x : D) : Dˣ → ℂ) ∧
    Integrable (fun x : Dˣ => (PrincipalUnitSet v m).indicator 1 (x : D) : Dˣ → ℂ) ν ∧
    Continuous (FT ψ μ ((PrincipalUnitSet v m).indicator 1)) ∧ (∃ k₀ : ℤ, ∀ x : Dˣ, FT ψ μ ((PrincipalUnitSet v m).indicator 1) ((x⁻¹ : Dˣ) : D) ≠ 0 →
      SymplecticTransfer.qv v ^ k₀ ≤ nm v (x : D)) ∧ ∃ C, ∀ k, Integrable (auxiliaryTransform v ψ μ m k) ν ∧ ∫ x, ‖auxiliaryTransform v ψ μ m k x‖ ∂ν ≤ C
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)}
def PrincipalUnitTensorFunction (f : Fr A S) (Φ : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (m : S → ℕ) (z : DivisionAlgebraAdelicUnits A) : ℂ :=
  Φ (f.e z).1 * ∏ w, (PrincipalUnitSet w.1 (m w)).indicator 1 (((f.e z).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)
def Pm' (f : Fr A S) (ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ) (μ : ∀ w : S, Measure (LocalAlgebraAt B w.1))
    (Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (m : S → ℕ) (z : DivisionAlgebraAdelicUnits A) : ℂ :=
  Φ' (f.e z).1 * ∏ w, FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1) ((((f.e z).2 w)⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)
end glob
def AdelicModulusPoissonSummation : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ μ' _ D' hD' f =>
  ∃ (ab : DivisionAlgebraAdelicUnits A →* ℝ) (ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ), Continuous ab ∧ (∀ x, 0 < ab x) ∧
    (∀ ξ : Bˣ, ab (rationalUnits A ξ) = 1) ∧ ab (two A) ≠ 1 ∧
    (∀ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) = 1 → ab (f.j g) = 1) ∧
    (∀ x : ∀ w : S, (LocalAlgebraAt B w.1)ˣ, ab (jS f x) = ∏ w, nm w.1 ((x w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)) ∧
    (∀ w, GoodPsi (ψ w)) ∧
    ∀ μ : ∀ w : S, Measure (LocalAlgebraAt B w.1), (∀ w, (μ w).IsAddHaarMeasure) →
    ∀ U ∈ 𝓝 (1 : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S), ∃ (Φ Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (ε : ℝ), 0 < ε ∧
      Continuous Φ ∧ Continuous Φ' ∧ (∀ g, 0 ≤ (Φ g).re ∧ (Φ g).im = 0) ∧ Φ 1 ≠ 0 ∧
      (∀ g, Φ g ≠ 0 → |Real.log (ab (f.j g))| < ε → g ∈ U) ∧
      (∀ m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S), IsTwoSidedHaarMeasure m₀ →
        (∀ c d, 0 < c → IntegrableOn Φ {g | c ≤ ab (f.j g) ∧ ab (f.j g) ≤ d} m₀) ∧
        ∃ σ₀ : ℝ, ∀ σ ≥ σ₀, Integrable (fun g => Φ' g * ((ab (f.j g) ^ (-σ) : ℝ) : ℂ)) m₀) ∧
      ∀ m : S → ℕ, (∀ w, 1 ≤ m w) → ∃ a b : ℂ, ∀ x y : DivisionAlgebraAdelicUnits A,
        Summable (fun ξ : Bˣ => PrincipalUnitTensorFunction f Φ m (x⁻¹ * rationalUnits A ξ * y)) ∧
        Summable (fun ξ : Bˣ => Pm' f ψ μ Φ' m (x⁻¹ * rationalUnits A ξ * y)) ∧
        ∑' ξ : Bˣ, PrincipalUnitTensorFunction f Φ m (x⁻¹ * rationalUnits A ξ * y) =
          ((ab (x⁻¹ * y))⁻¹ : ℂ) * ∑' ξ : Bˣ, Pm' f ψ μ Φ' m (x⁻¹ * rationalUnits A ξ * y) + a * ((ab (x⁻¹ * y))⁻¹ : ℂ) + b
end PoissonOperatorIdentity
end SimpleTraceFormula
end
end
section
open scoped Topology
open Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
theorem sum_fin {α β : Type} (f : α × β → ℂ) (K : Finset α) (h0 : ∀ p : α × β, p.1 ∉ K → f p = 0)
    (hs : ∀ a, Summable fun b => f (a, b)) : Summable f ∧ ∑' p, f p = ∑ a ∈ K, ∑' b, f (a, b) := by
  classical
  let g : α → α × β → ℂ := fun a p => if p.1 = a then f p else 0
  have inj : ∀ a : α, Function.Injective fun b : β => ((a, b) : α × β) := fun a _ _ e => congrArg Prod.snd e
  have sup : ∀ a, Function.support (g a) ⊆ Set.range fun b : β => (a, b) := fun a p hp => by
    by_cases h : p.1 = a
    · exact ⟨p.2, by rw [← h]⟩
    · exact absurd (by simp [g, h]) hp
  have hg : ∀ a, Summable (g a) := fun a =>
    ((inj a).summable_iff (fun p hp => by
      by_contra h; exact hp (sup a h)) |>.1 (by simpa [g, Function.comp_def] using hs a))
  have tg : ∀ a, ∑' p, g a p = ∑' b, f (a, b) := fun a => by
    rw [← (inj a).tsum_eq (sup a)]; simp [g]
  have e : f = fun p => ∑ a ∈ K, g a p := funext fun p => by
    by_cases h : p.1 ∈ K
    · rw [Finset.sum_eq_single p.1 (fun b _ hb => by simp [g, Ne.symm hb]) (fun h' => absurd h h')]; simp [g]
    · rw [h0 p h, Finset.sum_eq_zero fun a ha => by
        have : p.1 ≠ a := fun e => h (e ▸ ha)
        simp [g, this]]
  refine ⟨e ▸ summable_sum fun a _ => hg a, ?_⟩
  conv_lhs => rw [e]
  rw [Summable.tsum_finsetSum fun a _ => hg a]
  exact Finset.sum_congr rfl fun a _ => tg a
theorem fin_k (M L r : ℝ) (hL : L ≠ 0) : {k : ℤ | |r + k * L| ≤ M}.Finite := by
  refine (Set.finite_Icc (-(⌈(|r| + M) / |L|⌉)) ⌈(|r| + M) / |L|⌉).subset fun k hk => ?_
  have hk : |r + k * L| ≤ M := hk
  have h1 : |(k : ℝ)| * |L| ≤ |r| + M := by
    rw [← abs_mul]
    have := abs_sub_abs_le_abs_sub (r + k * L) r
    have := abs_add_le ((k:ℝ) * L) r
    calc |(k:ℝ) * L| = |(r + k * L) - r| := by ring_nf
      _ ≤ |r + k * L| + |r| := abs_sub _ _
      _ ≤ _ := by linarith
  have h2 : |(k : ℝ)| ≤ (|r| + M) / |L| := (le_div_iff₀ (abs_pos.2 hL)).2 h1
  have h3 := h2.trans (Int.le_ceil _)
  rw [abs_le] at h3
  constructor
  · have := h3.1; exact_mod_cast (by linarith : -((⌈(|r| + M) / |L|⌉ : ℤ) : ℝ) ≤ k)
  · exact_mod_cast h3.2
def per (L : ℝ) (h : ℝ → ℂ) (r : ℝ) : ℂ := ∑ᶠ k : ℤ, h (r + k * L)
variable {L : ℝ} {h : ℝ → ℂ} {M : ℝ}
theorem per_fin (hL : L ≠ 0) (hM : ∀ r, h r ≠ 0 → |r| ≤ M) (r : ℝ) :
    (Function.support fun k : ℤ => h (r + k * L)).Finite :=
  (fin_k M L r hL).subset fun k hk => hM _ hk
theorem per_tsum (hL : L ≠ 0) (hM : ∀ r, h r ≠ 0 → |r| ≤ M) (r : ℝ) : per L h r = ∑' k : ℤ, h (r + k * L) :=
  (tsum_eq_finsum (per_fin hL hM r)).symm
theorem per_cont (hL : L ≠ 0) (hM : ∀ r, h r ≠ 0 → |r| ≤ M) (hc : Continuous h) : Continuous (per L h) := by
  refine continuous_finsum (fun k => hc.comp (continuous_id.add continuous_const)) fun x => ?_
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ one_pos, (fin_k (M + 1) L x hL).subset ?_⟩
  rintro k ⟨r, hr, hb⟩
  have h1 := hM _ hr
  rw [Metric.mem_ball, Real.dist_eq] at hb
  show |x + k * L| ≤ M + 1
  calc |x + k * L| = |(r + k * L) - (r - x)| := by ring_nf
    _ ≤ |r + k * L| + |r - x| := abs_sub _ _
    _ ≤ M + 1 := by linarith
theorem per_periodic : Function.Periodic (per L h) L := fun r => by
  show ∑ᶠ k : ℤ, h (r + L + k * L) = ∑ᶠ k : ℤ, h (r + k * L)
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k : ℤ => h (r + k * L))]
  congr 1; funext k; simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]; ring_nf
theorem per_bdd (hL : L ≠ 0) (hM : ∀ r, h r ≠ 0 → |r| ≤ M) (hc : Continuous h) : ∃ C, ∀ r, ‖per L h r‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (per_periodic.compact_of_continuous hL (per_cont hL hM hc)).isBounded
  exact ⟨C, fun r => hC _ ⟨r, rfl⟩⟩
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
def wf (δ r : ℝ) : ℝ := max 0 (1 - |r| / δ)
theorem wf_cont (δ : ℝ) : Continuous (wf δ) := continuous_const.max (continuous_const.sub (continuous_abs.div_const _))
theorem wf_nonneg (δ r : ℝ) : 0 ≤ wf δ r := le_max_left _ _
theorem wf_le (hδ : 0 < δ) (r : ℝ) : wf δ r ≤ 1 :=
  max_le zero_le_one (by have := div_nonneg (abs_nonneg r) hδ.le; linarith)
theorem wf_zero (hδ : 0 < δ) : wf δ 0 = 1 := by simp [wf]
theorem wf_supp (hδ : 0 < δ) {r : ℝ} (h : wf δ r ≠ 0) : |r| < δ := by
  by_contra h'
  push_neg at h'
  exact h (max_eq_left (by have := (le_div_iff₀ hδ).2 (by linarith : 1 * δ ≤ |r|); linarith))
variable {G : Type} [Group G]
theorem ab_inv (ab : G →* ℝ) (x : G) : ab x⁻¹ = (ab x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
theorem ab_zpow (ab : G →* ℝ) (x : G) (k : ℤ) : ab (x ^ k) = ab x ^ k := ab.map_zpow' (ab_inv ab) x k
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B}
def φs (ab : DivisionAlgebraAdelicUnits A →* ℝ) (δ s : ℝ) (P : DivisionAlgebraAdelicUnits A → ℂ) (z : DivisionAlgebraAdelicUnits A) : ℂ := P z * (wf δ (Real.log (ab z) + s) : ℂ)
def φs' (ab : DivisionAlgebraAdelicUnits A →* ℝ) (δ s : ℝ) (P : DivisionAlgebraAdelicUnits A → ℂ) (z : DivisionAlgebraAdelicUnits A) : ℂ :=
  ((ab z)⁻¹ : ℂ) * P z * (wf δ (Real.log (ab z) + s) : ℂ)
def hd (δ s : ℝ) (a b : ℂ) (r : ℝ) : ℂ := (a * (Real.exp (-r) : ℂ) + b) * (wf δ (r + s) : ℂ)
theorem Γeq (hΓ : ∀ g, g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2) :
    ∃ e : ℤ × Bˣ ≃ RationalUnitsLattice A, ∀ p, (e p : DivisionAlgebraAdelicUnits A) = rationalUnits A p.2 * two A ^ p.1 := by
  have mem : ∀ p : ℤ × Bˣ, rationalUnits A p.2 * two A ^ p.1 ∈ RationalUnitsLattice A := fun p => by
    unfold RationalUnitsLattice
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨p.2, rfl⟩) (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _))
  let F : ℤ × Bˣ → RationalUnitsLattice A := fun p => ⟨_, mem p⟩
  have bij : Function.Bijective F := by
    constructor
    · intro p q h
      have h' : rationalUnits A p.2 * two A ^ p.1 = rationalUnits A q.2 * two A ^ q.1 := congrArg Subtype.val h
      obtain ⟨r, _, hr⟩ := (hΓ _).1 (mem p)
      have := (hr (p.2, p.1) rfl).trans (hr (q.2, q.1) h').symm
      exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
    · rintro ⟨g, hg⟩
      obtain ⟨r, hr, _⟩ := (hΓ g).1 hg
      exact ⟨(r.2, r.1), Subtype.ext hr.symm⟩
  exact ⟨Equiv.ofBijective F bij, fun p => rfl⟩
theorem automorphicKernel_eq_sum_tsum (hΓ : ∀ g, g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2) (φ : DivisionAlgebraAdelicUnits A → ℂ) (x y : DivisionAlgebraAdelicUnits A)
    (K : Finset ℤ) (h0 : ∀ (k : ℤ) (ξ : Bˣ), k ∉ K → φ (x⁻¹ * rationalUnits A ξ * (two A ^ k * y)) = 0)
    (hs : ∀ k : ℤ, Summable fun ξ : Bˣ => φ (x⁻¹ * rationalUnits A ξ * (two A ^ k * y))) :
    AutomorphicKernel (RationalUnitsLattice A) φ x y = ∑ k ∈ K, ∑' ξ : Bˣ, φ (x⁻¹ * rationalUnits A ξ * (two A ^ k * y)) := by
  obtain ⟨e, he⟩ := Γeq hΓ
  show ∑' δ : RationalUnitsLattice A, φ (x⁻¹ * δ * y) = _
  rw [← e.tsum_eq]
  simp only [he]
  have := (sum_fin (fun p : ℤ × Bˣ => φ (x⁻¹ * rationalUnits A p.2 * (two A ^ p.1 * y))) K (fun p hp => h0 _ _ hp) hs).2
  simpa only [mul_assoc] using this
theorem ker_diff (hΓ : ∀ g, g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2) (ab : DivisionAlgebraAdelicUnits A →* ℝ)
    (hpos : ∀ z, 0 < ab z) (hr : ∀ ξ : Bˣ, ab (rationalUnits A ξ) = 1) (h2 : ab (two A) ≠ 1) {δ : ℝ} (hδ : 0 < δ) (s : ℝ)
    (P P' : DivisionAlgebraAdelicUnits A → ℂ) (a b : ℂ) (hP : ∀ x y, Summable (fun ξ : Bˣ => P (x⁻¹ * rationalUnits A ξ * y)) ∧
      Summable (fun ξ : Bˣ => P' (x⁻¹ * rationalUnits A ξ * y)) ∧ ∑' ξ : Bˣ, P (x⁻¹ * rationalUnits A ξ * y) =
        ((ab (x⁻¹ * y))⁻¹ : ℂ) * ∑' ξ : Bˣ, P' (x⁻¹ * rationalUnits A ξ * y) + a * ((ab (x⁻¹ * y))⁻¹ : ℂ) + b) (x y : DivisionAlgebraAdelicUnits A) :
    AutomorphicKernel (RationalUnitsLattice A) (φs ab δ s P) x y - AutomorphicKernel (RationalUnitsLattice A) (φs' ab δ s P') x y =
      per (Real.log (ab (two A))) (hd δ s a b) (Real.log (ab (x⁻¹ * y))) := by
  set L := Real.log (ab (two A))
  have hL : L ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (hpos _) h2
  set r := Real.log (ab (x⁻¹ * y))
  have hab : ∀ (k : ℤ) (ξ : Bˣ), ab (x⁻¹ * rationalUnits A ξ * (two A ^ k * y)) = ab (x⁻¹ * (two A ^ k * y)) := fun k ξ => by
    simp only [map_mul, hr, mul_one]
  have hlog : ∀ k : ℤ, Real.log (ab (x⁻¹ * (two A ^ k * y))) = r + k * L := fun k => by
    have e1 : ab (x⁻¹ * (two A ^ k * y)) = ab (two A) ^ k * ab (x⁻¹ * y) := by
      simp only [map_mul, ab_zpow]; ring
    rw [e1, Real.log_mul (zpow_ne_zero _ (hpos _).ne') (hpos _).ne', Real.log_zpow]; ring
  have hinv : ∀ k : ℤ, ((ab (x⁻¹ * (two A ^ k * y)))⁻¹ : ℂ) = (Real.exp (-(r + k * L)) : ℂ) := fun k => by
    rw [Real.exp_neg, ← hlog k, Real.exp_log (hpos _)]; push_cast; rfl
  let K := (fin_k δ L (r + s) hL).toFinset
  have hK : ∀ k : ℤ, k ∉ K → wf δ (r + k * L + s) = 0 := fun k hk => by
    by_contra h
    exact hk ((Set.Finite.mem_toFinset _).2 (by
      have := (wf_supp hδ h).le; show |r + s + k * L| ≤ δ; rwa [show r + s + k * L = r + k * L + s by ring]))
  have e1 : ∀ (k : ℤ) (ξ : Bˣ), φs ab δ s P (x⁻¹ * rationalUnits A ξ * (two A ^ k * y)) =
      P (x⁻¹ * rationalUnits A ξ * (two A ^ k * y)) * (wf δ (r + k * L + s) : ℂ) := fun k ξ => by
    simp only [φs, hab, hlog]
  have e2 : ∀ (k : ℤ) (ξ : Bˣ), φs' ab δ s P' (x⁻¹ * rationalUnits A ξ * (two A ^ k * y)) = (Real.exp (-(r + k * L)) : ℂ) *
      P' (x⁻¹ * rationalUnits A ξ * (two A ^ k * y)) * (wf δ (r + k * L + s) : ℂ) := fun k ξ => by
    simp only [φs', hab, hlog, hinv]
  rw [automorphicKernel_eq_sum_tsum hΓ _ x y K (fun k ξ hk => by rw [e1, hK k hk]; simp) (fun k => by
      simp only [e1]; exact (hP x _).1.mul_right _),
    automorphicKernel_eq_sum_tsum hΓ _ x y K (fun k ξ hk => by rw [e2, hK k hk]; simp) (fun k => by
      simp only [e2]; exact ((hP x _).2.1.mul_left _).mul_right _), ← Finset.sum_sub_distrib,
    per, finsum_eq_sum_of_support_subset (s := K) _ (fun k hk => by
      by_contra h; exact hk (by simp only [hd]; rw [show r + k * L + s = r + k * L + s from rfl, hK k h]; simp))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [e1, e2, tsum_mul_right, tsum_mul_left]
  rw [(hP x _).2.2, hinv, hd]
  ring
end glob
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
structure RingCoordinates₂ (R M : Type) [CommRing R] [Ring M] (ι : Type) [Fintype ι] [DecidableEq ι] where
  sc : R →+* M
  c : M →+ (ι → R)
  β : ι → M
  comm : ∀ a x, sc a * x = x * sc a
  c_sc : ∀ a x, c (sc a * x) = a • c x
  dec : ∀ x, x = ∑ j, sc (c x j) * β j
  c_β : ∀ j, c (β j) = Pi.single j 1
variable {R M ι : Type} [CommRing R] [Ring M] [Fintype ι] [DecidableEq ι] (K : RingCoordinates₂ R M ι)
namespace RingCoordinates₂
def Lm (x : M) : Matrix ι ι R := Matrix.of fun j l => K.c (x * K.β j) l
def RightMulCoordMatrix (z : M) : Matrix ι ι R := Matrix.of fun j l => K.c (K.β j * z) l
theorem c_sum_sc (v : ι → R) (f : ι → M) : K.c (∑ j, K.sc (v j) * f j) = ∑ j, v j • K.c (f j) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ => K.c_sc _ _
theorem c_mul_left (x y : M) : K.c (x * y) = K.c y ᵥ* K.Lm x := by
  have : x * y = ∑ j, K.sc (K.c y j) * (x * K.β j) := by
    conv_lhs => rw [K.dec y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← K.comm, mul_assoc]
  rw [this, c_sum_sc]
  funext l
  simp [vecMul, dotProduct, Lm]
theorem c_mul_right (y z : M) : K.c (y * z) = K.c y ᵥ* K.RightMulCoordMatrix z := by
  have : y * z = ∑ j, K.sc (K.c y j) * (K.β j * z) := by
    conv_lhs => rw [K.dec y]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [this, c_sum_sc]
  funext l
  simp [vecMul, dotProduct, RightMulCoordMatrix]
theorem Lm_mul (x x' : M) : K.Lm (x * x') = K.Lm x' * K.Lm x := by
  ext j l
  have := congrFun (K.c_mul_left x (x' * K.β j)) l
  simp only [Lm, Matrix.of_apply, mul_assoc, mul_apply] at this ⊢
  rw [this]; rfl
theorem Rm_map_mul (z z' : M) : K.RightMulCoordMatrix (z * z') = K.RightMulCoordMatrix z * K.RightMulCoordMatrix z' := by
  ext j l
  have := congrFun (K.c_mul_right (K.β j * z) z') l
  simp only [RightMulCoordMatrix, Matrix.of_apply, ← mul_assoc, mul_apply] at this ⊢
  rw [this]; rfl
theorem Lm_one : K.Lm 1 = 1 := by
  ext j l; simp [Lm, K.c_β, Pi.single_apply, one_apply, eq_comm]
theorem rightMulMatrix_one : K.RightMulCoordMatrix 1 = 1 := by
  ext j l; simp [RightMulCoordMatrix, K.c_β, Pi.single_apply, one_apply, eq_comm]
variable (T : M →+ R) (hT : ∀ a x, T (K.sc a * x) = a * T x)
def BasisGramMatrix : Matrix ι ι R := Matrix.of fun j k => T (K.β j * K.β k)
include hT in
theorem T_exp (v : ι → R) (f : ι → M) : T (∑ j, K.sc (v j) * f j) = ∑ j, v j * T (f j) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ => hT _ _
include hT in
theorem Rm_mul_Gm_eq_Gm_mul_transpose_Lm (z : M) : K.RightMulCoordMatrix z * K.BasisGramMatrix T = K.BasisGramMatrix T * (K.Lm z)ᵀ := by
  ext j k
  have h1 : T (K.β j * z * K.β k) = ∑ l, K.c (K.β j * z) l * T (K.β l * K.β k) := by
    conv_lhs => rw [K.dec (K.β j * z)]
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact K.T_exp T hT _ _
  have h2 : T (K.β j * z * K.β k) = ∑ l, K.c (z * K.β k) l * T (K.β j * K.β l) := by
    rw [mul_assoc]
    conv_lhs => rw [K.dec (z * K.β k)]
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, ← K.comm, mul_assoc]
    exact K.T_exp T hT _ _
  simp only [mul_apply, RightMulCoordMatrix, BasisGramMatrix, Lm, transpose_apply, Matrix.of_apply]
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _
include hT in
theorem det_rightMulMatrix_eq_det_leftMulMatrix (hG : IsUnit (K.BasisGramMatrix T).det) (z : M) : (K.RightMulCoordMatrix z).det = (K.Lm z).det := by
  have := congrArg Matrix.det (K.Rm_mul_Gm_eq_Gm_mul_transpose_Lm T hT z)
  rw [det_mul, det_mul, det_transpose, mul_comm (K.BasisGramMatrix T).det] at this
  exact hG.mul_left_injective this
end RingCoordinates₂
end SimpleTraceFormula.DivisionAlgebraPoissonSum
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
def CentraliserEqAdjoin : Prop := ∀ (E : Type) [Field E] [CharZero E] (B : Type) [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  (n : ℕ), 0 < n → Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ b c : B, (minpoly E b).natDegree = n →
    c * b = b * c → c ∈ Algebra.adjoin E {b}
def SkolemNoetherMinpoly : Prop := ∀ (E : Type) [Field E] [CharZero E] (B : Type) [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  (n : ℕ), 0 < n → Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ b c : B, minpoly E b = minpoly E c →
    (minpoly E b).natDegree = n → ∃ u : Bˣ, (u : B) * b = c * u
def MinpolyStaysIrreducible : Prop := ∀ (E : Type) [Field E] [NumberField E] (B : Type) [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] (w : Pl E), (∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) → ∀ b : B,
    Irreducible ((minpoly E b).map (algebraMap E (Fv E w)))
def CharpolyOfRepresentation : Prop := ∀ (E : Type) [Field E] [CharZero E] (B : Type) [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  (n : ℕ), 0 < n → Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ (K : Type) [Field K] (φ : E →+* K)
    (ρ : B →+* Matrix (Fin n) (Fin n) K), (∀ e, ρ (algebraMap E B e) = scalar _ (φ e)) → ∀ b : B,
    (minpoly E b).natDegree = n → (ρ b).charpoly = (minpoly E b).map φ
def FiniteClassesMeetCompact : Prop := GlB fun _ E _ _ B _ _ _ A _ => ∀ Q : Set (DivisionAlgebraAdelicUnits A), IsCompact Q →
  {p : E[X] × ℤ | ∃ c : Bˣ, minpoly E c.val = p.1 ∧ ∃ x : DivisionAlgebraAdelicUnits A, x⁻¹ * (rationalUnits A c * two A ^ p.2) * x ∈ Q}.Finite
def SimultaneousConjugatorExists : Prop := GlB fun n E _ _ B _ _ _ A S => ∀ (fr : Fr A S)
  (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1), IsSplA S e →
  ∀ (γ : GL (Fin n) E) (b : Bˣ), Irreducible γ.val.charpoly → minpoly E b.val = γ.val.charpoly →
  ∃ y : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, ∀ (p : E[X]) (x : GL (Fin n) E) (x' : Bˣ), x.val = aeval γ.val p → x'.val = aeval b.val p →
    y * (e (rationalToAdelicGL₄ E _ x)).1 * y⁻¹ = (fr.e (rationalUnits A x')).1
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
def TorusLatticeOntoCentraliser : Prop := GlB fun n E _ _ B _ _ _ A _ => ∀ (γ : GL (Fin n) E) (b : Bˣ), Irreducible γ.val.charpoly →
  minpoly E b.val = γ.val.charpoly → ∀ (i' : ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ) →* DivisionAlgebraAdelicUnits A),
  (∀ (p : E[X]) (x : GL (Fin n) E) (x' : Bˣ) (hx : rationalToAdelicGL₄ E _ x ∈ ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ)), x.val = aeval γ.val p →
    x'.val = aeval b.val p → i' ⟨_, hx⟩ = rationalUnits A x') →
  (∀ ha : scA (aI (Real.log 2)) ∈ ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ), i' ⟨_, ha⟩ = two A) → ∀ (k : ℤ) (z : DivisionAlgebraAdelicUnits A),
    z ∈ ((Gam E n (Real.log 2)).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) γ))).map i' ↔
      z ∈ RationalUnitsLattice A ∧ z⁻¹ * (rationalUnits A b * two A ^ k) * z = rationalUnits A b * two A ^ k
def ConjugateCharpolyExponentEq : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ), 0 < n → ∀ (γ γ' : GL (Fin n) E) (k k' : ℤ),
  ∀ z ∈ Gam E n (Real.log 2), z⁻¹ * (rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ k) * z =
    rationalToAdelicGL₄ E _ γ' * scA (aI (Real.log 2)) ^ k' → γ.val.charpoly = γ'.val.charpoly ∧ k = k'
def ConjugateMinpolyExponentEq : Prop := GlB fun _ E _ _ B _ _ _ A _ => ∀ (b b' : Bˣ) (k k' : ℤ), ∀ z ∈ RationalUnitsLattice A,
  z⁻¹ * (rationalUnits A b * two A ^ k) * z = rationalUnits A b' * two A ^ k' → minpoly E b.val = minpoly E b'.val ∧ k = k'
def EllipticCharpolyIrreducible : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (S : Finset (Pl E))
  (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1), 0 < n → IsSplA S e → ∀ (w : S),
  ∀ z ∈ Gam E n (Real.log 2), ∀ x : GA E (Fin n), Ell ((e (x⁻¹ * z * x)).2 w) → ∃ (γ : GL (Fin n) E) (k : ℤ),
    z = rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ k ∧ Irreducible γ.val.charpoly
def EllipticElementHasDegree : Prop := GlB fun n E _ _ B _ _ _ A S => ∀ (fr : Fr A S) (w : S), ∀ z ∈ RationalUnitsLattice A, ∀ x : DivisionAlgebraAdelicUnits A,
  IsEllipticRegularDivision w.1 n ((fr.e (x⁻¹ * z * x)).2 w) → ∃ (c : Bˣ) (k : ℤ), z = rationalUnits A c * two A ^ k ∧ (minpoly E c.val).natDegree = n
def ScalarTwoComponents : Prop := GlB fun n E _ _ B _ _ _ A S => ∀ (fr : Fr A S)
  (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1), IsSplA S e →
  (fr.e (two A)).1 = (e (scA (aI (Real.log 2)))).1 ∧ (∀ w, (fr.e (two A)).2 w = 1) ∧
    ∀ w, (e (scA (aI (Real.log 2)))).2 w = 1
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugacyClassInvariants
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem charpoly_conj {R : Type} [CommRing R] (x y : GL (Fin n) R) : (x⁻¹ * y * x).val.charpoly = y.val.charpoly := by
  simp
theorem a_snd (c : ℝ) (k : ℤ) : ((scA (aI c) : GA E (Fin n)) ^ k).2 = 1 := by
  have h : (scA (aI c) : GA E (Fin n)).2 = 1 := by
    ext i j
    simp [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI]
  simp [h]
theorem comm_a (c : ℝ) (k : ℤ) (g : GA E (Fin n)) : Commute ((scA (aI c) : GA E (Fin n)) ^ k) g :=
  Commute.zpow_left (show Commute (scA (aI c) : GA E (Fin n)) g from AutomorphicRepresentationsGL.adelicScalar_comm _ _) k
theorem charpoly_component_rationalPoint (w : Pl E) (γ : GL (Fin n) E) :
    (cp w (rationalToAdelicGL₄ E _ γ).2).val.charpoly = γ.val.charpoly.map (algebraMap E (Fv E w)) := by
  rw [← Matrix.charpoly_map]
  rfl
theorem conj_central {G : Type} [Group G] (g y a b : G) (ca : ∀ x, Commute a x) (cb : ∀ x, Commute b x) :
    (g * a)⁻¹ * (y * b) * (g * a) = g⁻¹ * y * g * b := by
  have h1 : g⁻¹ * y * b * g = g⁻¹ * y * g * b := by simp only [mul_assoc, (cb g).eq]
  calc (g * a)⁻¹ * (y * b) * (g * a) = a⁻¹ * (g⁻¹ * y * b * g * a) := by group
    _ = a⁻¹ * (a * (g⁻¹ * y * g * b)) := by rw [h1, (ca _).eq]
    _ = _ := by group
end SimpleTraceFormula.ConjugacyClassInvariants
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
open SimpleTraceFormula.ConjugacyClassInvariants
theorem dsg : AdelicGroupProperties → ConjugateCharpolyExponentEq := by
  intro hS E _ _ n hn γ γ' k k' z hz h
  have hc : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨⟨g, m⟩, rfl, -⟩ := ((hS E n).mem hn _ hc z).1 hz
  have e1 := conj_central (rationalToAdelicGL₄ E _ g) (rationalToAdelicGL₄ E _ γ) (scA (aI (Real.log 2)) ^ m) (scA (aI (Real.log 2)) ^ k)
    (comm_a _ m) (comm_a _ k)
  rw [e1, ← map_inv, ← map_mul, ← map_mul] at h
  have hm : rationalToAdelicGL₄ E _ γ' * scA (aI (Real.log 2)) ^ k' ∈ Gam E n (Real.log 2) :=
    Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨γ', rfl⟩)
      (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k'))
  have hu := ((hS E n).mem hn _ hc _).1 hm
  have he := hu.unique (y₁ := (g⁻¹ * γ * g, k)) (y₂ := (γ', k')) h.symm rfl
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  exact ⟨by rw [← show g⁻¹ * γ * g = γ' from h1]; exact (charpoly_conj g γ).symm, h2⟩
theorem elg : AdelicGroupProperties → EllipticCharpolyIrreducible := by
  intro hS E _ _ n S e hn he w z hz x hx
  have hc : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨⟨γ, k⟩, rfl, -⟩ := ((hS E n).mem hn _ hc z).1 hz
  refine ⟨γ, k, rfl, ?_⟩
  have h1 : (e (x⁻¹ * (rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ k) * x)).2 w =
      (cp w.1 x.2)⁻¹ * cp w.1 (rationalToAdelicGL₄ E _ γ).2 * cp w.1 x.2 := by
    rw [(he _).2.2 w]
    simp only [Prod.snd_mul, Prod.snd_inv, a_snd, mul_one, map_mul, map_inv]
  have h2 : Ell ((cp w.1 x.2)⁻¹ * cp w.1 (rationalToAdelicGL₄ E _ γ).2 * cp w.1 x.2) := h1 ▸ hx
  have h3 : Irreducible (γ.val.charpoly.map (algebraMap E (Fv E w.1))) := by
    rw [← charpoly_component_rationalPoint, ← charpoly_conj (cp w.1 x.2)]
    exact h2
  exact Polynomial.Monic.irreducible_of_irreducible_map _ _ (Matrix.charpoly_monic _) h3
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TorusLatticeTransfer
section grp
variable {G R : Type} [Group G] [Group R]
theorem r_inj (r : R →* G) (a : G) (Γ : Subgroup G) (hr : ∀ x, r x ∈ Γ)
    (hΓ : ∀ g, g ∈ Γ ↔ ∃! p : R × ℤ, g = r p.1 * a ^ p.2) : Function.Injective r := fun x y h =>
  congrArg Prod.fst (((hΓ _).1 (hr x)).unique (y₁ := (x, 0)) (y₂ := (y, 0)) (by simp) (by simp [h]))
theorem comm_of (r : R →* G) (hr : Function.Injective r) (a : G) (ca : ∀ g, Commute g a) (x y : R) (m k : ℤ)
    (h : r x * a ^ m * (r y * a ^ k) = r y * a ^ k * (r x * a ^ m)) : x * y = y * x := by
  apply hr
  have c1 : ∀ g (m : ℤ), Commute g (a ^ m) := fun g m => (ca g).zpow_right m
  have e1 : r x * a ^ m * (r y * a ^ k) = r (x * y) * (a ^ m * a ^ k) := by
    rw [map_mul, mul_assoc, ← mul_assoc (a ^ m), ← (c1 (r y) m).eq]; simp only [mul_assoc]
  have e2 : r y * a ^ k * (r x * a ^ m) = r (y * x) * (a ^ m * a ^ k) := by
    rw [map_mul, mul_assoc, ← mul_assoc (a ^ k), ← (c1 (r x) k).eq]
    simp only [mul_assoc]
    rw [((Commute.refl a).zpow_zpow k m).eq]
  rw [e1, e2] at h
  exact mul_right_cancel h
variable {H R' : Type} [Group H] [Group R']
theorem abs_lam (r : R →* G) (r' : R' →* H) (a : G) (a' : H) (ca : ∀ g, Commute g a) (ca' : ∀ g, Commute g a')
    (Γ : Subgroup G) (Γ' : Subgroup H) (hr : ∀ x, r x ∈ Γ) (hr' : ∀ x, r' x ∈ Γ') (ha : a ∈ Γ) (ha' : a' ∈ Γ')
    (hΓ : ∀ g, g ∈ Γ ↔ ∃! p : R × ℤ, g = r p.1 * a ^ p.2)
    (hΓ' : ∀ g, g ∈ Γ' ↔ ∃! p : R' × ℤ, g = r' p.1 * a' ^ p.2)
    (γ : R) (b : R') (Rel : R → R' → Prop)
    (h1 : ∀ x, x * γ = γ * x → ∃ x', Rel x x') (h2 : ∀ x', x' * b = b * x' → ∃ x, Rel x x')
    (h3 : ∀ x x', Rel x x' → x * γ = γ * x ∧ x' * b = b * x')
    (i' : Subgroup.centralizer {r γ} →* H)
    (hi : ∀ x x' (hx : r x ∈ Subgroup.centralizer {r γ}), Rel x x' → i' ⟨_, hx⟩ = r' x')
    (hia : ∀ ha : a ∈ Subgroup.centralizer {r γ}, i' ⟨_, ha⟩ = a') (k : ℤ) (z : H) :
    z ∈ (Γ.subgroupOf (Subgroup.centralizer {r γ})).map i' ↔
      z ∈ Γ' ∧ z⁻¹ * (r' b * a' ^ k) * z = r' b * a' ^ k := by
  have ri := r_inj r a Γ hr hΓ
  have ri' := r_inj r' a' Γ' hr' hΓ'
  have ham : a ∈ Subgroup.centralizer {r γ} := Subgroup.mem_centralizer_singleton_iff.2 (ca _).symm.eq
  have hxm : ∀ x, x * γ = γ * x → r x ∈ Subgroup.centralizer {r γ} := fun x h =>
    Subgroup.mem_centralizer_singleton_iff.2 (by rw [← map_mul, h, map_mul])
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨⟨x, m⟩, hx, -⟩ := (hΓ _).1 (Subgroup.mem_subgroupOf.1 ht)
    simp only at hx
    have tc : (t : G) * r γ = r γ * t := Subgroup.mem_centralizer_singleton_iff.1 t.2
    have xc : x * γ = γ * x := comm_of r ri a ca x γ m 0 (by
      rw [← hx]; simpa using tc)
    obtain ⟨x', hR⟩ := h1 x xc
    have ht' : t = ⟨_, hxm x xc⟩ * ⟨a, ham⟩ ^ m := Subtype.ext (by simpa using hx)
    have e : i' t = r' x' * a' ^ m := by
      rw [ht', map_mul, map_zpow, hi _ _ _ hR, hia]
    rw [e]
    refine ⟨Γ'.mul_mem (hr' _) (Γ'.zpow_mem ha' _), ?_⟩
    have c : Commute (r' x' * a' ^ m) (r' b * a' ^ k) := by
      have := (h3 _ _ hR).2
      have cx : Commute (r' x') (r' b) := by
        change _ * _ = _ * _; rw [← map_mul, this, map_mul]
      exact (cx.mul_right ((ca' _).zpow_right k)).mul_left
        (((ca' _).zpow_right m).symm.mul_right ((Commute.refl a').zpow_zpow m k))
    rw [mul_assoc, c.symm.eq]; group
  · rintro ⟨hz, hc⟩
    obtain ⟨⟨c, m⟩, hzc, -⟩ := (hΓ' _).1 hz
    simp only at hzc
    have hc' : z * (r' b * a' ^ k) = r' b * a' ^ k * z := by
      have e : r' b * a' ^ k * z = z * (z⁻¹ * (r' b * a' ^ k) * z) := by group
      rw [e, hc]
    have cc : c * b = b * c := comm_of r' ri' a' ca' c b m k (by rw [← hzc]; exact hc')
    obtain ⟨x, hR⟩ := h2 c cc
    have xc := (h3 _ _ hR).1
    refine ⟨⟨_, hxm x xc⟩ * ⟨a, ham⟩ ^ m, Subgroup.mem_subgroupOf.2 ?_, ?_⟩
    · simpa using Γ.mul_mem (hr x) (Γ.zpow_mem ha m)
    · rw [map_mul, map_zpow, hi _ _ _ hR, hia, hzc]
end grp
section alg
variable {E B : Type} [Field E] {n : ℕ} [DivisionRing B] [Algebra E B]
theorem aeval_comm {A : Type} [Ring A] [Algebra E A] (a : A) (p : E[X]) : aeval a p * a = a * aeval a p := by
  have := congrArg (aeval a) (mul_comm p X)
  simpa only [map_mul, aeval_X] using this
def AreSamePolynomialIn (γ : GL (Fin n) E) (b : Bˣ) (x : GL (Fin n) E) (x' : Bˣ) : Prop :=
  ∃ p : E[X], x.val = aeval γ.val p ∧ x'.val = aeval b.val p
theorem rl3 (γ : GL (Fin n) E) (b : Bˣ) (x x') (h : AreSamePolynomialIn γ b x x') : x * γ = γ * x ∧ x' * b = b * x' := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨Units.ext (by simpa [h1] using aeval_comm γ.val p), Units.ext (by simpa [h2] using aeval_comm b.val p)⟩
theorem rl1 (hn : 0 < n) (γ : GL (Fin n) E) (b : Bˣ) (hb : minpoly E b.val = γ.val.charpoly)
    (x : GL (Fin n) E) (hx : x.val ∈ Algebra.adjoin E {γ.val}) : ∃ x', AreSamePolynomialIn γ b x x' := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  have hp' : aeval γ.val p = x.val := hp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0 : aeval b.val p ≠ 0 := fun h => by
    obtain ⟨q, rfl⟩ := hb ▸ minpoly.dvd E b.val h
    have : x.val = 0 := by rw [← hp', map_mul, Matrix.aeval_self_charpoly, zero_mul]
    exact x.ne_zero this
  exact ⟨Units.mk0 _ h0, p, hp'.symm, rfl⟩
theorem rl2 (γ : GL (Fin n) E) (b : Bˣ) (hb : minpoly E b.val = γ.val.charpoly)
    (hγ : Irreducible γ.val.charpoly) (x' : Bˣ) (hx : x'.val ∈ Algebra.adjoin E {b.val}) : ∃ x, AreSamePolynomialIn γ b x x' := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, hp⟩ := hx
  have hp' : aeval b.val p = x'.val := hp
  have hd : ¬ γ.val.charpoly ∣ p := fun ⟨q, h⟩ => by
    have : x'.val = 0 := by rw [← hp', h, ← hb, map_mul, minpoly.aeval, zero_mul]
    exact x'.ne_zero this
  obtain ⟨u, v, huv⟩ := hγ.coprime_iff_not_dvd.2 hd
  have e := congrArg (aeval γ.val) huv
  simp only [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_one] at e
  have e' : aeval γ.val p * aeval γ.val v = 1 := by
    rw [← map_mul, mul_comm, map_mul]; exact e
  exact ⟨⟨aeval γ.val p, aeval γ.val v, e', e⟩, p, rfl, hp'.symm⟩
end alg
section tw
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
theorem sc_comm (u : ℂˣ) (g : GL (Fin n) ℂ) : Commute (GeneralLinearGroup.scalar (Fin n) u) g :=
  Units.ext (by simpa using (Matrix.scalar_commute (n := Fin n) (u : ℂ) (fun r => Commute.all _ r) g.val).eq)
theorem two_comm {A : Arch n (E := E) B} (g : DivisionAlgebraAdelicUnits A) : Commute g (two A) :=
  Commute.symm (Prod.ext (funext fun _ => (sc_comm _ _).eq) (by simp [two]))
end tw
end SimpleTraceFormula.TorusLatticeTransfer
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
open SimpleTraceFormula.TorusLatticeTransfer
theorem lam (hs : AdelicGroupProperties) (hap : AdelicToriProperties) (hf : DivisionIdeleGroupProperties) (hc : CentraliserEqAdjoin) : TorusLatticeOntoCentraliser := by
  intro n E _ _ _ B _ _ _ A S h1 hce hfr hS hN γ b hγ hb i' hi hia k z
  have hn : 0 < n := by omega
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hsf := hf n E B A S h1 hce hfr hS hN
  have hB := hsf.2.2.2.2.2.2.2.2.2.1
  have hA := (hs E n).mem hn _ hl
  have hdeg : (minpoly E b.val).natDegree = n := by
    rw [hb, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcomm := fun x => ((hap E n hn).2.2.2 _ hl γ hγ).2.2.2.1 x
  exact abs_lam (rationalToAdelicGL₄ E (Fin n)) (rationalUnits A) (scA (aI (Real.log 2))) (two A)
    (fun g => (AutomorphicRepresentationsGL.adelicScalar_comm _ g).symm) two_comm (Gam E n (Real.log 2)) (RationalUnitsLattice A)
    (fun x => Subgroup.mem_sup_left ⟨x, rfl⟩) (fun x => Subgroup.mem_sup_left ⟨x, rfl⟩)
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) hA hB γ b
    (AreSamePolynomialIn γ b) (fun x h => rl1 hn γ b hb x ((hcomm x).1 h))
    (fun x h => rl2 γ b hb hγ x (hc E B n hn hce hfr _ _ hdeg (congrArg Units.val h)))
    (rl3 γ b) i' (fun x x' hx ⟨p, e1, e2⟩ => hi p x x' hx e1 e2) hia k z
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
theorem scal (hs : AdelicGroupProperties) : ScalarTwoComponents := by
  intro n E _ _ _ B _ _ _ A S h1 hce hfr hS hN fr e he
  have hR : IsEmpty (RP E) :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
  have a2 : (scA (aI (Real.log 2)) : GA E (Fin n)).2 = 1 := by
    ext; simp [scA, aI]
  have t2 : (two A).2 = 1 := rfl
  have hS1 : ∀ (g : FiniteAdelicGLAwayFrom₂ n S) (v : Pl E), v ∈ S → cp v g.1 = 1 := fun g v hv => by
    have := g.2
    simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf] at this
    exact this v hv
  refine ⟨Prod.ext ?_ (Subtype.ext ((hs E n).ext _ _ fun v => ?_)), fun w => ?_, fun w => ?_⟩
  · rw [fr.inf, (he _).1]
    refine Prod.ext (funext fun w => hR.elim w) (funext fun w => Units.ext ?_)
    have e2 : Complex.exp (Complex.log 2) = 2 := Complex.exp_log two_ne_zero
    by_cases h : A.φ (A.ix w) = AutomorphicRepresentationsGL.coE w <;> ext i j <;> simp [iI, two, scA, aI, h, e2, Matrix.diagonal_apply] <;>
      split_ifs <;> first | rfl | exact map_ofNat (starRingEnd ℂ) 2 | (apply Complex.ext <;> simp)
  · by_cases hv : v ∈ S
    · rw [hS1 _ v hv, hS1 _ v hv]
    · rw [fr.fin _ v hv, (he _).2.1 v hv, a2, t2, map_one, map_one, map_one]
  · rw [fr.ram, t2, map_one]
  · rw [(he _).2.2, a2, map_one]
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
def GeometricSideEllipticSum : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (S : Finset (Pl E))
  (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1), 0 < n → IsSplA S e →
  ∀ [LG (GA E (Fin n))] [Countable (Gam E n (Real.log 2))] (μ : Measure (GA E (Fin n))) [IsTwoSidedHaarMeasure μ]
    (D : Set (GA E (Fin n))), IsFundamentalDomain (Gam E n (Real.log 2)) D μ →
  ∀ (φ : GA E (Fin n) → ℂ), Continuous φ → ∀ (w₀ : S), (∀ g, φ g ≠ 0 → Ell ((e g).2 w₀)) →
  ∀ (ι : Finset (E[X] × ℤ)),
    (∀ (γ : GL (Fin n) E) (k : ℤ) (x : GA E (Fin n)), Irreducible γ.val.charpoly →
      φ (x⁻¹ * (rationalToAdelicGL₄ E _ γ * scA (aI (Real.log 2)) ^ k) * x) ≠ 0 → (γ.val.charpoly, k) ∈ ι) →
  ∀ (γ : ι → GL (Fin n) E), (∀ p, (γ p).val.charpoly = p.1.1) → (∀ p, Irreducible (γ p).val.charpoly) →
  ∀ (ν : ∀ p : ι, Measure (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p)))) [∀ p, LG (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p)))] [∀ p, IsTwoSidedHaarMeasure (ν p)],
    (∀ p, Integrable (fun x => φ (x⁻¹ * (rationalToAdelicGL₄ E _ (γ p) * scA (aI (Real.log 2)) ^ p.1.2) * x))
      (qm (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))).subtype (ν p) μ)) →
  ∃ Ef : ∀ p : ι, Set (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))),
    (∀ p, IsFundamentalDomain ((Gam E n (Real.log 2)).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p)))) (Ef p) (ν p) ∧
      ν p (Ef p) < ⊤) ∧
    ∫ x in D, AutomorphicKernel (Gam E n (Real.log 2)) φ x x ∂μ = ∑ p, (ν p).real (Ef p) *
      TwistedOrbitalIntegral₂ (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))).subtype (ν p) μ id (rationalToAdelicGL₄ E _ (γ p) * scA (aI (Real.log 2)) ^ p.1.2) φ
def DivisionAlgebraGeometricSide : Prop := GlB fun n E _ _ B _ _ _ A S => ∀ [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] (μ' : Measure (DivisionAlgebraAdelicUnits A)) [IsTwoSidedHaarMeasure μ']
  (D' : Set (DivisionAlgebraAdelicUnits A)), IsFundamentalDomain (RationalUnitsLattice A) D' μ' → ∀ (fr : Fr A S) (φ' : DivisionAlgebraAdelicUnits A → ℂ), Continuous φ' →
  ∀ (w₀ : S), (∀ g, φ' g ≠ 0 → IsEllipticRegularDivision w₀.1 n ((fr.e g).2 w₀)) → ∀ (ι : Finset (E[X] × ℤ)),
    (∀ (c : Bˣ) (k : ℤ) (x : DivisionAlgebraAdelicUnits A), (minpoly E c.val).natDegree = n →
      φ' (x⁻¹ * (rationalUnits A c * two A ^ k) * x) ≠ 0 → (minpoly E c.val, k) ∈ ι) →
  ∀ (b : ι → Bˣ), (∀ p, minpoly E (b p).val = p.1.1) → (∀ p, (minpoly E (b p).val).natDegree = n) →
  ∀ (T : ι → Type) [∀ p, Group (T p)] [∀ p, TopologicalSpace (T p)] [∀ p, MeasurableSpace (T p)] [∀ p, LG (T p)]
    (ν : ∀ p, Measure (T p)) [∀ p, IsTwoSidedHaarMeasure (ν p)] (i : ∀ p, T p →* DivisionAlgebraAdelicUnits A) (Λ : ∀ p, Subgroup (T p)) (Ef : ∀ p, Set (T p)),
    (∀ p, Topology.IsClosedEmbedding (i p) ∧ IsFundamentalDomain (Λ p) (Ef p) (ν p) ∧ ν p (Ef p) < ⊤ ∧
      (∀ t, (i p t)⁻¹ * (rationalUnits A (b p) * two A ^ p.1.2) * i p t = rationalUnits A (b p) * two A ^ p.1.2) ∧
      (∀ z, z ∈ (Λ p).map (i p) ↔ z ∈ RationalUnitsLattice A ∧
        z⁻¹ * (rationalUnits A (b p) * two A ^ p.1.2) * z = rationalUnits A (b p) * two A ^ p.1.2) ∧
      Integrable (fun x => φ' (x⁻¹ * (rationalUnits A (b p) * two A ^ p.1.2) * x)) (qm (i p) (ν p) μ')) →
    ∫ x in D', AutomorphicKernel (RationalUnitsLattice A) φ' x x ∂μ' = ∑ p, (ν p).real (Ef p) * TwistedOrbitalIntegral₂ (i p) (ν p) μ' id (rationalUnits A (b p) * two A ^ p.1.2) φ'
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI finitePlaceEmbeddingGL jC Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CommutingConjugationLemmas
theorem conj_c {G : Type} [Group G] (g z A : G) (hA : Commute A z) :
    g * z = z * g ↔ z⁻¹ * (g * A) * z = g * A := by
  have h1 : z⁻¹ * (g * A) * z = (z⁻¹ * g * z) * A := by simp only [mul_assoc, hA.eq]
  rw [h1, mul_left_inj, mul_assoc, inv_mul_eq_iff_eq_mul]
theorem conj_mv {G : Type} [Group G] (r g c A : G) (hA : Commute A r⁻¹) (h : r * g * r⁻¹ = c) :
    c * A = (r⁻¹)⁻¹ * (g * A) * r⁻¹ := by
  subst h
  simp only [inv_inv, mul_assoc]
  rw [hA.eq]
end SimpleTraceFormula.CommutingConjugationLemmas
namespace SimpleTraceFormula.JacquetLanglandsGeometricSide
open SimpleTraceFormula.ConjugacyClassInvariants SimpleTraceFormula.CommutingConjugationLemmas
theorem gsd : AdelicGroupProperties → AdelicToriProperties → GeometricSideEllipticSum := by
  intro hS hA E _ _ n S e hn he _ _ μ _ D hD φ hφ w₀ hw ι hι γ hγ hirr ν _ _ hint
  have hc : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcl := fun p => (hA E n hn).2.2.2 _ hc (γ p) (hirr p)
  choose h1 h2 hconj h4 Ef hQ hFD using hcl
  have hfin : ∀ p, ν p (Ef p) < ⊤ := fun p => by
    obtain ⟨Q, hQc, hs⟩ := hQ p
    exact (measure_mono hs).trans_lt hQc.measure_lt_top
  refine ⟨Ef, fun p => ⟨hFD p (ν p), hfin p⟩, ?_⟩
  have hmem : ∀ (x : GL (Fin n) E) (k : ℤ),
      rationalToAdelicGL₄ E _ x * scA (aI (Real.log 2)) ^ k ∈ Gam E n (Real.log 2) := fun x k =>
    Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨x, rfl⟩)
      (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ k))
  have hcz : ∀ (g z : GA E (Fin n)) (k : ℤ), z ∈ ElementCentralizer g ↔
      z⁻¹ * (g * scA (aI (Real.log 2)) ^ k) * z = g * scA (aI (Real.log 2)) ^ k := fun g z k => by
    rw [← conj_c g z _ (comm_a _ k z), Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
  exact geo (GA E (Fin n)) μ (Gam E n (Real.log 2)) D hD (MonoidHom.id _) continuous_id (fun _ h => h) φ
    hφ.measurable ι (fun p => ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))) ν (fun p => (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p))).subtype)
    (fun p => (Gam E n (Real.log 2)).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ E (Fin n) (γ p)))) Ef
    (fun p => rationalToAdelicGL₄ E _ (γ p) * scA (aI (Real.log 2)) ^ p.1.2)
    (fun p => ⟨(Set.isClosed_centralizer _).isClosedEmbedding_subtypeVal, hFD p (ν p), hfin p, hmem _ _,
      fun t => (hcz _ _ _).1 t.2,
      fun b => by
        rw [Subgroup.mem_map]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨Subgroup.mem_subgroupOf.1 ht, (hcz _ _ _).1 t.2⟩
        · rintro ⟨hb, hb2⟩
          exact ⟨⟨b, (hcz _ _ _).2 hb2⟩, Subgroup.mem_subgroupOf.2 hb, rfl⟩,
      hint p⟩)
    (fun k k' b hb h => by
      obtain ⟨e1, e2⟩ := dsg hS E n hn (γ k) (γ k') k.1.2 k'.1.2 b hb h
      exact Subtype.ext (Prod.ext (by rw [← hγ k, ← hγ k']; exact e1) e2))
    (fun g hg x hx => by
      obtain ⟨c, m, rfl, hi⟩ := elg hS E n S e hn he w₀ g hg x (hw _ hx)
      have hm := hι c m x hi hx
      obtain ⟨u, hu⟩ := isConj_iff.1 (hconj ⟨_, hm⟩ c (by rw [hγ ⟨_, hm⟩]))
      have hu' := congrArg (rationalToAdelicGL₄ E (Fin n)) hu
      rw [map_mul, map_mul, map_inv] at hu'
      exact ⟨⟨_, hm⟩, (rationalToAdelicGL₄ E _ u)⁻¹, Subgroup.inv_mem _ (Subgroup.mem_sup_left ⟨u, rfl⟩),
        conj_mv _ _ _ _ (comm_a _ m _) hu'⟩)
end SimpleTraceFormula.JacquetLanglandsGeometricSide
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
noncomputable section
namespace SimpleTraceFormula.DivisionTraceFormulaBridge
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {B : Type} [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] (A : UnitaryTraceComparison.Arch n (E := E) B)
theorem hb : DivisionAlgebraAdelicUnits (Arch.of A) = UnitaryTraceComparison.AdelicAlgebraUnits A := rfl
theorem rationalUnits_of_eq : rationalUnits (Arch.of A) = UnitaryTraceComparison.rationalToAdelicUnits A := rfl
theorem two_eq : two (Arch.of A) = UnitaryTraceComparison.two A := rfl
theorem gam_eq : RationalUnitsLattice (Arch.of A) = UnitaryTraceComparison.Gam A := rfl
theorem localUnitsProj_eq (w : Pl E) : prB (E := E) (B := B) w = UnitaryTraceComparison.prF w := rfl
theorem archimedeanInclusion_of_eq (g : A.I → GL (Fin n) ℂ) : ((iI (Arch.of A) g, 1) : AutomorphicRepresentationsGL.GA E (Fin n)) = UnitaryTraceComparison.iA A g := rfl
theorem isLocalComponentSplit_iff (σ : Submodule ℂ (UnitaryTraceComparison.AdelicAlgebraUnits A → ℂ)) {w : Pl E} (ψ : Spl B n w) (ρ : Rp (GLv (Fin n) w)) :
    IsLocalComponentSplit (A := Arch.of A) σ ψ ρ ↔ UnitaryTraceComparison.IsLocalComponentSplitPlace σ ψ ρ := Iff.rfl
theorem isLocalComponentDivision_iff (σ : Submodule ℂ (UnitaryTraceComparison.AdelicAlgebraUnits A → ℂ)) (w : Pl E) {d : ℕ} (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ) :
    IsLocalComponentDivision (A := Arch.of A) σ w r ↔ UnitaryTraceComparison.IsFiniteDimLocalComponent σ w r := Iff.rfl
theorem off_iff (μ : Measure (UnitaryTraceComparison.AdelicAlgebraUnits A)) (D : Set (UnitaryTraceComparison.AdelicAlgebraUnits A)) (σ : Submodule ℂ (UnitaryTraceComparison.AdelicAlgebraUnits A → ℂ)) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin n)) :
    Off (A := Arch.of A) μ D σ Pi ↔ (∀ (w : Pl E) (ψ : Spl B n w), ∃ ρ, UnitaryTraceComparison.IsLocalComponentSplitPlace σ ψ ρ ∧ Pi.IsLoc w ρ) ∧
      ∃ X, UnitaryTraceComparison.IsArchimedeanComponent μ D σ X ∧ UnitaryTraceComparison.ArchGL A Pi X := Iff.rfl
end SimpleTraceFormula.DivisionTraceFormulaBridge
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
def wh (δ r : ℝ) : ℝ := Real.exp (-r) * wf δ r
theorem continuous_wh (δ : ℝ) : Continuous (wh δ) := (Real.continuous_exp.comp continuous_neg).mul (wf_cont δ)
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m₀ : Measure G} [IsTwoSidedHaarMeasure m₀]
theorem Op_norm (π : LocalHarmonicAnalysis.UnitaryContinuousRep G) (a : G → ℂ) : ‖Op π m₀ a‖ ≤ ∫ g, ‖a g‖ ∂m₀ := by
  by_cases h : Integrable a m₀
  · refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) fun v => ?_
    rw [SimpleTraceFormulaKernel.Op_eq π h, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (h.norm.mul_const _) (.of_forall fun x => by
      rw [norm_smul, LinearIsometryEquiv.norm_map])
  · simp only [Op, dif_neg h, norm_zero]; exact integral_nonneg fun _ => norm_nonneg _
theorem int_of_on {a b : G → ℂ} {s : Set G} (ha : IntegrableOn a s m₀) (hb : Continuous b) {C : ℝ}
    (hC : ∀ g, ‖b g‖ ≤ C) (h0 : ∀ g, g ∉ s → b g = 0) : Integrable (fun g => a g * b g) m₀ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := s) ?_ fun g (hg : g ∉ s) => by simp [h0 g hg]
  exact ha.mul_bdd hb.aestronglyMeasurable.restrict (.of_forall fun g => hC g)
theorem F0_ne (X : SymplecticTransfer.URep G) {u₀ : X.E} (hu : u₀ ≠ 0) {Φ : G → ℂ} (hc : Continuous Φ)
    (hre : ∀ g, 0 ≤ (Φ g).re ∧ (Φ g).im = 0) (h1 : Φ 1 ≠ 0) {ℓ : G → ℝ} (hℓ : Continuous ℓ) (hℓ1 : ℓ 1 = 0)
    {δ : ℝ} (hδ : 0 < δ) (hU : ∀ g, Φ g ≠ 0 → |ℓ g| < δ → ‖X.ρ g u₀ - u₀‖ < ‖u₀‖ / 2)
    (hi : Integrable (fun g => Φ g * (wf δ (ℓ g) : ℂ)) m₀) : Op (LocalHarmonicAnalysis.ur X) m₀ (fun g => Φ g * (wf δ (ℓ g) : ℂ)) ≠ 0 := by
  intro h0
  set a : G → ℝ := fun g => (Φ g).re * wf δ (ℓ g)
  have ea : (fun g => Φ g * (wf δ (ℓ g) : ℂ)) = fun g => ((a g : ℝ) : ℂ) := funext fun g => by
    simp only [a]; push_cast
    congr 1; exact Complex.ext rfl (by simp [(hre g).2])
  rw [ea] at h0 hi
  have ha : Integrable a m₀ := by simpa using hi.re
  have ca : Continuous a := (Complex.continuous_re.comp hc).mul ((wf_cont δ).comp hℓ)
  have a0 : ∀ g, 0 ≤ a g := fun g => mul_nonneg (hre g).1 (wf_nonneg _ _)
  have a1 : 0 < a 1 := by
    simp only [a, hℓ1, wf_zero hδ, mul_one]
    refine lt_of_le_of_ne (hre 1).1 fun e => h1 (Complex.ext e.symm (hre 1).2)
  have ipos : 0 < ∫ g, a g ∂m₀ := (integral_pos_iff_support_of_nonneg a0 ha).2
    (ca.isOpen_support.measure_pos m₀ ⟨1, a1.ne'⟩)
  have hv := congrArg (fun T : (LocalHarmonicAnalysis.ur X).E →L[ℂ] (LocalHarmonicAnalysis.ur X).E => T u₀) h0
  simp only [ContinuousLinearMap.zero_apply] at hv
  rw [SimpleTraceFormulaKernel.Op_eq _ hi] at hv
  have hint := (LocalHarmonicAnalysis.ur X).op_int hi u₀
  have key : (inner ℂ u₀ (∫ g, ((a g : ℝ) : ℂ) • (LocalHarmonicAnalysis.ur X).ρ g u₀ ∂m₀)).re =
      ∫ g, a g * (inner ℂ u₀ (X.ρ g u₀)).re ∂m₀ := by
    rw [← integral_inner hint]
    have hre' := Complex.reCLM.integral_comp_comm (hint.const_inner u₀)
    simp only [Complex.reCLM_apply] at hre'
    rw [← hre']
    refine integral_congr_ae (.of_forall fun g => ?_)
    show (inner ℂ u₀ (((a g : ℝ) : ℂ) • X.ρ g u₀)).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul]
  rw [hv, inner_zero_right, Complex.zero_re] at key
  have lb : ∀ g, a g * (‖u₀‖ ^ 2 / 2) ≤ a g * (inner ℂ u₀ (X.ρ g u₀)).re := fun g => by
    by_cases hg : a g = 0
    · simp [hg]
    have hΦ : Φ g ≠ 0 := fun e => hg (by simp [a, e])
    have hw : wf δ (ℓ g) ≠ 0 := fun e => hg (by simp [a, e])
    have hd := hU g hΦ (wf_supp hδ hw)
    refine mul_le_mul_of_nonneg_left ?_ (a0 g)
    have e1 : (inner ℂ u₀ (X.ρ g u₀)).re = ‖u₀‖ ^ 2 + (inner ℂ u₀ (X.ρ g u₀ - u₀)).re := by
      have h2 : (inner ℂ u₀ u₀).re = ‖u₀‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u₀
      rw [inner_sub_right, Complex.sub_re, h2]; ring
    have e2 := (Complex.abs_re_le_norm (inner ℂ u₀ (X.ρ g u₀ - u₀))).trans (norm_inner_le_norm u₀ _)
    have e3 : ‖u₀‖ * ‖X.ρ g u₀ - u₀‖ ≤ ‖u₀‖ * (‖u₀‖ / 2) := mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)
    rw [abs_le] at e2
    nlinarith [e2.1]
  have := integral_mono (ha.mul_const _) ?_ lb
  · rw [integral_mul_const, ← key] at this
    have hn : 0 < ‖u₀‖ ^ 2 / 2 := by positivity
    nlinarith [mul_pos ipos hn]
  · refine (ha.mul_const (‖u₀‖ ^ 2)).mono' ?_ (.of_forall fun g => ?_)
    · exact ha.1.mul (Complex.continuous_re.comp (continuous_const.inner (X.cont u₀))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (a0 g)]
      refine mul_le_mul_of_nonneg_left ?_ (a0 g)
      refine (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [LinearIsometryEquiv.norm_map, sq]
theorem G_bd (X : SymplecticTransfer.URep G) {Φ' : G → ℂ} {ℓ : G → ℝ} {δ : ℝ} (hδ : 0 < δ) {σ₀ : ℝ}
    (hσ : ∀ σ ≥ σ₀, Integrable (fun g => Φ' g * (Real.exp (-(σ * ℓ g)) : ℂ)) m₀) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ C, ∀ t, ‖Op (LocalHarmonicAnalysis.ur X) m₀ (fun g => Φ' g * (wh δ (ℓ g + t) : ℂ))‖ ≤ C * Real.exp (-(N * t)) := by
  refine ⟨max σ₀ 0, fun N hN => ?_⟩
  have hN0 : 0 ≤ N := (le_max_right _ _).trans hN
  have hi := hσ N ((le_max_left _ _).trans hN)
  refine ⟨Real.exp δ * Real.exp (N * δ) * ∫ g, ‖Φ' g * (Real.exp (-(N * ℓ g)) : ℂ)‖ ∂m₀, fun t => ?_⟩
  refine (Op_norm _ _).trans ?_
  have pt : ∀ g, ‖Φ' g * (wh δ (ℓ g + t) : ℂ)‖ ≤ Real.exp δ * Real.exp (N * δ) * Real.exp (-(N * t)) *
      ‖Φ' g * (Real.exp (-(N * ℓ g)) : ℂ)‖ := fun g => by
    by_cases hw : wf δ (ℓ g + t) = 0
    · simp only [wh, hw, mul_zero, Complex.ofReal_zero, norm_zero]; positivity
    have hr := wf_supp hδ hw
    rw [abs_lt] at hr
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : ‖(wh δ (ℓ g + t))‖ ≤ Real.exp δ := by
      rw [wh, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (wf_nonneg _ _)]
      calc Real.exp (-(ℓ g + t)) * wf δ (ℓ g + t) ≤ Real.exp δ * 1 :=
            mul_le_mul (Real.exp_le_exp.2 (by linarith)) (wf_le hδ _) (wf_nonneg _ _) (Real.exp_pos _).le
        _ = _ := mul_one _
    have h2 : 1 ≤ Real.exp (N * δ) * Real.exp (-(N * t)) * Real.exp (-(N * ℓ g)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖Φ' g‖ * ‖wh δ (ℓ g + t)‖ ≤ ‖Φ' g‖ * Real.exp δ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ ‖Φ' g‖ * Real.exp δ * (Real.exp (N * δ) * Real.exp (-(N * t)) * Real.exp (-(N * ℓ g))) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = _ := by ring
  calc ∫ g, ‖Φ' g * (wh δ (ℓ g + t) : ℂ)‖ ∂m₀ ≤ ∫ g, Real.exp δ * Real.exp (N * δ) * Real.exp (-(N * t)) *
        ‖Φ' g * (Real.exp (-(N * ℓ g)) : ℂ)‖ ∂m₀ :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.norm.const_mul _) (.of_forall pt)
    _ = _ := by rw [integral_const_mul]; ring
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
open BoundedConductorFiniteness
theorem summable_pi_prod {ι : Type} [Fintype ι] (a : ι → ℤ → ℝ) (h0 : ∀ i j, 0 ≤ a i j) (hs : ∀ i, Summable (a i)) :
    Summable (fun k : ι → ℤ => ∏ i, a i (k i)) := by
  refine summable_of_sum_le (c := ∏ i, ∑' j, a i j) (fun k => Finset.prod_nonneg fun i _ => h0 _ _) fun t => ?_
  calc ∑ k ∈ t, ∏ i, a i (k i) ≤ ∑ k ∈ Fintype.piFinset (fun i => t.image fun k => k i), ∏ i, a i (k i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hk)
          (fun k _ _ => Finset.prod_nonneg fun i _ => h0 _ _)
    _ = ∏ i, ∑ j ∈ t.image (fun k => k i), a i j := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' j, a i j := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => h0 _ _)
          fun i _ => (hs i).sum_le_tsum _ (fun j _ => h0 _ _)
theorem geo_sum {q σ C : ℝ} (hq : 1 < q) (hσ : 0 < σ) (k₀ : ℤ) :
    Summable (fun j : ℤ => if k₀ ≤ j then C * Real.exp (-(σ * (j * Real.log q))) else 0) := by
  have hl := Real.log_pos hq
  have hr : Real.exp (-(σ * Real.log q)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left |C|) fun n => ?_
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, Int.cast_natCast,
        show -(σ * ((n : ℝ) * Real.log q)) = n * (-(σ * Real.log q)) by ring, Real.exp_nat_mul]
    · simp only [norm_zero]; positivity
  · refine summable_of_ne_finset_zero (s := Finset.range (k₀.natAbs + 1)) fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [if_neg]
    intro h
    have : (n : ℤ) ≤ -k₀ := by linarith
    have : -k₀ ≤ (k₀.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs k₀
    omega
theorem norm_mul_wh_le_exp {δ N t r : ℝ} (hδ : 0 < δ) (hN : 0 ≤ N) (z : ℂ) : ‖z * (wh δ (r + t) : ℂ)‖ ≤
    Real.exp δ * Real.exp (N * δ) * Real.exp (-(N * t)) * ‖z * (Real.exp (-(N * r)) : ℂ)‖ := by
  by_cases hw : wf δ (r + t) = 0
  · simp only [wh, hw, mul_zero, Complex.ofReal_zero, norm_zero]; positivity
  have hr := wf_supp hδ hw
  rw [abs_lt] at hr
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖(wh δ (r + t))‖ ≤ Real.exp δ := by
    rw [wh, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (wf_nonneg _ _)]
    calc Real.exp (-(r + t)) * wf δ (r + t) ≤ Real.exp δ * 1 :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) (wf_le hδ _) (wf_nonneg _ _) (Real.exp_pos _).le
      _ = _ := mul_one _
  have h2 : 1 ≤ Real.exp (N * δ) * Real.exp (-(N * t)) * Real.exp (-(N * r)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  calc ‖z‖ * ‖wh δ (r + t)‖ ≤ ‖z‖ * Real.exp δ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ ‖z‖ * Real.exp δ * (Real.exp (N * δ) * Real.exp (-(N * t)) * Real.exp (-(N * r))) :=
        le_mul_of_one_le_right (by positivity) h2
    _ = _ := by ring
section G
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m₀ : Measure G}
theorem integral_norm_mul_wh_le {Φ' : G → ℂ} {ℓ : G → ℝ} (hΦ : Continuous Φ') (hℓ : Continuous ℓ) {δ N : ℝ} (hδ : 0 < δ) (hN : 0 ≤ N)
    (hi : Integrable (fun g => Φ' g * (Real.exp (-(N * ℓ g)) : ℂ)) m₀) (t : ℝ) :
    Integrable (fun g => Φ' g * (wh δ (ℓ g + t) : ℂ)) m₀ ∧ ∫ g, ‖Φ' g * (wh δ (ℓ g + t) : ℂ)‖ ∂m₀ ≤
      Real.exp δ * Real.exp (N * δ) * Real.exp (-(N * t)) * ∫ g, ‖Φ' g * (Real.exp (-(N * ℓ g)) : ℂ)‖ ∂m₀ := by
  have hb : Integrable (fun g => Real.exp δ * Real.exp (N * δ) * Real.exp (-(N * t)) *
      ‖Φ' g * (Real.exp (-(N * ℓ g)) : ℂ)‖) m₀ := hi.norm.const_mul _
  refine ⟨hb.mono' ?_ (.of_forall fun g => norm_mul_wh_le_exp hδ hN _), ?_⟩
  · exact (hΦ.mul (Complex.continuous_ofReal.comp ((continuous_wh δ).comp (hℓ.add continuous_const)))).aestronglyMeasurable
  · calc ∫ g, ‖Φ' g * (wh δ (ℓ g + t) : ℂ)‖ ∂m₀ ≤ _ :=
          integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hb (.of_forall fun g => norm_mul_wh_le_exp hδ hN _)
      _ = _ := by rw [integral_const_mul]
end G
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)}
theorem z_split (f : Fr A S) (z : DivisionAlgebraAdelicUnits A) : z = f.j (f.e z).1 * jS f (f.e z).2 := by
  have : f.j (f.e z).1 * jS f (f.e z).2 = f.e.symm ((f.e z).1, 1) * f.e.symm (1, (f.e z).2) := rfl
  rw [this, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]; simp
theorem ab_split (f : Fr A S) (ab : DivisionAlgebraAdelicUnits A →* ℝ) (z : DivisionAlgebraAdelicUnits A) : ab z = ab (f.j (f.e z).1) * ab (jS f (f.e z).2) := by
  conv_lhs => rw [z_split f z]
  exact map_mul _ _ _
end glob
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
open BoundedConductorFiniteness
theorem int_single {α ι : Type} [MeasurableSpace α] {μ : Measure α} [Countable ι] {F : ι → α → ℂ}
    (hF : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) {g : α → ℂ}
    (hgm : AEStronglyMeasurable g μ) (hg : ∀ x, ∃ i, g x = F i x) : Integrable g μ := by
  refine ⟨hgm, ?_⟩
  have h1 : ∫⁻ a, ‖g a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ := lintegral_mono fun a => by
    obtain ⟨i, hi⟩ := hg a
    rw [hi]; exact ENNReal.le_tsum (f := fun i => ‖F i a‖ₑ) i
  rw [lintegral_tsum fun i => (hF i).1.enorm] at h1
  have (i : ι) : ∫⁻ a, ‖F i a‖ₑ ∂μ = ‖∫ a, ‖F i a‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hF i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun a ↦ norm_nonneg (F i a)))]
    simp only [coe_nnnorm]
  rw [funext this] at h1
  exact h1.trans_lt (lt_top_iff_ne_top.2 (ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hs.abs))
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [LG (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)] [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ]
  (f : Fr A S) {μ' : Measure (DivisionAlgebraAdelicUnits A)} {m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} {ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ}
  [SigmaFinite m₀] [∀ w, SigmaFinite (ν w)]
theorem e_emb : MeasurableEmbedding f.e := f.e.toHomeomorph.measurableEmbedding
theorem prod_int (hmap : μ'.map f.e = m₀.prod (Measure.pi ν)) {α : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ}
    {β : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ} (hα : Integrable α m₀) (hβ : ∀ w, Integrable (β w) (ν w)) :
    Integrable (fun z => α (f.e z).1 * ∏ w, β w ((f.e z).2 w)) μ' ∧
      ∫ z, ‖α (f.e z).1 * ∏ w, β w ((f.e z).2 w)‖ ∂μ' = (∫ g, ‖α g‖ ∂m₀) * ∏ w, ∫ x, ‖β w x‖ ∂(ν w) := by
  have hp : Integrable (fun p : (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, (LocalAlgebraAt B w.1)ˣ => α p.1 * ∏ w, β w (p.2 w))
      (m₀.prod (Measure.pi ν)) := hα.mul_prod (Integrable.fintype_prod_dep hβ)
  constructor
  · have := ((e_emb f).integrable_map_iff (g := fun p : (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, (LocalAlgebraAt B w.1)ˣ =>
      α p.1 * ∏ w, β w (p.2 w))).1 (hmap ▸ hp)
    exact this
  · rw [show ∫ z, ‖α (f.e z).1 * ∏ w, β w ((f.e z).2 w)‖ ∂μ' =
        ∫ z, (fun p : (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, (LocalAlgebraAt B w.1)ˣ => ‖α p.1‖ * ∏ w, ‖β w (p.2 w)‖) (f.e z) ∂μ' from
        integral_congr_ae (.of_forall fun z => by simp [norm_prod])]
    have := (e_emb f).integral_map (μ := μ') (fun p : (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, (LocalAlgebraAt B w.1)ˣ => ‖α p.1‖ * ∏ w, ‖β w (p.2 w)‖)
    rw [← this, hmap, integral_prod_mul (L := ℝ) (fun g => ‖α g‖) (fun x : (∀ w : S, (LocalAlgebraAt B w.1)ˣ) => ∏ w, ‖β w (x w)‖),
      integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun w (x : (LocalAlgebraAt B w.1)ˣ) => ‖β w x‖)]
end glob
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
open BoundedConductorFiniteness
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} (f : Fr A S) (ab : DivisionAlgebraAdelicUnits A →* ℝ)
def LogResidueCardSum (k : S → ℤ) : ℝ := ∑ w, (k w : ℝ) * Real.log (SymplecticTransfer.qv w.1)
def al (Φ : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (δ s : ℝ) (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) : ℂ :=
  Φ g * (wf δ (Real.log (ab (f.j g)) + s) : ℂ)
def al' (Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (δ s : ℝ) (k : S → ℤ) (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) : ℂ :=
  (Real.exp s : ℂ) * (Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ))
def tm (ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ) (μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)) (Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ)
    (δ s : ℝ) (m : S → ℕ) (k : S → ℤ) (z : DivisionAlgebraAdelicUnits A) : ℂ :=
  al' f ab Φ' δ s k (f.e z).1 * ∏ w, auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w) ((f.e z).2 w)
variable {f ab}
theorem weighted_principalUnitTensorFunction_eq {Φ : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ} {m : S → ℕ} {δ s : ℝ}
    (hU1 : ∀ (w : S) (x : (LocalAlgebraAt B w.1)ˣ), (x : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 (m w) → nm w.1 (x : LocalAlgebraAt B w.1) = 1)
    (habS : ∀ x, ab (jS f x) = ∏ w, nm w.1 ((x w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)) (z : DivisionAlgebraAdelicUnits A) :
    φs ab δ s (PrincipalUnitTensorFunction f Φ m) z = al f ab Φ δ s (f.e z).1 *
      ∏ w, (PrincipalUnitSet w.1 (m w)).indicator 1 (((f.e z).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) := by
  simp only [φs, PrincipalUnitTensorFunction, al]
  by_cases h : ∀ w, (((f.e z).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 (m w)
  · have h1 : ab (jS f (f.e z).2) = 1 := by
      rw [habS]; exact Finset.prod_eq_one fun w _ => hU1 w _ (h w)
    rw [ab_split f ab z, h1, mul_one]; ring
  · push_neg at h
    obtain ⟨w, hw⟩ := h
    have : ∏ w, (PrincipalUnitSet w.1 (m w)).indicator (1 : LocalAlgebraAt B w.1 → ℂ) (((f.e z).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) (Set.indicator_of_notMem hw _)
    rw [this]; simp
theorem shellTerm_eq_of_norm_eq {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)} {Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ}
    {m : S → ℕ} {δ s : ℝ} (hq : ∀ w : S, 0 < SymplecticTransfer.qv w.1) (hpos : ∀ z, 0 < ab z)
    (habS : ∀ x, ab (jS f x) = ∏ w, nm w.1 ((x w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)) (z : DivisionAlgebraAdelicUnits A) (k : S → ℤ)
    (hk : ∀ w, nm w.1 (((f.e z).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) = SymplecticTransfer.qv w.1 ^ (k w)) :
    tm f ab ψ μ Φ' δ s m k z = φs' ab δ s (Pm' f ψ μ Φ' m) z := by
  have hS : ab (jS f (f.e z).2) = Real.exp (LogResidueCardSum k) := by
    rw [habS, LogResidueCardSum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hk w, ← Real.exp_log (zpow_pos (hq w) _), Real.log_zpow]
  set r := Real.log (ab (f.j (f.e z).1))
  have hz : ab z = Real.exp (r + LogResidueCardSum k) := by
    rw [ab_split f ab z, hS, Real.exp_add, Real.exp_log (hpos _)]
  have hsh : ∀ w, auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w) ((f.e z).2 w) =
      FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1) ((((f.e z).2 w)⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) := fun w => by
    simp only [auxiliaryTransform, hk w, if_true]
  simp only [tm, φs', Pm', al', wh, hsh, hz, Real.log_exp]
  rw [show r + (s + LogResidueCardSum k) = r + LogResidueCardSum k + s by ring,
    show Real.exp (-(r + LogResidueCardSum k + s)) = (Real.exp (r + LogResidueCardSum k))⁻¹ * (Real.exp s)⁻¹ by rw [Real.exp_neg, Real.exp_add, mul_inv]]
  push_cast
  field_simp
theorem shellTerm_eq_zero {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)} {Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ}
    {m : S → ℕ} {δ s : ℝ} (z : DivisionAlgebraAdelicUnits A) (k : S → ℤ)
    (hk : ¬ ∀ w, nm w.1 (((f.e z).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) = SymplecticTransfer.qv w.1 ^ (k w)) :
    tm f ab ψ μ Φ' δ s m k z = 0 := by
  push_neg at hk
  obtain ⟨w, hw⟩ := hk
  simp only [tm]
  rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp only [auxiliaryTransform, if_neg hw]), mul_zero]
end glob
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
open BoundedConductorFiniteness
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [LG (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)] [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ]
  {f : Fr A S} {ab : DivisionAlgebraAdelicUnits A →* ℝ} {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ'] {m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)}
  {ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} [SigmaFinite m₀] [∀ w, SigmaFinite (ν w)]
  {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)} {Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ}
  {m : S → ℕ} {δ s N : ℝ}
theorem integrable_summable_shellTerm (hmap : μ'.map f.e = m₀.prod (Measure.pi ν)) (hδ : 0 < δ) (hN : 0 < N) (hq : ∀ w : S, 1 < SymplecticTransfer.qv w.1)
    (hab : Continuous ab) (hpos : ∀ z, 0 < ab z) (hΦ' : Continuous Φ')
    (hσ : Integrable (fun g => Φ' g * (Real.exp (-(N * Real.log (ab (f.j g)))) : ℂ)) m₀)
    {k₀ : S → ℤ} (hk0 : ∀ w (x : (LocalAlgebraAt B w.1)ˣ), FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1) ((x⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) ≠ 0 →
      SymplecticTransfer.qv w.1 ^ (k₀ w) ≤ nm w.1 (x : LocalAlgebraAt B w.1))
    {C : S → ℝ} (hC : ∀ w k, Integrable (auxiliaryTransform w.1 (ψ w) (μ w) (m w) k) (ν w) ∧
      ∫ x, ‖auxiliaryTransform w.1 (ψ w) (μ w) (m w) k x‖ ∂(ν w) ≤ C w) :
    (∀ k, Integrable (tm f ab ψ μ Φ' δ s m k) μ') ∧ Summable (fun k => ∫ z, ‖tm f ab ψ μ Φ' δ s m k z‖ ∂μ') := by
  have hj : Continuous fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => f.j g :=
    show Continuous fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => f.e.symm (g, 1) from f.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hℓ : Continuous fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => Real.log (ab (f.j g)) := (hab.comp hj).log fun g => (hpos _).ne'
  set I := ∫ g, ‖Φ' g * (Real.exp (-(N * Real.log (ab (f.j g)))) : ℂ)‖ ∂m₀
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hal : ∀ k, Integrable (al' f ab Φ' δ s k) m₀ ∧ ∫ g, ‖al' f ab Φ' δ s k g‖ ∂m₀ ≤
      Real.exp s * (Real.exp δ * Real.exp (N * δ) * Real.exp (-(N * (s + LogResidueCardSum k))) * I) := fun k => by
    obtain ⟨h1, h2⟩ := integral_norm_mul_wh_le hΦ' hℓ hδ hN.le hσ (s + LogResidueCardSum k)
    refine ⟨h1.const_mul _, ?_⟩
    have e : (fun g => ‖al' f ab Φ' δ s k g‖) = fun g => Real.exp s *
        ‖Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ)‖ := funext fun g => by
      rw [al', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [e, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hz : ∀ w k, k < k₀ w → ∀ x, auxiliaryTransform w.1 (ψ w) (μ w) (m w) k x = 0 := by
    intro w k hk x
    simp only [auxiliaryTransform]
    split_ifs with h
    · by_contra hne
      have := hk0 w x hne
      rw [h] at this
      have := (zpow_le_zpow_iff_right₀ (hq w)).1 this
      omega
    · rfl
  set a : S → ℤ → ℝ := fun w j => if k₀ w ≤ j then max (C w) 0 * Real.exp (-(N * (j * Real.log (SymplecticTransfer.qv w.1)))) else 0
  have a0 : ∀ w j, 0 ≤ a w j := fun w j => by
    simp only [a]; split_ifs
    · exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · exact le_rfl
  have hsum : Summable fun k : S → ℤ => ∏ w, a w (k w) :=
    summable_pi_prod a a0 fun w => geo_sum (hq w) hN (k₀ w)
  have hprod := fun k => prod_int f hmap (hal k).1 (fun w => (hC w (k w)).1)
  refine ⟨fun k => (hprod k).1, ?_⟩
  set K := Real.exp s * (Real.exp δ * Real.exp (N * δ) * Real.exp (-(N * s)) * I)
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) (hsum.mul_left K)
  show ∫ z, ‖al' f ab Φ' δ s k (f.e z).1 * ∏ w, auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w) ((f.e z).2 w)‖ ∂μ' ≤ _
  rw [(hprod k).2]
  have hL : Real.exp (-(N * (s + LogResidueCardSum k))) = Real.exp (-(N * s)) *
      ∏ w, Real.exp (-(N * ((k w : ℝ) * Real.log (SymplecticTransfer.qv w.1)))) := by
    rw [← Real.exp_sum, ← Real.exp_add, LogResidueCardSum]; congr 1; rw [mul_add, Finset.mul_sum, neg_add, Finset.sum_neg_distrib]
  have hsh : ∏ w, ∫ x, ‖auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w) x‖ ∂(ν w) ≤ ∏ w, (if k₀ w ≤ k w then max (C w) 0 else 0) :=
    Finset.prod_le_prod₀ (fun w _ => integral_nonneg fun _ => norm_nonneg _) fun w _ => by
      split_ifs with h
      · exact (hC w (k w)).2.trans (le_max_left _ _)
      · rw [integral_eq_zero_of_ae (.of_forall fun x => by simp [hz w (k w) (by omega) x])]
  have ha : ∏ w, a w (k w) = (∏ w, Real.exp (-(N * ((k w : ℝ) * Real.log (SymplecticTransfer.qv w.1))))) *
      ∏ w, (if k₀ w ≤ k w then max (C w) 0 else 0) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [a]; split_ifs <;> ring
  calc (∫ g, ‖al' f ab Φ' δ s k g‖ ∂m₀) * ∏ w, ∫ x, ‖auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w) x‖ ∂(ν w)
      ≤ (Real.exp s * (Real.exp δ * Real.exp (N * δ) * Real.exp (-(N * (s + LogResidueCardSum k))) * I)) *
          ∏ w, (if k₀ w ≤ k w then max (C w) 0 else 0) :=
        mul_le_mul (hal k).2 hsh (Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
          (by positivity)
    _ = K * ∏ w, a w (k w) := by rw [ha, hL]; ring
theorem integratedOperator_dual_eq_sum_shellTerm (π : LocalHarmonicAnalysis.UnitaryContinuousRep (DivisionAlgebraAdelicUnits A)) (hmap : μ'.map f.e = m₀.prod (Measure.pi ν)) (hδ : 0 < δ) (hN : 0 < N)
    (hq : ∀ w : S, 1 < SymplecticTransfer.qv w.1) (hab : Continuous ab) (hpos : ∀ z, 0 < ab z) (hΦ' : Continuous Φ')
    (hσ : Integrable (fun g => Φ' g * (Real.exp (-(N * Real.log (ab (f.j g)))) : ℂ)) m₀)
    {k₀ : S → ℤ} (hk0 : ∀ w (x : (LocalAlgebraAt B w.1)ˣ), FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1) ((x⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) ≠ 0 →
      SymplecticTransfer.qv w.1 ^ (k₀ w) ≤ nm w.1 (x : LocalAlgebraAt B w.1))
    {C : S → ℝ} (hC : ∀ w k, Integrable (auxiliaryTransform w.1 (ψ w) (μ w) (m w) k) (ν w) ∧
      ∫ x, ‖auxiliaryTransform w.1 (ψ w) (μ w) (m w) k x‖ ∂(ν w) ≤ C w)
    (hsh : ∀ (w : S) (x : (LocalAlgebraAt B w.1)ˣ), ∃ k : ℤ, nm w.1 (x : LocalAlgebraAt B w.1) = SymplecticTransfer.qv w.1 ^ k)
    (habS : ∀ x, ab (jS f x) = ∏ w, nm w.1 ((x w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1))
    (hcont : Continuous (φs' ab δ s (Pm' f ψ μ Φ' m))) (v : π.E) :
    Integrable (φs' ab δ s (Pm' f ψ μ Φ' m)) μ' ∧
      HasSum (fun k => Op π μ' (tm f ab ψ μ Φ' δ s m k) v) (Op π μ' (φs' ab δ s (Pm' f ψ μ Φ' m)) v) := by
  obtain ⟨hi, hs⟩ := integrable_summable_shellTerm hmap hδ hN hq hab hpos hΦ' hσ hk0 hC
  have hq0 : ∀ w : S, 0 < SymplecticTransfer.qv w.1 := fun w => zero_lt_one.trans (hq w)
  have hex : ∀ z : DivisionAlgebraAdelicUnits A, ∃ k : S → ℤ, ∀ w, nm w.1 (((f.e z).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) = SymplecticTransfer.qv w.1 ^ (k w) :=
    fun z => ⟨fun w => (hsh w ((f.e z).2 w)).choose, fun w => (hsh w ((f.e z).2 w)).choose_spec⟩
  have hφ : Integrable (φs' ab δ s (Pm' f ψ μ Φ' m)) μ' := int_single hi hs hcont.aestronglyMeasurable fun z => by
    obtain ⟨k, hk⟩ := hex z
    exact ⟨k, (shellTerm_eq_of_norm_eq hq0 hpos habS z k hk).symm⟩
  refine ⟨hφ, ?_⟩
  have hF : ∀ k, Integrable (fun z => tm f ab ψ μ Φ' δ s m k z • π.ρ z v) μ' := fun k => π.op_int (hi k) v
  have hFs : Summable fun k => ∫ z, ‖tm f ab ψ μ Φ' δ s m k z • π.ρ z v‖ ∂μ' := by
    simp_rw [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const]; exact hs.mul_right _
  have := hasSum_integral_of_summable_integral_norm hF hFs
  simp only [← SimpleTraceFormulaKernel.Op_eq π (hi _)] at this
  convert this using 1
  rw [SimpleTraceFormulaKernel.Op_eq π hφ]
  refine integral_congr_ae (.of_forall fun z => ?_)
  obtain ⟨k, hk⟩ := hex z
  show _ = ∑' k', tm f ab ψ μ Φ' δ s m k' z • π.ρ z v
  rw [tsum_eq_single k fun k' hk' => by
    rw [shellTerm_eq_zero z k' fun h => hk' (funext fun w => zpow_right_injective₀ (hq0 w) (hq w).ne' ((h w).symm.trans (hk w))), zero_smul]]
  rw [shellTerm_eq_of_norm_eq hq0 hpos habS z k hk]
end glob
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open scoped NumberField Topology Classical InnerProductSpace
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
open BoundedConductorFiniteness
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') {f : Fr A S} [LG (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)]
  [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ] {ab : DivisionAlgebraAdelicUnits A →* ℝ} {m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} [IsTwoSidedHaarMeasure m₀]
  {ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} [∀ w, SigmaFinite (ν w)]
  {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)} {Φ Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ}
  {m : S → ℕ} {δ N : ℝ}
theorem j_cont : Continuous fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => f.j g :=
  show Continuous fun g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S => f.e.symm (g, 1) from f.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem continuous_integrable_weightedFactor (hab : Continuous ab) (hpos : ∀ z, 0 < ab z) (hΦ : Continuous Φ) (hδ : 0 < δ)
    (hint : ∀ c d, 0 < c → IntegrableOn Φ {g | c ≤ ab (f.j g) ∧ ab (f.j g) ≤ d} m₀) (s : ℝ) :
    Continuous (al f ab Φ δ s) ∧ Integrable (al f ab Φ δ s) m₀ := by
  have hℓj : Continuous fun g => Real.log (ab (f.j g)) := (hab.comp j_cont).log fun g => (hpos _).ne'
  have hb : Continuous fun g => (wf δ (Real.log (ab (f.j g)) + s) : ℂ) :=
    Complex.continuous_ofReal.comp ((wf_cont δ).comp (hℓj.add continuous_const))
  refine ⟨hΦ.mul hb, int_of_on (hint (Real.exp (-s - δ)) (Real.exp (-s + δ)) (Real.exp_pos _)) hb (C := 1)
    (fun g => by rw [Complex.norm_real, Real.norm_of_nonneg (wf_nonneg _ _)]; exact wf_le hδ _) fun g hg => ?_⟩
  by_contra h
  have h' : wf δ (Real.log (ab (f.j g)) + s) ≠ 0 := fun e => h (by simp [e])
  have := wf_supp hδ h'
  rw [abs_lt] at this
  refine hg ⟨?_, ?_⟩
  · rw [← Real.exp_log (hpos (f.j g))]; exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.exp_log (hpos (f.j g))]; exact Real.exp_le_exp.2 (by linarith)
end glob
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open scoped NumberField Topology Classical InnerProductSpace
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
open BoundedConductorFiniteness
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') {f : Fr A S} [LG (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)]
  [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ] {ab : DivisionAlgebraAdelicUnits A →* ℝ} {m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} [IsTwoSidedHaarMeasure m₀]
  {ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} [∀ w, SigmaFinite (ν w)]
  {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)} {Φ Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ}
  {m : S → ℕ} {δ N : ℝ}
theorem measurable_shf {w : S} {k : ℤ} (hFT : Continuous (FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1)))
    (hnm : Continuous fun x : (LocalAlgebraAt B w.1)ˣ => nm w.1 (x : LocalAlgebraAt B w.1)) : Measurable (auxiliaryTransform w.1 (ψ w) (μ w) (m w) k) := by
  have h1 : MeasurableSet {x : (LocalAlgebraAt B w.1)ˣ | nm w.1 (x : LocalAlgebraAt B w.1) = SymplecticTransfer.qv w.1 ^ k} :=
    hnm.measurable (measurableSet_singleton _)
  have hc : Continuous fun x : (LocalAlgebraAt B w.1)ˣ => FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1) ((x⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) :=
    hFT.comp (Units.continuous_val.comp continuous_inv)
  have h2 : Measurable fun x : (LocalAlgebraAt B w.1)ˣ => FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1) ((x⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) :=
    hc.measurable
  have e : auxiliaryTransform w.1 (ψ w) (μ w) (m w) k = {x : (LocalAlgebraAt B w.1)ˣ | nm w.1 (x : LocalAlgebraAt B w.1) = SymplecticTransfer.qv w.1 ^ k}.indicator
      (fun x : (LocalAlgebraAt B w.1)ˣ => FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1) ((x⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1)) := by
    funext x; simp only [auxiliaryTransform, Set.indicator_apply, Set.mem_setOf_eq]
  rw [e]; exact h2.indicator h1
theorem integratedOperator_shellTerm_apply (X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) (T : X.E →L[ℂ] (LC ∅ hD').E)
    (spl' : ∀ (α : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (β : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ), Measurable α → Integrable α m₀ →
      (∀ w, Measurable (β w) ∧ Integrable (β w) (ν w)) → ∀ u,
      Op (LC ∅ hD') μ' (fun z => α (f.e z).1 * ∏ w, β w ((f.e z).2 w)) (T u) =
        ProductConvolutionAction hD' f ν β (T (∫ g, α g • X.ρ g u ∂m₀)))
    {s : ℝ} {k : S → ℤ} (hh : Integrable (fun g => Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ)) m₀)
    (hc : Continuous (al' f ab Φ' δ s k)) (shm : ∀ w, Measurable (auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w)))
    (shi : ∀ w, Integrable (auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w)) (ν w)) (u : X.E) :
    Op (LC ∅ hD') μ' (tm f ab ψ μ Φ' δ s m k) (T ((((Real.exp (-s) : ℝ) : ℂ)) • u)) =
      ProductConvolutionAction hD' f ν (fun w => auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w))
        (T (Op (LocalHarmonicAnalysis.ur X) m₀ (fun g => Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ)) u)) := by
  have hal' : Integrable (al' f ab Φ' δ s k) m₀ := hh.const_mul _
  have := spl' (al' f ab Φ' δ s k) (fun w => auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w)) hc.measurable hal'
    (fun w => ⟨shm w, shi w⟩) ((((Real.exp (-s) : ℝ) : ℂ)) • u)
  have hv : ∫ g, al' f ab Φ' δ s k g • X.ρ g ((((Real.exp (-s) : ℝ) : ℂ)) • u) ∂m₀ =
      Op (LocalHarmonicAnalysis.ur X) m₀ (fun g => Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ)) u := by
    rw [SimpleTraceFormulaKernel.Op_eq _ hh]
    refine integral_congr_ae (.of_forall fun g => ?_)
    show al' f ab Φ' δ s k g • X.ρ g ((((Real.exp (-s) : ℝ) : ℂ)) • u) =
      (Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ)) • X.ρ g u
    rw [map_smul, smul_smul, al']
    congr 1
    rw [mul_comm, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  rw [hv] at this
  exact this
end glob
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
section
open scoped NumberField Topology Classical InnerProductSpace
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.PoissonOperatorIdentity
open BoundedConductorFiniteness
section glob
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ']
  {D' : Set (DivisionAlgebraAdelicUnits A)} (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') {f : Fr A S} [LG (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)]
  [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ] {ab : DivisionAlgebraAdelicUnits A →* ℝ} {m₀ : Measure (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} [IsTwoSidedHaarMeasure m₀]
  {ν : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} [∀ w, SigmaFinite (ν w)]
  {ψ : ∀ w : S, AddChar (LocalAlgebraAt B w.1) ℂ} {μ : ∀ w : S, Measure (LocalAlgebraAt B w.1)} {Φ Φ' : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ}
  {m : S → ℕ} {δ N : ℝ}
set_option maxHeartbeats 1000000 in
theorem core (ker : KernelDifferenceOperator) (zer : IntertwinerOrthogonalFixedVectors) (X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) {T : X.E →L[ℂ] (LC ∅ hD').E}
    (hT : T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j)
    (spl' : ∀ (α : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S → ℂ) (β : ∀ w : S, (LocalAlgebraAt B w.1)ˣ → ℂ), Measurable α → Integrable α m₀ →
      (∀ w, Measurable (β w) ∧ Integrable (β w) (ν w)) → ∀ u,
      Op (LC ∅ hD') μ' (fun z => α (f.e z).1 * ∏ w, β w ((f.e z).2 w)) (T u) =
        ProductConvolutionAction hD' f ν β (T (∫ g, α g • X.ρ g u ∂m₀)))
    (hfin : μ' D' < ⊤) (hΓ : ∀ g, g ∈ RationalUnitsLattice A ↔ ∃! p : Bˣ × ℤ, g = rationalUnits A p.1 * two A ^ p.2)
    (hab : Continuous ab) (hpos : ∀ z, 0 < ab z) (hr : ∀ ξ : Bˣ, ab (rationalUnits A ξ) = 1) (h2 : ab (two A) ≠ 1)
    (habS : ∀ x, ab (jS f x) = ∏ w, nm w.1 ((x w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1))
    (hX : ∃ g, ab (f.j g) = 1 ∧ X.ρ g ≠ 1) (hmap : μ'.map f.e = m₀.prod (Measure.pi ν))
    (hΦ : Continuous Φ) (hΦ' : Continuous Φ') (hδ : 0 < δ)
    (hint : ∀ c d, 0 < c → IntegrableOn Φ {g | c ≤ ab (f.j g) ∧ ab (f.j g) ≤ d} m₀) (hN : 0 < N)
    (hσ : Integrable (fun g => Φ' g * (Real.exp (-(N * Real.log (ab (f.j g)))) : ℂ)) m₀) {a b : ℂ}
    (hP : ∀ x y : DivisionAlgebraAdelicUnits A, Summable (fun ξ : Bˣ => PrincipalUnitTensorFunction f Φ m (x⁻¹ * rationalUnits A ξ * y)) ∧
      Summable (fun ξ : Bˣ => Pm' f ψ μ Φ' m (x⁻¹ * rationalUnits A ξ * y)) ∧
      ∑' ξ : Bˣ, PrincipalUnitTensorFunction f Φ m (x⁻¹ * rationalUnits A ξ * y) =
        ((ab (x⁻¹ * y))⁻¹ : ℂ) * ∑' ξ : Bˣ, Pm' f ψ μ Φ' m (x⁻¹ * rationalUnits A ξ * y) + a * ((ab (x⁻¹ * y))⁻¹ : ℂ) + b)
    (hq : ∀ w : S, 1 < SymplecticTransfer.qv w.1) (hsh : ∀ (w : S) (x : (LocalAlgebraAt B w.1)ˣ), ∃ k : ℤ, nm w.1 (x : LocalAlgebraAt B w.1) = SymplecticTransfer.qv w.1 ^ k)
    (hU1 : ∀ (w : S) (x : (LocalAlgebraAt B w.1)ˣ), (x : LocalAlgebraAt B w.1) ∈ PrincipalUnitSet w.1 (m w) → nm w.1 (x : LocalAlgebraAt B w.1) = 1)
    (hUm : ∀ w : S, Measurable (fun x : (LocalAlgebraAt B w.1)ˣ => (PrincipalUnitSet w.1 (m w)).indicator 1 (x : LocalAlgebraAt B w.1) : (LocalAlgebraAt B w.1)ˣ → ℂ))
    (hUi : ∀ w : S, Integrable (fun x : (LocalAlgebraAt B w.1)ˣ => (PrincipalUnitSet w.1 (m w)).indicator 1 (x : LocalAlgebraAt B w.1) : (LocalAlgebraAt B w.1)ˣ → ℂ) (ν w))
    (hFT : ∀ w : S, Continuous (FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1)))
    {k₀ : S → ℤ} (hk0 : ∀ w (x : (LocalAlgebraAt B w.1)ˣ), FT (ψ w) (μ w) ((PrincipalUnitSet w.1 (m w)).indicator 1) ((x⁻¹ : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) ≠ 0 →
      SymplecticTransfer.qv w.1 ^ (k₀ w) ≤ nm w.1 (x : LocalAlgebraAt B w.1))
    {C : S → ℝ} (hC : ∀ w k, Integrable (auxiliaryTransform w.1 (ψ w) (μ w) (m w) k) (ν w) ∧
      ∫ x, ‖auxiliaryTransform w.1 (ψ w) (μ w) (m w) k x‖ ∂(ν w) ≤ C w)
    (hnm : ∀ w : S, Continuous fun x : (LocalAlgebraAt B w.1)ˣ => nm w.1 (x : LocalAlgebraAt B w.1)) (s : ℝ) (u : X.E) :
    HasSum (fun k => ProductConvolutionAction hD' f ν (fun w => auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w))
        (T (Op (LocalHarmonicAnalysis.ur X) m₀ (fun g => Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ)) u)))
      (ProductConvolutionAction hD' f ν (fun w x => (PrincipalUnitSet w.1 (m w)).indicator 1 (x : LocalAlgebraAt B w.1))
        (T ((((Real.exp (-s) : ℝ) : ℂ) • Op (LocalHarmonicAnalysis.ur X) m₀ (al f ab Φ δ s)) u))) := by
  set u' : X.E := ((Real.exp (-s) : ℝ) : ℂ) • u
  have hℓj : Continuous fun g => Real.log (ab (f.j g)) := (hab.comp j_cont).log fun g => (hpos _).ne'
  obtain ⟨hal_c, hal_i⟩ := continuous_integrable_weightedFactor hab hpos hΦ hδ hint s
  have hcs : ∀ c : ℂ, (((Real.exp s : ℝ) : ℂ) * c) * (((Real.exp (-s) : ℝ) : ℂ)) = c := fun c => by
    rw [mul_comm, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hφs : φs ab δ s (PrincipalUnitTensorFunction f Φ m) = fun z => al f ab Φ δ s (f.e z).1 *
      ∏ w, (PrincipalUnitSet w.1 (m w)).indicator 1 (((f.e z).2 w : (LocalAlgebraAt B w.1)ˣ) : LocalAlgebraAt B w.1) := funext (weighted_principalUnitTensorFunction_eq hU1 habS)
  have e1 : Op (LC ∅ hD') μ' (φs ab δ s (PrincipalUnitTensorFunction f Φ m)) (T u') = ProductConvolutionAction hD' f ν (fun w x => (PrincipalUnitSet w.1 (m w)).indicator 1 (x : LocalAlgebraAt B w.1))
      (T ((((Real.exp (-s) : ℝ) : ℂ) • Op (LocalHarmonicAnalysis.ur X) m₀ (al f ab Φ δ s)) u)) := by
    rw [hφs, spl' _ (fun w x => (PrincipalUnitSet w.1 (m w)).indicator 1 (x : LocalAlgebraAt B w.1)) hal_c.measurable hal_i
      (fun w => ⟨hUm w, hUi w⟩) u', ContinuousLinearMap.smul_apply, ← map_smul, SimpleTraceFormulaKernel.Op_eq _ hal_i]
  have hh : ∀ t, Integrable (fun g => Φ' g * (wh δ (Real.log (ab (f.j g)) + t) : ℂ)) m₀ := fun t =>
    (integral_norm_mul_wh_le hΦ' hℓj hδ hN.le hσ t).1
  have shm : ∀ w k, Measurable (auxiliaryTransform w.1 (ψ w) (μ w) (m w) k) := fun w k => measurable_shf (hFT w) (hnm w)
  have e2 : ∀ k, Op (LC ∅ hD') μ' (tm f ab ψ μ Φ' δ s m k) (T u') = ProductConvolutionAction hD' f ν (fun w => auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w))
      (T (Op (LocalHarmonicAnalysis.ur X) m₀ (fun g => Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ)) u)) := fun k =>
    integratedOperator_shellTerm_apply hD' X T spl' (s := s) (k := k) (hh (s + LogResidueCardSum k)) (continuous_const.mul (hΦ'.mul
      (Complex.continuous_ofReal.comp ((continuous_wh δ).comp (hℓj.add continuous_const))))) (fun w => shm w (k w))
      (fun w => (hC w (k w)).1) u
  have hcont : Continuous (φs' ab δ s (Pm' f ψ μ Φ' m)) := by
    unfold φs' Pm'
    refine (((Complex.continuous_ofReal.comp hab).inv₀ fun z => Complex.ofReal_ne_zero.2 (hpos z).ne').mul
      ((hΦ'.comp (continuous_fst.comp f.e.continuous)).mul (continuous_finset_prod _ fun w _ =>
        (hFT w).comp (Units.continuous_val.comp (continuous_inv.comp ((continuous_apply w).comp
          (continuous_snd.comp f.e.continuous))))))).mul
      (Complex.continuous_ofReal.comp ((wf_cont δ).comp ((hab.log fun z => (hpos z).ne').add continuous_const)))
  obtain ⟨hφ'i, hsum⟩ := integratedOperator_dual_eq_sum_shellTerm (LC ∅ hD') hmap hδ hN hq hab hpos hΦ' hσ hk0 hC hsh habS hcont (T u')
  have hφm : Measurable (φs ab δ s (PrincipalUnitTensorFunction f Φ m)) := by
    rw [hφs]
    exact (hal_c.measurable.comp (measurable_fst.comp f.e.continuous.measurable)).mul
      (Finset.measurable_prod _ fun w _ => (hUm w).comp ((measurable_pi_apply w).comp
        (measurable_snd.comp f.e.continuous.measurable)))
  have hφi : Integrable (φs ab δ s (PrincipalUnitTensorFunction f Φ m)) μ' := by rw [hφs]; exact (prod_int f hmap hal_i hUi).1
  obtain ⟨g0, hg0, hg0'⟩ := hX
  have hL : Real.log (ab (two A)) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (hpos _) h2
  have hdM : ∀ r, hd δ s a b r ≠ 0 → |r| ≤ δ + |s| := fun r hr => by
    have h0 : wf δ (r + s) ≠ 0 := fun e => hr (by simp [hd, e])
    have h3 := wf_supp hδ h0
    calc |r| = |(r + s) - s| := by ring_nf
      _ ≤ |r + s| + |s| := abs_sub _ _
      _ ≤ δ + |s| := by linarith
  have hdc : Continuous (hd δ s a b) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))).add
      continuous_const).mul (Complex.continuous_ofReal.comp ((wf_cont δ).comp (continuous_id.add continuous_const)))
  have horth : ∀ F : (LC ∅ hD').E, (∀ h, Real.log (ab h) = 0 → (LC ∅ hD').ρ h F = F) → ⟪T u', F⟫_ℂ = 0 :=
    fun F hF => zer X (LC ∅ hD') f.j (ab.comp f.j).ker (MonoidHom.normal_ker _)
      ⟨g0, (MonoidHom.mem_ker).2 hg0, hg0'⟩ T hT F (fun h hh => hF _ (by
        have := (MonoidHom.mem_ker).1 hh
        simp only [MonoidHom.comp_apply] at this
        simp only [this, Real.log_one])) u'
  have hk := ker hD' hfin (fun z => Real.log (ab z)) (hab.log fun z => (hpos z).ne')
    (fun x y => by rw [map_mul, Real.log_mul (hpos x).ne' (hpos y).ne']) _ _ hφm hcont.measurable hφi hφ'i
    (per (Real.log (ab (two A))) (hd δ s a b)) (per_cont hL hdM hdc) (per_bdd hL hdM hdc)
    (fun x y => ker_diff hΓ ab hpos hr h2 hδ s _ _ a b hP x y) (T u') horth
  rw [← e1, hk]
  have he : (fun k => Op (LC ∅ hD') μ' (tm f ab ψ μ Φ' δ s m k) (T u')) = fun k =>
      ProductConvolutionAction hD' f ν (fun w => auxiliaryTransform w.1 (ψ w) (μ w) (m w) (k w))
        (T (Op (LocalHarmonicAnalysis.ur X) m₀ (fun g => Φ' g * (wh δ (Real.log (ab (f.j g)) + (s + LogResidueCardSum k)) : ℂ)) u)) := funext e2
  rw [he] at hsum
  exact hsum
end glob
end SimpleTraceFormula.PoissonOperatorIdentity
end
end
