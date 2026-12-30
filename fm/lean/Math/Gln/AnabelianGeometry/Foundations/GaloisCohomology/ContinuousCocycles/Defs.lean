import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact l.Prime]

def GeometricCocycles (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) :
    Submodule (EllAdicAlgClosure l) (X.G → m → EllAdicAlgClosure l) where
  carrier := {z | (∀ g : X.G, g.1 ∉ HE.barPart (K := K) p X.G → z g = 0) ∧ (∀ g : X.G, g.1 ∈ GeometricProLKernelSet p l X → z g = 0) ∧
    (∀ g h : X.G, g.1 ∈ HE.barPart (K := K) p X.G → h.1 ∈ HE.barPart (K := K) p X.G → z (g * h) = z g + (W g).val.mulVec (z h)) ∧
    ContinuousOn z {g : X.G | g.1 ∈ HE.barPart (K := K) p X.G}}
  add_mem' := by
    rintro a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    refine ⟨fun g hg => by simp [a1 g hg, b1 g hg], fun g hg => by simp [a2 g hg, b2 g hg], fun g h hg hh => ?_, a4.add b4⟩
    simp only [Pi.add_apply, a3 g h hg hh, b3 g h hg hh, Matrix.mulVec_add]; abel
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun g h _ _ => by simp, continuousOn_const⟩
  smul_mem' := by
    rintro c a ⟨a1, a2, a3, a4⟩
    refine ⟨fun g hg => by simp [a1 g hg], fun g hg => by simp [a2 g hg], fun g h hg hh => ?_, a4.const_smul c⟩
    simp only [Pi.smul_apply, a3 g h hg hh, Matrix.mulVec_smul, smul_add]

open Classical in
def GeometricCoboundaries (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) :
    Submodule (EllAdicAlgClosure l) (X.G → m → EllAdicAlgClosure l) :=
  Submodule.span (EllAdicAlgClosure l) (Set.range fun v : m → EllAdicAlgClosure l => fun g : X.G =>
    if g.1 ∈ HE.barPart (K := K) p X.G then (W g).val.mulVec v - v else 0)

def CoboundariesInCocycles (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) :
    Submodule (EllAdicAlgClosure l) (GeometricCocycles p l X W) := (GeometricCoboundaries p l X W).comap (GeometricCocycles p l X W).subtype

abbrev GeometricFirstCohomology (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) : Type :=
  GeometricCocycles p l X W ⧸ CoboundariesInCocycles p l X W

def ScaledReverseCharpoly {F M : Type} [Field F] [AddCommGroup M] [Module F M] [Module.Free F M] [Module.Finite F M] (Q : F) (f : M →ₗ[F] M) :
    Polynomial F := (f.charpoly.reverse).comp (Polynomial.C Q * Polynomial.X)

def IsCocycleConjugation (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (g₀ : X.G)
    (T : GeometricCocycles p l X W →ₗ[EllAdicAlgClosure l] GeometricCocycles p l X W) : Prop :=
  ∀ z (h : X.G), h.1 ∈ HE.barPart (K := K) p X.G → (T z).1 h = (W g₀).val.mulVec (z.1 (g₀⁻¹ * h * g₀))

def CocyclesFiniteDimConjExists : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a → ∀ (m : Type) [Fintype m] [DecidableEq m]
  (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)), Rp p l X W → FiniteDimensional (EllAdicAlgClosure l) (GeometricCocycles p l X W) ∧
  (∃ g₀ : X.G, ∀ c ∈ HE.kSet (K := K) p, g₀.1 c = c ^ p ^ a) ∧ ∀ g₀ : X.G, (∀ c ∈ HE.kSet (K := K) p, g₀.1 c = c ^ p ^ a) →
    ∃ T, IsCocycleConjugation p l X W g₀ T

def TraceFormulaAsLSeries : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a → ∀ (m : Type) [Fintype m] [DecidableEq m]
  (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)), Rp p l X W → ∀ [FiniteDimensional (EllAdicAlgClosure l) (GeometricCocycles p l X W)] (g₀ : X.G) T,
  (∀ c ∈ HE.kSet (K := K) p, g₀.1 c = c ^ p ^ a) → IsCocycleConjugation p l X W g₀ T → ∃ Λ : PowerSeries (EllAdicAlgClosure l), IsLSeriesOfRepresentation p l X a W Λ ∧
    Λ * (ScaledReverseCharpoly ((p : EllAdicAlgClosure l) ^ a) (Matrix.toLin' (W g₀).val) : PowerSeries (EllAdicAlgClosure l)) = (ScaledReverseCharpoly ((p : EllAdicAlgClosure l) ^ a) T : PowerSeries (EllAdicAlgClosure l))

def PowerSumsDetermineSeries : Prop := ∀ (R : Type) [Field R] [CharZero R] (Λ Λ' : PowerSeries R) (s : ℕ → R), HasLogDerivativePowerSums Λ s → HasLogDerivativePowerSums Λ' s → Λ = Λ'

def InvariantsGiveDenominator : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (a : ℕ), X.IsAdmissibleCurve p a → ∀ (m : Type) [Fintype m] [DecidableEq m]
  (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)), Rp p l X W → ∀ [FiniteDimensional (EllAdicAlgClosure l) (GeometricCocycles p l X W)] (g₀ : X.G) T,
  (∀ c ∈ HE.kSet (K := K) p, g₀.1 c = c ^ p ^ a) → IsCocycleConjugation p l X W g₀ T →
  ∃ (Tb : GeometricFirstCohomology p l X W →ₗ[EllAdicAlgClosure l] GeometricFirstCohomology p l X W) (ε : Multiset (EllAdicAlgClosure l)), Tb ∘ₗ (CoboundariesInCocycles p l X W).mkQ = (CoboundariesInCocycles p l X W).mkQ ∘ₗ T ∧
    ScaledReverseCharpoly ((p : EllAdicAlgClosure l) ^ a) (Matrix.toLin' (W g₀).val) * ScaledReverseCharpoly ((p : EllAdicAlgClosure l) ^ a) Tb =
      ScaledReverseCharpoly ((p : EllAdicAlgClosure l) ^ a) T * (ε.map fun e => 1 - Polynomial.C ((p : EllAdicAlgClosure l) ^ a * e) * Polynomial.X).prod ∧
    ∀ e ∈ ε, ∀ w (g : X.G) (n : ℕ), Gd X.F X.S w → HE.Fr p g.1 w (a * n) → (W g).val.charpoly.IsRoot (e ^ n)

def CorrespondencePullbackRep : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  ∀ (m : Type) [Fintype m] [DecidableEq m] (WX : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (WY : Y.G →* _), Rp p l Y WY →
    (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → WX g = WY g') → Rp p l X WX

def PullbackNumeratorDvd : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X Y : Cv K) (a : ℕ) C, X.IsAdmissibleCurve p a → Y.IsAdmissibleCurve p a → Cor p l X Y C →
  ∀ (m : Type) [Fintype m] [DecidableEq m] (WX : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (WY : Y.G →* _), Rp p l Y WY → Rp p l X WX →
    (∀ (g : X.G) (g' : Y.G), (g.1, g'.1) ∈ C → WX g = WY g') →
    ∀ [FiniteDimensional (EllAdicAlgClosure l) (GeometricCocycles p l X WX)] [FiniteDimensional (EllAdicAlgClosure l) (GeometricCocycles p l Y WY)] (gX : X.G) (gY : Y.G), (gX.1, gY.1) ∈ C →
    (∀ c ∈ HE.kSet (K := K) p, gX.1 c = c ^ p ^ a) → ∀ TX TY, IsCocycleConjugation p l X WX gX TX → IsCocycleConjugation p l Y WY gY TY →
    ∀ (TbX : GeometricFirstCohomology p l X WX →ₗ[EllAdicAlgClosure l] GeometricFirstCohomology p l X WX) (TbY : GeometricFirstCohomology p l Y WY →ₗ[EllAdicAlgClosure l] GeometricFirstCohomology p l Y WY),
    TbX ∘ₗ (CoboundariesInCocycles p l X WX).mkQ = (CoboundariesInCocycles p l X WX).mkQ ∘ₗ TX → TbY ∘ₗ (CoboundariesInCocycles p l Y WY).mkQ = (CoboundariesInCocycles p l Y WY).mkQ ∘ₗ TY →
    ScaledReverseCharpoly ((p : EllAdicAlgClosure l) ^ a) TbY ∣ ScaledReverseCharpoly ((p : EllAdicAlgClosure l) ^ a) TbX

def NumeratorDvdOfParts : Prop := Br → CocyclesFiniteDimConjExists → TraceFormulaAsLSeries → PowerSumsDetermineSeries → InvariantsGiveDenominator → CorrespondencePullbackRep → PullbackNumeratorDvd → DivisibilityAlongTwoMaps

end AffineCurveCorrespondences
end G
end PadicSections
