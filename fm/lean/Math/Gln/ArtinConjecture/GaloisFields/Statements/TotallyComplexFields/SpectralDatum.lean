import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.ArchimedeanDatum
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open AutomorphicCohomology (GfN eN KfN)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.ArchimedeanStandardDatum
section brg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
variable (d : LatticeDatumChoices₃ E n)
abbrev LatticeDatumChoices₃.Zs (Pi : Cusp E (Fin (n + 1))) : Submodule ℂ d.g.π.E := LocalHarmonicAnalysis.fwd (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (d.hD d.μ)) Pi.1
def LatticeDatumChoices₃.cor (Zs : Submodule ℂ d.g.π.E) (Pi : Cusp E (Fin (n + 1))) : Prop := Triv (Real.log 2) Pi ∧ Zs = d.Zs Pi
def EmbedsInCochains₄ (g : Glob (A0 E n).ArchGeneralLinear (FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)))) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1))))
    (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (N : Submodule ℂ M.Y) (Zs : Submodule ℂ g.π.E) : Prop :=
  ∃ e : Module.End ℂ M.Y, ∀ y ∈ N, e y ∈ part g i Zs ∧ (e y = 0 → y = 0) ∧ ∀ x, e (M.π x y) = M.π x (e y)
structure SpectralCorrespondence (g : Glob (A0 E n).ArchGeneralLinear (FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)))) (M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1))))
    (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (cor : Submodule ℂ g.π.E → Cusp E (Fin (n + 1)) → Prop) : Prop where
  ex : ∀ Zs, g.π.IrrSub Zs → ∃ Pi, cor Zs Pi
  irr : ∀ Zs Pi, cor Zs Pi → g.π.IrrSub Zs ∧ Pi.Unitary
  fn : ∀ Zs Pi Pi', cor Zs Pi → cor Zs Pi' → Pi = Pi'
  inj : ∀ Zs Zs' Pi, cor Zs Pi → cor Zs' Pi → Zs = Zs'
  loc : ∀ Zs Pi, cor Zs Pi → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₄ g M i N Zs → ∀ w, ∃ j : (Pi.loc w).Y →ₗ[ℂ] M.Y, j ≠ 0 ∧
    (∀ y, j y ∈ N) ∧ ∀ x : FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)), (∀ u ≠ w, SimpleTraceFormula.cp u (UnitaryTraceFormula.e0 E (n + 1) x) = 1) →
      ∀ y, j ((Pi.loc w).π (SimpleTraceFormula.cp w (UnitaryTraceFormula.e0 E (n + 1) x)) y) = M.π x (j y)
  smo : ∀ Zs Zs', g.π.IrrSub Zs → g.π.IrrSub Zs' → ∀ N, IsIrreducibleSubrepresentation M N → EmbedsInCochains₄ g M i N Zs → EmbedsInCochains₄ g M i N Zs' → Zs = Zs'
  inf : ∀ Zs Pi, cor Zs Pi → ∀ X : SymplecticTransfer.URep (A0 E n).ArchGeneralLinear, IsArchComponent g X Zs → ∀ j Y, OccursAlongFactor₂ X j Y → ∀ u₀ ≠ 0, ∀ φ,
    AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → Pi.inf ((A0 E n).φ j) = AutomorphicRepresentationsGL.pz φ ∧
      Pi.inf (ComplexEmbedding.conjugate ((A0 E n).φ j)) = AutomorphicRepresentationsGL.antiholomorphicExponents φ ∧ ∀ p ∈ φ, |p.2.re| < 1 / 2
  same : ∀ Zs Zs' Pi Pi' (a : (E →+* ℂ) → Fin (n + 1) → ℤ), cor Zs Pi → cor Zs' Pi' → Pi.Wt a → Pi'.Wt a →
    ∀ X, IsArchComponent g X Zs → IsArchComponent g X Zs'
  occ : ∀ Zs Pi, cor Zs Pi → ∀ X : SymplecticTransfer.URep (A0 E n).ArchGeneralLinear, IsArchComponent g X Zs → ∀ j, ∃ Y, OccursAlongFactor₂ X j Y ∧ ∃ u₀, u₀ ≠ 0 ∧
    ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ
  orth : ∀ Zs Zs', g.π.IrrSub Zs → g.π.IrrSub Zs' → Zs ≠ Zs' → Zs ⟂ Zs'
end brg
abbrev loI (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) : LinearOrder (A0 E n).I :=
  { LinearOrder.lift' (Fintype.equivFin (A0 E n).I) (Fintype.equivFin (A0 E n).I).injective with
    toDecidableEq := (A0 E n).dec
    compare_eq_compareOfLessAndEq := fun a b => by
      have h := (LinearOrder.lift' (Fintype.equivFin (A0 E n).I)
        (Fintype.equivFin (A0 E n).I).injective).compare_eq_compareOfLessAndEq a b
      convert h using 2 }
attribute [local instance] loI
def _root_.ArtinGalois.RCt.WeightWithModels.ex {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) : ℝ :=
  (∑ τ, ∑ j, (l.a τ j : ℝ)) / (N * Fintype.card (AutomorphicRepresentationsGL.CP E))
def _root_.ArtinGalois.RCt.WeightWithModels.Uni {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) : Prop :=
  ∀ i, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (l.ξ i k)ᴴ * l.ξ i k = 1 ∧ (l.ξ' i k)ᴴ * l.ξ' i k = 1
section gn
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ)
abbrev GiN : Type := (A0 E n).ArchGeneralLinear
abbrev ιN : Type := Σₗ _ : (A0 E n).I, Sy.ιP (n + 1)
abbrev SymmetricSpaceGL₂ := symP (n + 1) (A0 E n).I
variable {E n}
def dN (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (i : (A0 E n).I) : ℕ := l.d i
def dN' (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (i : (A0 E n).I) : ℕ := l.d' i
abbrev fN (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (i : (A0 E n).I) : Type := Fin (dN l i) × Fin (dN' l i)
abbrev δN (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) : Type := ∀ i : (A0 E n).I, fN l i
structure GeneralLinearDatum₂ [LG (GiN E n)] [LG (GfN E n)] (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) : Type 1 where
  d : LatticeDatumChoices₃ E n
  c : ∀ i : (A0 E n).I, (complexGLSymmetricSpace (n + 1)).CoefficientSystem (fN l i)
  cW : ∀ i g, (c i).W g = ((‖g.val.det‖ ^ (-l.ex) : ℝ) : ℂ) • (l.ξ i g ⊗ₖ l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g))
  uni : l.Uni
  lie : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n)
  groupStructure₃ : HasCompactOpenSubgroupBasis (GfN E n)
  symmetricSpaceStructure : d.g.SmoothedCuspFormsBounded₃ (SymmetricSpaceGL₂ E n)
  M : Rp (GfN E n)
  i : M.Y →ₗ[ℂ] (Finset (ιN E n) × δN l → d.g.π.E)
  harm : AutomorphicCohomology.Harm (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) c) d.g M i
  spectralCorrespondence₂ : SpectralCorrespondence d.g M i d.cor
variable [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
abbrev GeneralLinearDatum₂.w (u : GeneralLinearDatum₂ l) : (SymmetricSpaceGL₂ E n).CoefficientSystem (δN l) := Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) u.c
abbrev GeneralLinearDatum₂.Γ (u : GeneralLinearDatum₂ l) : Subgroup (GiN E n × GfN E n) := latticeImage u.d.g
end gn
def AllK (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E], Prop) : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E], P E
def ForallGeneralLinearData (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [LG (GiN E n)] [LG (GfN E n)]
    (l : ArtinGalois.RCt.WeightWithModels E (n + 1)), GeneralLinearDatum₂ l → Prop) : Prop :=
  AllK fun E _ _ => ∀ n [LG (GiN E n)] [LG (GfN E n)] l (u : GeneralLinearDatum₂ l), P E n l u
structure IsStandardCuspSystem₂ {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} (d : LatticeDatumChoices₃ E n)
    (C : Cusps (SymmetricSpaceGL₂ E n) (latticeImage d.g) (KfN E n) n) (F : AutomorphicCohomology.Flags C) : Prop where
  dec : AutomorphicCohomology.SmoothedCuspFormRapidDecay d.g C
  par : ∀ j x, x ∈ (C.par j).P ↔ ∀ i, x i ∈ AutomorphicCohomology.parJ ℂ (n + 1) (j.val + 1)
end ArtinGalois.ArchimedeanStandardDatum
