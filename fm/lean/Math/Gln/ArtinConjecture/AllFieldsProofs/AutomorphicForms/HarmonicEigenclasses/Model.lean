import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.CohomologyHeckeDefs
import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.SomeDegree
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.LevelConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ThetaMeasures.Z
open ThetaMeasures.ZCoh
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def satakeHeckeCharacter (Q : ThetaMeasures.NumberFieldWithRank) (S0 : Finset (RamanujanSelberg.Pl Q.K)) (m : ℕ) (A : RamanujanSelberg.Pl Q.K → Multiset ℂ) : AutomorphicCohomology.TS S0 m →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval fun p => ev Q p.1.1 (p.2.val + 1) (A p.1.1)
structure WeightModel (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] (Uw : ∀ w : RamanujanSelberg.Pl Q.K, Subgroup (GL (Fin Q.N) (w.adicCompletion Q.K)))
    (S : Set (RamanujanSelberg.Pl Q.K)) (A : RamanujanSelberg.Pl Q.K → Multiset ℂ) : Type 1 where
  n : ℕ
  hN : Q.N = n + 1
  S0 : Finset (RamanujanSelberg.Pl Q.K)
  hS0 : (S0 : Set (RamanujanSelberg.Pl Q.K)) = S
  [groupStructure₂ : SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN Q.K n)]
  [lgf : SimpleTraceFormula.LG (AutomorphicCohomology.GfN Q.K n)]
  l : ArtinGalois.RCt.WeightWithModels Q.K (n + 1)
  uni : l.Uni
  u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l
  L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa Q.K (n + 1))
  hL : L = ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (ArtinGalois.HarmonicCochainModel.cG hN (w.adicCompletion Q.K)))
  hLev : ArtinGalois.RCt.IsLevelOutsideGL L S0
  a : L.Act (AutomorphicCohomology.TS S0 (n + 1))
  sph : AutomorphicCohomology.IsSph a
  a' : (AutomorphicCohomology.pulledBackGeneralLinearLevel L).Act (AutomorphicCohomology.TS S0 (n + 1))
  ha' : ∀ t g, (a'.op t).coeff g = (a.op t).coeff (AutomorphicCohomology.eN Q.K n g) *
    ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, AutomorphicCohomology.eN Q.K n g) : AutomorphicRepresentationsGL.GA Q.K (Fin (n + 1)))) ^ (-l.ex / 2) : ℝ) : ℂ)
  Wl : ArithmeticGroupCohomology.GLq Q.K (n + 1) →* Matrix l.δ l.δ ℂ
  hWl : ∀ γ, Wl γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)
  Pi : AutomorphicRepresentationsGL.Cusp Q.K (Fin (n + 1))
  hPi : Pi.Wt l.a
  eig : ArtinGalois.RCt.LocEig a (satakeHeckeCharacter Q S0 (n + 1) A) Pi
  Zs : Submodule ℂ u.d.g.π.E
  cor : u.d.cor Zs (Pi.twAbs (l.ex / 2))
attribute [instance] WeightModel.groupStructure₂ WeightModel.lgf
section sp
variable {Q : ThetaMeasures.NumberFieldWithRank} [IsTotallyComplex Q.K] {Uw : ∀ w : RamanujanSelberg.Pl Q.K, Subgroup (GL (Fin Q.N) (w.adicCompletion Q.K))}
  {S : Set (RamanujanSelberg.Pl Q.K)} {A : RamanujanSelberg.Pl Q.K → Multiset ℂ} (M : WeightModel Q Uw S A)
abbrev WeightModel.T : Type := AutomorphicCohomology.TS M.S0 (M.n + 1)
def WeightModel.x (p : {v // v ∉ M.S0} × Fin (M.n + 1)) : M.T :=
  MvPolynomial.X p - MvPolynomial.C (satakeHeckeCharacter Q M.S0 (M.n + 1) A (MvPolynomial.X p))
abbrev WeightModel.cfW : Rep M.T (ArithmeticGroupCohomology.GLq Q.K (M.n + 1)) := AutomorphicCohomology.coefficientModule M.a (AutomorphicCohomology.matRep M.Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ Q.K (M.n + 1))
abbrev WeightModel.cfG : Rep M.T M.u.Γ :=
  AutomorphicCohomology.coefficientModule M.a' (AutomorphicCohomology.matRep (M.u.w.W.comp ((MonoidHom.fst _ _).comp M.u.Γ.subtype))) ((MonoidHom.snd _ _).comp M.u.Γ.subtype)
def X1L (i : ℕ) : Submodule M.T (AutomorphicCohomology.coefficientCohomology M.a (AutomorphicCohomology.matRep M.Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ Q.K (M.n + 1)) i) := ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem M.x
def X2L (i : ℕ) : Submodule M.T (AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) := ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem M.x
def X3L (i : ℕ) : Submodule ℂ M.u.M.Y :=
  (Submodule.pi Set.univ fun _ => M.Zs).comap M.u.i ⊓
    (⨅ (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN Q.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) (_ : p.1.card ≠ i), LinearMap.ker ((LinearMap.proj p).comp M.u.i)) ⊓
    ⨅ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, LinearMap.ker (M.u.M.π k.1 - ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ k : ℂ) • LinearMap.id)
def adelicHeckeOp (w : RamanujanSelberg.Pl Q.K) (tw : GL (Fin Q.N) (w.adicCompletion Q.K)) : MonoidAlgebra ℂ (ArithmeticGroupCohomology.GLa Q.K (M.n + 1)) :=
  ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL w) ((Uw w).map (ArtinGalois.HarmonicCochainModel.cG M.hN _)) (ArtinGalois.HarmonicCochainModel.cG M.hN _ tw)
def finiteHeckeOp (w : RamanujanSelberg.Pl Q.K) (tw : GL (Fin Q.N) (w.adicCompletion Q.K)) : MonoidAlgebra ℂ (AutomorphicCohomology.GfN Q.K M.n) :=
  ArithmeticGroupCohomology.dbl ℂ ((UnitaryTraceFormula.e0 Q.K (M.n + 1)).toMulEquiv.symm.toMonoidHom.comp (ArithmeticGroupCohomology.localToAdelicGL w)) ((Uw w).map (ArtinGalois.HarmonicCochainModel.cG M.hN _))
    (ArtinGalois.HarmonicCochainModel.cG M.hN _ tw)
def IsAdelicHeckeMap (w : RamanujanSelberg.Pl Q.K) (tw : GL (Fin Q.N) (w.adicCompletion Q.K)) (ψ : M.cfW ⟶ M.cfW) : Prop :=
  ∀ (f : M.cfW) g, (show ArithmeticGroupCohomology.Fn M.a (M.l.δ → ℂ) from ψ.hom f).1 g =
    ArithmeticGroupCohomology.transl _ (adelicHeckeOp M w tw) (show ArithmeticGroupCohomology.Fn M.a (M.l.δ → ℂ) from f).1 g
def IsFiniteHeckeMap (w : RamanujanSelberg.Pl Q.K) (tw : GL (Fin Q.N) (w.adicCompletion Q.K)) (ψ : M.cfG ⟶ M.cfG) : Prop :=
  ∀ (f : M.cfG) g, (show ArithmeticGroupCohomology.Fn M.a' (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) from ψ.hom f).1 g =
    ArithmeticGroupCohomology.transl _ (finiteHeckeOp M w tw) (show ArithmeticGroupCohomology.Fn M.a' (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) from f).1 g
def cohomologyMapOfCoefficientEndo (ψ : M.cfW ⟶ M.cfW) (i : ℕ) := ((groupCohomology.functor M.T (ArithmeticGroupCohomology.GLq Q.K (M.n + 1)) i).map ψ).hom
def groupCohomologyOperator (ψ : M.cfG ⟶ M.cfG) (i : ℕ) := ((groupCohomology.functor M.T M.u.Γ i).map ψ).hom
end sp
abbrev WeightModelForms {Q : ThetaMeasures.NumberFieldWithRank} [IsTotallyComplex Q.K] {Uw : ∀ w : RamanujanSelberg.Pl Q.K, Subgroup (GL (Fin Q.N) (w.adicCompletion Q.K))}
  {S : Set (RamanujanSelberg.Pl Q.K)} {A : RamanujanSelberg.Pl Q.K → Multiset ℂ} (M : WeightModel Q Uw S A) : Type :=
  AutomorphicCohomology.Frm (ArtinGalois.ArchimedeanStandardDatum.GiN Q.K M.n) (AutomorphicCohomology.GfN Q.K M.n) (ArtinGalois.ArchimedeanStandardDatum.ιN Q.K M.n) (ArtinGalois.ArchimedeanStandardDatum.δN M.l)
def ClassMapExists : Prop := ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : WeightModel Q Uw S A) (i : ℕ),
  ∃ (cl : WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] WeightModelForms M),
    AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl ∧ AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr ∧
    (∀ y ∈ X3L M i, ∀ y' ∈ X3L M i, ∀ s : ℂ, cl (hr (s • y + y')) = algebraMap ℂ M.T s • cl (hr y) + cl (hr y')) ∧
    Set.InjOn (fun y => cl (hr y)) (X3L M i) ∧ (∀ y ∈ X3L M i, cl (hr y) ∈ X2L M i) ∧
    ∀ w ∈ S, ∀ tw ψ', IsFiniteHeckeMap M w tw ψ' → ∀ y ∈ X3L M i,
      cl (hr (M.u.M.π.asAlgebraHom (finiteHeckeOp M w tw) y)) = groupCohomologyOperator M ψ' i (cl (hr y))
def HarmonicClassComparison : Prop := ArtinGalois.CuspidalCohomologyInputs.CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : WeightModel Q Uw S A) (i : ℕ)
  (cl : WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] WeightModelForms M),
  AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  ∀ x ∈ X2L M i, ∃ y ∈ X3L M i, cl (hr y) = x
end ThetaMeasures.Z
