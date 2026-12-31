import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
section q
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
def plQ (ι' : D.K →+* ℂ) : AutomorphicRepresentationsGL.CP D.K := ⟨InfinitePlace.mk ι', IsTotallyComplex.isComplex _⟩
def hwQ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (w : RamanujanSelberg.Pl D.K) (t : GL (Fin D.N) (w.adicCompletion D.K)) : AutomorphicCohomology.GfN D.K M.n :=
  (UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm (ArithmeticGroupCohomology.localToAdelicGL w (ArtinGalois.HarmonicCochainModel.cG M.hN _ t))
def TfQ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ))
    (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) (k : ℕ) :
    Alt D V k →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M where
  toFun ω x p := if h : p.1.card = k then tw x * ev (ω (fun m => Yf (p.1.orderEmbOfFin h m)) (ι x)) p.2 else 0
  map_add' a b := by
    funext x p
    simp only [Pi.add_apply]
    split_ifs with h
    · rw [AlternatingMap.add_apply, Pi.add_apply, map_add, Pi.add_apply, mul_add]
    · rw [add_zero]
  map_smul' c a := by
    funext x p
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [AlternatingMap.smul_apply, Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · rw [mul_zero]
structure IsStandardIdentification (j : DworkFamily.St.Qb →+* ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) : Prop where
  cont : Continuous ι ∧ Continuous ι.symm
  fin1 : ∀ g, adelicFinitePart D (ι (g, 1)) = 1
  inf1 : ∀ gf (ι' : D.K →+* ℂ), twistedInfiniteCoordinate D j ι' (ι (1, gf)) = 1
  inf : ∃ sg : (D.K →+* ℂ) → Bool, ∀ g (ι' : D.K →+* ℂ), Phi D j ι' →
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (twistedInfiniteCoordinate D j ι' (ι (g, 1))) =
      if sg ι' then g (plQ ι') else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g (plQ ι'))
  lat : ∃ z : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n, (∀ g, z * g = g * z) ∧
    ∀ x, x ∈ M.u.Γ ↔ ∃ (γ0 : GL (Fin D.N) D.K) (m : ℤ), x = ι.symm (rationalPointsToAdelic D γ0) * (z ^ m, 1)
  loc : ∀ (w : RamanujanSelberg.Pl D.K) (t : GL (Fin D.N) (w.adicCompletion D.K)),
    (∀ w', w' ≠ w → comp D (adelicFinitePart D (ι (1, hwQ M w t))) w' = 1) ∧ comp D (adelicFinitePart D (ι (1, hwQ M w t))) w = t.val
def IsCoefficientIntertwiner (j : DworkFamily.St.Qb →+* ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)) : Prop :=
  Function.Bijective ev ∧ ∃ χ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ, ∀ g v,
    ev (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (ι (g, 1))) v) = χ g • (M.u.w.W g *ᵥ ev v)
def IsBasisVectorTransport (j : DworkFamily.St.Qb →+* ℂ) (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D) : Prop :=
  ∀ i (t : ℝ), ι ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t, 1) = ex D j (t • Y1 D j (Yf i)) ∧
    Y2 D j (Yf i) = 0
def IsRealPowerOfAbsDet (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) : Prop :=
  ∃ s : ℝ, ∀ x, tw x = (((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x))) ^ s : ℝ) : ℂ)
end q
def HqH {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)) (f : RamanujanSelberg.Form D.K)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) : Prop :=
  CuspidalCohomologyHypothesesFlath ∧ ArtinGalois.RCt.IsWt wt σ ∧ IsArchimedeanExtension D j σ ρi ∧ Lev D U Uw S ∧ Sph f.φ ∧ UnitaryTraceFormula.RegAlg f ∧
    (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) ∧ ∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥
def WeightModelExists : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ),
  f.n = D.N → HqH D j wt σ ρi U Uw S f A → ∃ M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A, (∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
def StandardIdentificationExists : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) Uw S A (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A), ∃ ι, IsStandardIdentification j M ι
def CoefficientIsoExists : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ),
  f.n = D.N → HqH D j wt σ ρi U Uw S f A → ∀ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A), (∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) → ∀ ι, IsStandardIdentification j M ι →
  ∃ ev, IsCoefficientIntertwiner j M ρi ι ev
def BasisVectorTransportExists : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) Uw S A (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) ι, IsStandardIdentification j M ι →
  ∃ Yf, IsBasisVectorTransport j M ι Yf
def DetTwistChainMap : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ),
  f.n = D.N → HqH D j wt σ ρi U Uw S f A → ∀ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A), (∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) → ∀ ι ev Yf, IsStandardIdentification j M ι →
  IsCoefficientIntertwiner j M ρi ι ev → IsBasisVectorTransport j M ι Yf → ∃ tw, IsRealPowerOfAbsDet M tw ∧
    ∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d →
      ∀ k (ω : Om D j ρi U k), TfQ M ι ev Yf tw (k + 1) (d k ω) = AutomorphicCohomology.dExt M.u.w (TfQ M ι ev Yf tw k ω)
def FormTransportInjective : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ),
  f.n = D.N → HqH D j wt σ ρi U Uw S f A → ∀ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A), (∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) → ∀ ι ev Yf tw, IsStandardIdentification j M ι →
  IsCoefficientIntertwiner j M ρi ι ev → IsBasisVectorTransport j M ι Yf → IsRealPowerOfAbsDet M tw → ∀ k (ω : Om D j ρi U k), TfQ M ι ev Yf tw k ω = 0 → ω = 0
def CochainIffHarmonic : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (hn : f.n = D.N), HqH D j wt σ ρi U Uw S f A → ∀ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A), (∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) → ∀ ι ev Yf tw, IsStandardIdentification j M ι →
  IsCoefficientIntertwiner j M ρi ι ev → IsBasisVectorTransport j M ι Yf → IsRealPowerOfAbsDet M tw →
  (∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d →
      ∀ k (ω : Om D j ρi U k), TfQ M ι ev Yf tw (k + 1) (d k ω) = AutomorphicCohomology.dExt M.u.w (TfQ M ι ev Yf tw k ω)) →
  ∀ i (clR : ArtinGalois.HarmonicCochainModel.Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M),
    AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i clR → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
    ∀ ω : Om D j ρi U i, (ω : Alt D V i) ∈ Coch D j ρi U (hn ▸ f.φ) i ↔
      ∃ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, TfQ M ι ev Yf tw i ω = hr y
def ClassSquareEigenKunneth : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ)
  (hn : f.n = D.N), HqH D j wt σ ρi U Uw S f A → ∀ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A), (∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) → ∀ ι ev Yf tw, IsStandardIdentification j M ι →
  IsCoefficientIntertwiner j M ρi ι ev → IsBasisVectorTransport j M ι Yf → IsRealPowerOfAbsDet M tw →
  (∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d →
      ∀ k (ω : Om D j ρi U k), TfQ M ι ev Yf tw (k + 1) (d k ω) = AutomorphicCohomology.dExt M.u.w (TfQ M ι ev Yf tw k ω)) →
  ∀ i (clR : ArtinGalois.HarmonicCochainModel.Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M),
    AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i clR → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
    ∀ (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)), IsChevalleyEilenbergOnForms D j ρi U d →
    ∀ cl : Om D j ρi U i → HcV D U σ i, ClF D j σ ρi U d i cl →
    ∃ E' : HcV D U σ i →+ AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i,
      Function.Injective E' ∧ (∀ (c : ℂ) x, E' (c • x) = algebraMap ℂ M.T c • E' x) ∧
      (∀ x, x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ↔ E' x ∈ ArtinGalois.HarmonicCochainModel.X2 M i) ∧
      (∀ ω : Om D j ρi U i, (∀ γ, DifferentialFormsRep D j ρi U i γ ω = ω) → d i ω = 0 →
        (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i → E' (cl ω) = clR (TfQ M ι ev Yf tw i ω)) ∧
      ∀ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, (∃ x, E' x = clR (hr y)) →
        ∃ ω : Om D j ρi U i, (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i ∧ TfQ M ι ev Yf tw i ω = hr y
def HarmonicComparisonOfParts : Prop := WeightModelExists → StandardIdentificationExists → CoefficientIsoExists → BasisVectorTransportExists → DetTwistChainMap → FormTransportInjective → CochainIffHarmonic → ClassSquareEigenKunneth → HarmonicComparisonSquare
end ArtinGalois.HarmonicFormComparison
