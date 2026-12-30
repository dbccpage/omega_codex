import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.EllAdicCoefficients

open scoped Matrix Classical NumberField Topology UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces Kw)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open AutomorphyLifting.U (IsGaloisRepresentationOfConstituent EllAdicCoefficientTransport UnitaryGroupBasicProperties FiniteAdelicUnitaryGroup RationalUnitarySubgroup iV pV k1)
open AutomorphyLifting.U.DefiniteUnitaryDatum (ConstituentsWithBaseChange TransportedSubmodule xi1 deep' stab' span' sph' glob' span_map act_T)
namespace GaloisAscentDescent
variable {K : Fld} [NumberField K] [IsCMField K] {n l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
  {lw : AlgebraicWeight₂ (A0 K n)} {D : DefiniteUnitaryForms₂ lw}

theorem ud0 (hS : U.T.Span) (hL : U.T.Loc) (hGl : U.T.Glob) (hG : T.Gal) (hF : U.T.SphericalHeckeEigenvalueIsotypic)
    (hp : ∀ (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb), Ov w P → ((l : Zb) ∈ P ↔ (l : 𝓞 K) ∈ w.asIdeal))
    (c0 : Cusp K (Fin (n + 1))) (h : UnitaryGroupBasicProperties D.q) (t : EllAdicCoefficientTransport ι D) (bf : IsDefiniteUnitaryBaseField l (n + 1) K)
    (split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w) : Nonempty (UD0 (h.gr l) ι lw.a) := by
  obtain ⟨G1, G2⟩ := hG l K n ι lw D bf
  have key : ∀ x : ConstituentsWithBaseChange D, ∃ (r : Rep (n + 1) (Ol l)) (σ : ∀ w : TameTaylorWilesSystems.Pl K, Rp (GLv (Fin (n + 1)) w)),
      IsGaloisRepresentationOfConstituent ι D x.1.1 r σ ∧ (∀ π, x.1.2 = some π → IsConjSelfDualSphericalInert lw.a π ∧ IsAttachedHalfExponent π ι (hf (n + 1)) r) ∧
        (x.1.2 = none → ¬ Irr (CharactersWithLocalConditions.Gal K) (gen r)) := by
    rintro ⟨⟨Y, o⟩, h1, h2, h3, h4⟩
    cases o with
    | none =>
      obtain ⟨r, σ, g, ni⟩ := (G2 Y h1 h2).2 (h4 rfl)
      exact ⟨r, σ, g, fun π e => by simp at e, fun _ => ni⟩
    | some π =>
      obtain ⟨m, r, g, a⟩ := (G2 Y h1 h2).1 π (h3 π rfl)
      exact ⟨r, _, g, fun π' e => by obtain rfl := Option.some.inj e; exact ⟨m, a⟩, fun e => by simp at e⟩
  choose r σ hx h1 h2 using key
  have bc : ∀ x : ConstituentsWithBaseChange D, (∃ π, x.1.2 = some π) → D.IsUnitaryBaseChange₃ x.1.1 (x.1.2.getD c0) := by
    rintro x ⟨π, e⟩
    rw [e]
    exact x.2.2.2.1 π e
  exact ⟨{
    d := t.d
    pos := t.pos
    ξ := t.ξ
    zero := t.zero
    ξ1 := fun w hw hl g => xi1 t h split hw hl g
    int := t.int
    deep := let ⟨m, hm⟩ := t.deep; ⟨m, deep' t h hm⟩
    X := ConstituentsWithBaseChange D
    V := fun x => TransportedSubmodule t x.1.1
    stab := fun x w _ g f hf => stab' t h x.2.1 w g hf
    span := fun Q J η ad => span' t hS h ad
    r := r
    cont := fun x => (hx x).cont
    ss := fun x => (hx x).ss
    pol := fun x => (hx x).pol
    inert := fun x P hP hn => (hx x).inert P hP hn
    sph := fun x w P hw hO hl hne => sph' t hF hL h split x.2.1 (hx x) hw hO (fun c => hl ((hp w P hO).2 c)) hl hne
    gd := fun x => ∃ π, x.1.2 = some π
    π := fun x => x.1.2.getD c0
    up := fun x hi => by
      cases e : x.1.2 with
      | none => exact absurd hi (h2 x e)
      | some π => exact ⟨π, rfl⟩
    mem := fun x hg => by
      obtain ⟨π, e⟩ := hg
      show IsConjSelfDualSphericalInert lw.a (x.1.2.getD c0)
      rw [e]
      exact (h1 x π e).1
    att := fun x hg => by
      obtain ⟨π, e⟩ := hg
      show IsAttachedHalfExponent (x.1.2.getD c0) ι (hf (n + 1)) (r x)
      rw [e]
      exact (h1 x π e).2
    desc := fun s hs => by
      obtain ⟨Y, i1, i2, b⟩ := G1 s hs
      exact ⟨⟨(Y, some s), i1, i2, fun π e => by obtain rfl := Option.some.inj e; exact b,
        fun e => by simp at e⟩, ⟨s, rfl⟩, rfl⟩
    loc := fun x w hg hw => span_map t (fun g => h.fac.act (m := 1) t.ξ w g)
      (fun g y => (act_T t h w g y).symm)
      ((hL K n lw D _ w x.2.1 ((h.gd w).1 hw)).2 _ ((bc x hg).2.2 w ((h.gd w).1 hw)))
    glob := fun x Q J η hg ad hI hS' => glob' t hGl h x.2.1 x.2.2.1 (bc x hg) ad hI hS' }⟩
end GaloisAscentDescent

theorem asm (ne : ∀ (l a : ℕ) (K : Fld) [NumberField K], l.Prime → 0 < a → IsDefiniteUnitaryBaseField l a K →
    Nonempty (AutomorphicRepresentationsGL.Cusp K (Fin a))) : T.Asm := by
  intro hSoft hCoef hSpan hLoc hGlob hGal hSphericalHeckeEigenvalueIsotypic hWts l a _ K _ ι h1 bf
  have : IsCMField K := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds K bf.fd).some
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  obtain ⟨-, -, hOvE, -, hSpl, hp, -, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K bf.fd
  have split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w := fun w hw => by
    obtain ⟨P, hP⟩ := hOvE w
    exact (hSpl w P hP).1 (bf.ell P hP.1 ((hp l w P hP).2 hw)).1
  obtain ⟨q, qe, hq⟩ := hWts K n
  have h : UnitaryGroupBasicProperties q := hSoft K n q bf.fd qe
  refine ⟨h.gr l, rfl, fun _ => rfl, fun wt hwt => ?_⟩
  obtain ⟨lw, D, rfl, rfl⟩ := hq wt hwt
  obtain ⟨t⟩ := hCoef l K n ι lw D split
  obtain ⟨c0⟩ := ne l (n + 1) K (Fact.out) (Nat.succ_pos n) bf
  exact GaloisAscentDescent.ud0 hSpan hLoc hGlob hGal hSphericalHeckeEigenvalueIsotypic (hp l) c0 h t bf split

theorem unitaryFormsExistEveryRank_of_galoisDefiniteAllForms (g0 : GaloisRepresentationExistsEveryRank) (I : UnitaryTraceFormula.SpectralInputs) (hS : UnitaryTraceFormula.Seed) (hU : UnitaryTraceFormula.Up) (hD : UnitaryTraceFormula.Down) (hI : UnitaryTraceFormula.UpIrr)
    (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) : UnitaryFormsExistEveryRank := by
  obtain ⟨h0, hl, -, -, -, -, -, lr, -, -, fr, -, gd, -⟩ := I
  exact asm (U.ne (U.weightsAndFormSpacesExist_of_inputs h0 fr gd) hS hU) (U.soft h0) (U.coef h0) U.span U.loc (U.glob h0)
    (gal g0 hD hG hI U.loc) U.sphericalHeckeEigenvalueIsotypic_holds (U.weightsAndFormSpacesExist_of_inputs h0 fr gd)
end AutomorphyLifting.E
