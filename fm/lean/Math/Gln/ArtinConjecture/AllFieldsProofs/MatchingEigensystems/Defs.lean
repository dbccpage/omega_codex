import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.Main
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EigensystemMatching
open ArtinAllFields ArtinAllFields.EF
open Filter
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E}

def locUnit (D : Sh.Num F) (w : AdelicSymplecticBasics.Pl D.K) : (AdelicSymplecticBasics.Fv D.K w)ˣ →* (ArtinAllFields.Cx.Af D.K)ˣ :=
  Matrix.GeneralLinearGroup.det.comp ((ArithmeticGroupCohomology.localToAdelicGL (ι := Fin 1) w).comp (Matrix.GeneralLinearGroup.scalar (Fin 1)))

structure MatchesOn {N : ℕ} {S : F.Lev} {O : Type} [CommRing O] (D : Sh.Num F) (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p]) (V : Set F.Prime)
    (e : Sh.Eig N S O) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin N)) : Prop where
  sph : ∀ v ∈ Sh.fixedPrimes F, v ∈ V → v ∉ S.primes → ∃ α : Fin N → ℂ, AutomorphicRepresentationsGL.HeckeM (Pi.loc (D.pl v 0)) α ∧
    (e.hecke v).map (ι.comp ie) = ∏ i, (1 - Polynomial.C (α i) * Polynomial.X)
  lev : ∀ v ∈ S.primes, ∃ y : (Pi.loc (D.pl v 0)).Y, y ≠ 0 ∧
    (∀ (t : Fin N → (AdelicSymplecticBasics.Fv D.K (D.pl v 0))ˣ) (z : GL (Fin N) (AdelicSymplecticBasics.Fv D.K (D.pl v 0))), (∀ i, Valued.v ((t i : AdelicSymplecticBasics.Fv D.K (D.pl v 0))) = 1) →
      z.val = Matrix.diagonal (fun i => (t i : AdelicSymplecticBasics.Fv D.K (D.pl v 0))) →
      (Pi.loc (D.pl v 0)).π z y = (∏ i, ι (ie (e.δ i (D.toH S (locUnit D _ (t i)))))) • y) ∧
    ∀ u : GL (Fin N) (AdelicSymplecticBasics.Fv D.K (D.pl v 0)), (∀ i j, j < i → u.val i j = 0) →
      (∀ i, u.val i i = 1) → (∀ i j, Valued.v (u.val i j) ≤ 1) → (Pi.loc (D.pl v 0)).π u y = y

abbrev Matches {N : ℕ} {S : F.Lev} {O : Type} [CommRing O] (D : Sh.Num F) (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p]) (e : Sh.Eig N S O)
    (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin N)) : Prop := MatchesOn D ι ie Set.univ e Pi

def IsBalancedEigensystemOfWeight {N : ℕ} {S : F.Lev} {O : Type} [CommRing O] (D : Sh.Num F) (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p]) (w : ℝ) (e : Sh.Eig (N + 1) S O) : Prop :=
  ∃ c : AdelicSymplecticBasics.Pl D.K → ℕ → ℂ, ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w (N + 1) c ∧ ∀ᶠ v in cofinite, ∀ u ∈ Sh.fixedPrimes F, u ∉ S.primes → D.pl u 0 = v →
    ∃ A : Multiset ℂ, A.card = N + 1 ∧ (∀ j ∈ Finset.Icc 1 (N + 1), c v j = UnitaryTraceFormula.ev v (N + 1) j A) ∧
      (e.hecke u).map (ι.comp ie) = (A.map fun a => 1 - Polynomial.C ((SymplecticTransfer.qv v : ℂ) ^ ((N : ℂ) / 2) * a) * Polynomial.X).prod

structure Data (D : Sh.Num F) (N : ℕ) : Type 1 where
  wt : (D.K →+* ℂ) → Fin N → ℤ
  W : Type
  [addCommGroup₂ : AddCommGroup W]
  [mod : Module ℂ W]
  ρ : Representation ℂ (ArithmeticGroupCohomology.GLq D.K N) W
  L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa D.K N)
  Sf : Finset (AdelicSymplecticBasics.Pl D.K)
  T : Type
  [ring : CommRing T]
  [alg : Algebra ℂ T]
  a : L.Act T
  θ : T →ₐ[ℂ] ℂ
  s : AdelicSymplecticBasics.Pl D.K → ℕ → T
  k : ℕ

attribute [instance] Data.addCommGroup₂ Data.mod Data.ring Data.alg

def Data.Formal {D : Sh.Num F} {N : ℕ} (d : Data D N) : Prop :=
  ArtinGalois.RCt.IsWt d.wt d.ρ ∧ ArtinGalois.RCt.IsLevelOutsideGL d.L d.Sf ∧ ∀ v ∉ d.Sf, ∀ j ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL d.a v j (d.s v j)

def Data.CohomologyOccurrenceHyp {D : Sh.Num F} {N : ℕ} (d : Data D N) : Prop :=
  ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker d.θ) (AutomorphicCohomology.coefficientCohomology d.a d.ρ (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K N) d.k) ∧ AutomorphicCohomology.cohomologyBottomDegree D.K N + AutomorphicCohomology.lz D.K N ≤ d.k

structure Fits {N : ℕ} {S : F.Lev} {O : Type} [CommRing O] (D : Sh.Num F) (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p]) (V : Set F.Prime)
    (e : Sh.Eig (N + 1) S O) (d : Data D (N + 1)) : Prop where
  sph : ∀ u ∈ Sh.fixedPrimes F, u ∈ V → u ∉ S.primes → ∃ A : Multiset ℂ, A.card = N + 1 ∧
    (e.hecke u).map (ι.comp ie) = (A.map fun a => 1 - Polynomial.C ((SymplecticTransfer.qv (D.pl u 0) : ℂ) ^ ((N : ℂ) / 2) * a) * Polynomial.X).prod ∧
    ∀ j ∈ Finset.Icc 1 (N + 1), d.θ (d.s (D.pl u 0) j) = UnitaryTraceFormula.ev (D.pl u 0) (N + 1) j A
  sph_out : ∀ u ∈ Sh.fixedPrimes F, u ∈ V → u ∉ S.primes → D.pl u 0 ∉ d.Sf
  off : ∀ w ∉ d.Sf, ∃ u ∈ Sh.fixedPrimes F, u ∈ V ∧ u ∉ S.primes ∧ D.pl u 0 = w
  torus : ∀ u ∈ S.primes, ∀ (t : Fin (N + 1) → (AdelicSymplecticBasics.Fv D.K (D.pl u 0))ˣ) (z : GL (Fin (N + 1)) (AdelicSymplecticBasics.Fv D.K (D.pl u 0))),
    (∀ i, Valued.v ((t i : AdelicSymplecticBasics.Fv D.K (D.pl u 0))) = 1) → z.val = Matrix.diagonal (fun i => (t i : AdelicSymplecticBasics.Fv D.K (D.pl u 0))) →
    ∃ h : ArithmeticGroupCohomology.localToAdelicGL (D.pl u 0) z ∈ d.L.K, ((d.L.χ ⟨_, h⟩ : ℂˣ) : ℂ) = ∏ i, ι (ie (e.δ i (D.toH S (locUnit D _ (t i)))))
  unip : ∀ u ∈ S.primes, ∀ z : GL (Fin (N + 1)) (AdelicSymplecticBasics.Fv D.K (D.pl u 0)), (∀ i j, j < i → z.val i j = 0) →
    (∀ i, z.val i i = 1) → (∀ i j, Valued.v (z.val i j) ≤ 1) → ∃ h : ArithmeticGroupCohomology.localToAdelicGL (D.pl u 0) z ∈ d.L.K, d.L.χ ⟨_, h⟩ = 1

def heckeElementOverField (D : Sh.Num F) (N : ℕ) (m : AdelicSymplecticBasics.Pl D.K → ℕ) (w : AdelicSymplecticBasics.Pl D.K) (e : Fin N → ℤ) : MonoidAlgebra ℂ (ArithmeticGroupCohomology.GLa D.K N) :=
  ThetaMeasures.ut (E := D.fld) N m w e

structure MatchesOnK {N : ℕ} {S : F.Lev} {O : Type} [CommRing O] [Algebra ℤ_[p] O] (D : Sh.Num F) (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p])
    (k : F.Prime → Fin N → ℤ) (V : Set F.Prime) (e : Sh.Eig N S O) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin N)) : Prop where
  sph : ∀ v ∈ Sh.fixedPrimes F, v ∈ V → v ∉ S.primes → ∃ α : Fin N → ℂ, AutomorphicRepresentationsGL.HeckeM (Pi.loc (D.pl v 0)) α ∧
    (e.hecke v).map (ι.comp ie) = ∏ i, (1 - Polynomial.C (α i) * Polynomial.X)
  lev : ∀ v ∈ S.primes, ∃ ξ : Fin N → (AdelicSymplecticBasics.Fv D.K (D.pl v 0))ˣ →* ℂˣ,
    (∀ i (g : F.G), g.1 ∈ v.place.I → ∀ x : (AdelicSymplecticBasics.Fv D.K (D.pl v 0))ˣ, D.lim S (fun _ => locUnit D _ x) = S.loc v.place g →
      ι (ie (e.δ i (D.lim S (fun _ => locUnit D _ x)))) =
        (ξ i x : ℂ) * ι (ie (algebraMap ℤ_[p] O (F.ε g))) ^ (if Gal.Wild v then k v i else 0)) ∧
    ∃ y : (Pi.loc (D.pl v 0)).Y, y ≠ 0 ∧
    (∀ (t : Fin N → (AdelicSymplecticBasics.Fv D.K (D.pl v 0))ˣ) (z : GL (Fin N) (AdelicSymplecticBasics.Fv D.K (D.pl v 0))), (∀ i, Valued.v ((t i : AdelicSymplecticBasics.Fv D.K (D.pl v 0))) = 1) →
      z.val = Matrix.diagonal (fun i => (t i : AdelicSymplecticBasics.Fv D.K (D.pl v 0))) → (Pi.loc (D.pl v 0)).π z y = (∏ i, (ξ i (t i) : ℂ)) • y) ∧
    ∀ u : GL (Fin N) (AdelicSymplecticBasics.Fv D.K (D.pl v 0)), (∀ i j, j < i → u.val i j = 0) →
      (∀ i, u.val i i = 1) → (∀ i j, Valued.v (u.val i j) ≤ 1) → (Pi.loc (D.pl v 0)).π u y = y

abbrev MatchesK {N : ℕ} {S : F.Lev} {O : Type} [CommRing O] [Algebra ℤ_[p] O] (D : Sh.Num F) (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p])
    (k : F.Prime → Fin N → ℤ) (e : Sh.Eig N S O) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin N)) : Prop := MatchesOnK D ι ie k Set.univ e Pi

structure FitsK {N : ℕ} {S : F.Lev} {O : Type} [CommRing O] [Algebra ℤ_[p] O] (D : Sh.Num F) (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p])
    (k : F.Prime → Fin (N + 1) → ℤ) (V : Set F.Prime) (e : Sh.Eig (N + 1) S O) (d : Data D (N + 1)) : Prop where
  sph : ∀ u ∈ Sh.fixedPrimes F, u ∈ V → u ∉ S.primes → ∃ A : Multiset ℂ, A.card = N + 1 ∧
    (e.hecke u).map (ι.comp ie) = (A.map fun a => 1 - Polynomial.C ((SymplecticTransfer.qv (D.pl u 0) : ℂ) ^ ((N : ℂ) / 2) * a) * Polynomial.X).prod ∧
    ∀ j ∈ Finset.Icc 1 (N + 1), d.θ (d.s (D.pl u 0) j) = UnitaryTraceFormula.ev (D.pl u 0) (N + 1) j A
  sph_out : ∀ u ∈ Sh.fixedPrimes F, u ∈ V → u ∉ S.primes → D.pl u 0 ∉ d.Sf
  off : ∀ w ∉ d.Sf, ∃ u ∈ Sh.fixedPrimes F, u ∈ V ∧ u ∉ S.primes ∧ D.pl u 0 = w
  lev : ∃ m : AdelicSymplecticBasics.Pl D.K → ℕ, d.L = ThetaMeasures.principalCongruenceLevel₄ D.fld (N + 1) m ∧ (∀ w, ¬ ThetaMeasures.Above p w → m w = 0) ∧
    (∀ u ∈ S.primes, 0 < m (D.pl u 0)) ∧
    (∀ u ∈ S.primes, ∃ ξ : Fin (N + 1) → (AdelicSymplecticBasics.Fv D.K (D.pl u 0))ˣ →* ℂˣ,
      (∀ i (g : F.G), g.1 ∈ u.place.I → ∀ x : (AdelicSymplecticBasics.Fv D.K (D.pl u 0))ˣ, D.lim S (fun _ => locUnit D _ x) = S.loc u.place g →
        ι (ie (e.δ i (D.lim S (fun _ => locUnit D _ x)))) =
          (ξ i x : ℂ) * ι (ie (algebraMap ℤ_[p] O (F.ε g))) ^ (if Gal.Wild u then k u i else 0)) ∧
      ∀ (t : Fin (N + 1) → (AdelicSymplecticBasics.Fv D.K (D.pl u 0))ˣ) (z : GL (Fin (N + 1)) (AdelicSymplecticBasics.Fv D.K (D.pl u 0))),
        (∀ i, Valued.v ((t i : AdelicSymplecticBasics.Fv D.K (D.pl u 0))) = 1) → z.val = Matrix.diagonal (fun i => (t i : AdelicSymplecticBasics.Fv D.K (D.pl u 0))) →
        ∃ τ : d.T, d.a.op τ - ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL (D.pl u 0)) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (D.pl u 0) (N + 1) (m (D.pl u 0))) z ∈ d.L.ideal ∧
          d.θ τ = ∏ i, (ξ i (t i) : ℂ)) ∧
    (∀ u ∈ S.primes, ∃ e' : Fin (N + 1) → ℤ, StrictAnti e' ∧
      ∃ τ : d.T, d.a.op τ - heckeElementOverField D (N + 1) m (D.pl u 0) e' ∈ d.L.ideal ∧ d.θ τ ≠ 0) ∧
    (∀ u ∈ S.primes, ∃ x : Fin (N + 1) → ℂ, (∀ i, ∃ σ : F.G, x i = ι (ie ((e.δ i (S.loc u.place σ) : Oˣ) : O))) ∧
      ∀ e' : Fin (N + 1) → ℤ, Antitone e' →
        ∃ τ : d.T, d.a.op τ - heckeElementOverField D (N + 1) m (D.pl u 0) e' ∈ d.L.ideal ∧ d.θ τ = ∏ i, x i ^ e' i)

end ArtinAllFieldsProofs.EigensystemMatching
