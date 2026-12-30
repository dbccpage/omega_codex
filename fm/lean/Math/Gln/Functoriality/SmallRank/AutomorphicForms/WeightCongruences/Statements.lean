import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Congruences
open NumberField IsDedekindDomain Polynomial
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.Cg
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement

def HeckePolynomialUniqueness : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (A : UnitaryTraceComparison.Arch N (E := k) B) (a : UnitaryBaseChange.HighestWeightDatum A) (π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → a.κ → ℂ)),
  Unr k → Odd N → 1 < N → DefiniteUnitaryGroup.Datum B N C S → UnitaryBaseChange.ConstA a π →
  ∀ (w : Pl k) (ψ ψ' : DefiniteUnitaryGroup.Spl B N w) (H H' : ℂ[X]), conjPlace k w ≠ w →
    HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ H → HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ' H' →
    H = H'

def CgL : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (A : UnitaryTraceComparison.Arch N (E := k) B) (a : UnitaryBaseChange.HighestWeightDatum A) (π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → a.κ → ℂ)) (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ), Unr k → Odd N → 1 < N → DefiniteUnitaryGroup.Datum B N C S → UnitaryBaseChange.ConstA a π →
  (∀ w ∈ S, ∃ σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ) →
  (∀ w, conjPlace k w = w → ∀ H, DefiniteUnitaryGroup.Hyp B N C w H → DefiniteUnitaryGroup.HasNonzeroFixedVector (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π H) →
  (∀ w : Pl k, (l : 𝓞 k) ∈ w.asIdeal → conjPlace k w ≠ w ∧ w ∉ S) →
  ∀ W₀ : Finset (Pl k), W₀.card ≤ 1 →
  (∀ w ∈ W₀, ∃ (ψ : DefiniteUnitaryGroup.Spl B N w) (H : ℂ[X]), HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ H) →
  ∃ (R : Finset (Pl k)) (α : Pl k × ℕ → Ol l) (J : ℕ → Type) (_ : ∀ m, Fintype (J m))
    (b : ∀ m, J m → Pl k × ℕ → Ol l) (ρ : ∀ m, J m → Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)),
    Disjoint R W₀ ∧
    (∀ m Q, (∀ j, MvPolynomial.eval (b m j) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval α Q) ∧
    (∀ w ∉ R, conjPlace k w ≠ w → (l : 𝓞 k) ∉ w.asIdeal → ∃ ψ : DefiniteUnitaryGroup.Spl B N w, HasHeckePolynomialAt C (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix a.κ a.κ ℂ) π ψ
      (hpoly N (qw w) fun j => ι (α (w, j)))) ∧
    ∀ m j, DefiniteUnitaryGroup.Const (DefiniteUnitaryGroup.RationalPoints B C) (tr1 _) (ρ m j) ∧ (∀ w ∈ S, ∃ σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent (ρ m j) w σ) ∧
      (∀ w, conjPlace k w = w → ∃ H, DefiniteUnitaryGroup.Hyp B N C w H ∧ DefiniteUnitaryGroup.HasNonzeroFixedVector UnitaryBaseChange.t1 (ρ m j) H) ∧
      ∀ w ∉ R, conjPlace k w ≠ w → (l : 𝓞 k) ∉ w.asIdeal → ∃ ψ : DefiniteUnitaryGroup.Spl B N w, HasHeckePolynomialAt C (tr1 _) (ρ m j) ψ
        (hpoly N (qw w) fun i => ι (b m j (w, i)))

def SplitFrobeniusDensity₃ : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k], Base k E₀ → ∀ (R : Finset (Pl k))
  (Bp : Finset ℕ), (∀ p ∈ Bp, p.Prime) → (Gal k : Set G) ⊆ closure {g : G | ∃ (w : Pl k) (v : Over k w) (φ : G), w ∉ R ∧
    SplitE E₀ w ∧ (∀ p ∈ Bp, (p : Zb) ∉ v.P) ∧ IsFrob k v.P φ ∧ g = φ⁻¹}
end UnitarySimilitudeShimura.Cg
