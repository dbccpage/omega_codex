import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.NumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Lemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

def tx (l : Multiset ℂ) (ζ : ℂ) : ℂ := (l.map (ex · ζ)).sum
def Frame.w (F : Frame) (ζ : ℂ) : F.Z := F.ι (toWeil (expUnit₃ ζ))
structure CharacterIndependenceRules : Prop where
  cont : ∀ z, Continuous (ex z)
  norm : ∀ z ζ, ‖ex z ζ‖ = 1
  add_l : ∀ z z' ζ, ex (z + z') ζ = ex z ζ * ex z' ζ
  add_r : ∀ z ζ ζ', ex z (ζ + ζ') = ex z ζ * ex z ζ'
  pow : ∀ z ζ (j : ℕ), ex z (j * ζ) = ex z ζ ^ j
  inj : Function.Injective ex
  chars : ∀ a b : Multiset (ℂ → ℂ), (∀ χ ∈ a + b, χ 0 = 1 ∧ ∀ ζ ζ', χ (ζ + ζ') = χ ζ * χ ζ') → a.sum = b.sum → a = b
  auxiliaryMapInjective : Function.Injective tx
  dense : ∀ (X : Type) [Finite X] (σ : X → ℂ), Function.Injective σ → Dense {ζ | Function.Injective fun τ => ex (σ τ) ζ}
  w_add : ∀ (F : Frame) ζ ζ', F.w (ζ + ζ') = F.w ζ * F.w ζ'
  w_pow : ∀ (F : Frame) ζ (j : ℕ), F.w (j * ζ) = F.w ζ ^ j
  w_cont : ∀ F : Frame, Continuous F.w
def St_ex : Prop := CharacterIndependenceRules
def CharacterOfMatchingShifts : Prop := ∀ χ μ l, HasShifts χ μ → ArtinRepresentations₂.Match l μ → ∀ ζ, χ (toWeil (expUnit₃ ζ)) = tx l ζ
def St_sh : Prop := CharacterOfMatchingShifts
def Den : Prop := ∀ (F : Frame4) (r : ℕ) (d : Fin r → ℕ) (ρ : ∀ i, Param F.Z (d i)) (e : ℕ) (σ : Param F.Z e) (m : ℕ), 0 < m →
  (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ → (σ θ ^ m).val.trace = ∑ i, (ρ i θ ^ m).val.trace) → ∀ ζ, (σ (F.w ζ)).val.trace = ∑ i, (ρ i (F.w ζ)).val.trace
def St_cheb : Prop := CharacterIndependenceRules → Den
def RationalArchimedeanCharacter : Prop := ∀ (F : Frame4) (e : ℕ) (σ : Param F.Z e) (γ : Sys ℚ) L τ, IsWeaklyAutomorphic γ → HasIsobaricInfinitesimalCharacter₂ γ L →
  (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, F.IsFrobenius p θ → ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → (σ θ).val.trace = tr γ v) → ∀ ζ, (σ (F.w ζ)).val.trace = tx (L τ) ζ
def RationalCharacterImplication : Prop := CharacterOfMatchingShifts → Den → RationalArchimedeanCharacter
def NumberFieldArchimedeanCharacter : Prop := ∀ (F : Frame4) (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → ∀ (d : ℕ) (ρ : Param (F.sub K) d) α L, HasEig (F.Frob K) ρ α → HasIsobaricInfinitesimalCharacter₂ α L →
  ∀ ζ, inducedClassFunction (fun u => (ρ u).val.trace) (F.w ζ) = ∑ τ, tx (L τ) ζ
def NumberFieldCharacterImplication : Prop := RationalArchimedeanCharacter → NumberFieldArchimedeanCharacter
def Name : Prop := ∀ (F : Frame4) (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → WeakBaseChange ℚ K → AtInfinity F K
def St_name : Prop := CharacterIndependenceRules → NumberFieldArchimedeanCharacter → Name
def St_wt : Prop := CharacterIndependenceRules → Name → ∀ (F : Frame4) (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → WeakBaseChange ℚ K → Weights F K
def LiftsAtInfinityImplication : Prop := Name → Frame4 → ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → WeakBaseChange ℚ K → LiftsAtInfinity K
def ArtinAlmostEverywhere : Prop := Frame4 → ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → WeakBaseChange ℚ K → ∀ (f : Form K) S a, Par f S a → (∀ τ, HasInfinitesimalCharacter τ f.φ (Multiset.replicate f.n 0)) → IsArtin a f.n
def ArtinAlmostEverywhereImplication : Prop := Name → ArtinAlmostEverywhere

def Unz : Prop := ∀ (G : Type) [Group G] (d : ℕ) (r : G →* GL (Fin d) ℂ), (Set.range r).Finite → ∃ P : GL (Fin d) ℂ, ∀ g, (P * r g * P⁻¹).val ∈ unitaryGroup (Fin d) ℂ
def UnitarisationStatement : Prop := Unz
def Abs : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Pl K), (∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal) ∧
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal → ∃ σ : GaloisGroup K, ∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓
def St_abs : Prop := Abs
def St_irr : Prop := Unz → Abs → ∀ (F : Frame4) (K : Type) [Field K] [NumberField K], WeakInduction ℚ K → WeakBaseChange ℚ K → F.Galois K → ArtinIrreducible K
section
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] {d : ℕ}
def IsFr (Q : Pl M) (n : ℕ) (g : Gal(M/K)) : Prop := ∀ x : 𝓞 M, g • x - x ^ n ∈ Q.asIdeal
def Fits (r : Gal(M/K) →* unitaryGroup (Fin d) ℂ) (v : Pl K) (a : Multiset ℂ) : Prop := ∀ Q : Pl M, Q.under (𝓞 K) = v → ∀ g,
  (IsFr Q 1 g → r g = 1) ∧ (IsFr Q (Ideal.absNorm v.asIdeal) g → (r g).val.charpoly.roots = a)
variable (K M)
structure FrobeniusElementRules : Prop where
  onto : ∀ v : Pl K, ∃ Q : Pl M, Q.under (𝓞 K) = v
  ex : ∀ Q : Pl M, ∃ g : Gal(M/K), IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) g
  mul : ∀ (Q : Pl M) n n' (g g' : Gal(M/K)), 0 < n → IsFr Q n g → IsFr Q n' g' → IsFr Q (n * n') (g * g')
  pow : ∀ (Q : Pl M) n (g : Gal(M/K)) (j : ℕ), 0 < n → IsFr Q n g → IsFr Q (n ^ j) (g ^ j)
  div : ∀ (Q : Pl M) n (g g' : Gal(M/K)), IsFr Q n g → IsFr Q n g' → IsFr Q 1 (g * g'⁻¹)
  root : ∀ (Q : Pl M) n (g : Gal(M/K)) (m : ℕ) (ζ : M), IsPrimitiveRoot ζ m → (m : 𝓞 M) ∉ Q.asIdeal → IsFr Q n g → g ζ = ζ ^ n
  dvd : ∀ (Q : Pl M) (g : Gal(M/K)) (c e k : ℕ), Ideal.absNorm (Q.under (𝓞 K)).asIdeal = c ^ e → IsFr Q (c ^ k) g → e ∣ k
  unr : ∀ᶠ v : Pl K in cofinite, ∀ Q : Pl M, Q.under (𝓞 K) = v → ∀ g : Gal(M/K), IsFr Q 1 g → g = 1
end
def Frs : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M], FrobeniusElementRules K M
def St_fr : Prop := Frs
def Fac : Prop := ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) (r : GaloisGroup K →ₜ* GL (Fin d) ℂ), (Set.range r).Finite → ∀ m : ℕ, 0 < m →
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M) (r₀ : Gal(M/K) →* unitaryGroup (Fin d) ℂ), (∃ ζ : M, IsPrimitiveRoot ζ m) ∧
    (∀ N : ℕ, (∀ σ, r σ ^ N = 1) → ∀ g, r₀ g ^ N = 1) ∧ (∀ v a, Fits r₀ v a → HasPolynomial r v (pol a)) ∧ ∀ᶠ v in cofinite, ∀ a, HasPolynomial r v (pol a) → Fits r₀ v a
def St_fac : Prop := Unz → Abs → Frs → Fac
def Dch : Prop := ∀ (c N : ℕ) (z : ℂ), 2 ≤ c → 0 < N → z ^ N = 1 → ∃ χ : DirichletCharacter ℂ (c ^ N - 1), χ c = z
def DirichletCharacterStep : Prop := Dch
def Rig : Prop := ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E], BaseChangeExists K E → ∀ (f : Form K) S a, Par f S a →
  ∀ (m : ℕ) (X : Multiset (DirichletCharacter ℂ m)), m ≠ 0 → (∀ᶠ y : Pl E in cofinite, res E a y = X.map fun χ => χ (Ideal.absNorm y.asIdeal)) →
    ∀ y : Pl E, y.under (𝓞 K) ∉ S → (m : 𝓞 E) ∉ y.asIdeal → res E a y = X.map fun χ => χ (Ideal.absNorm y.asIdeal)
def St_rig : Prop := Rig
def Cross : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
  (∀ (E : Type) [Field E] [NumberField E] [Algebra K E], BaseChangeExists K E) → ∀ (f : Form K) S a, Par f S a → ∀ (d : ℕ) (r : Gal(M/K) →* unitaryGroup (Fin d) ℂ),
    (∀ᶠ v in cofinite, Fits r v (a v)) → ∀ (Q : Pl M) (k N : ℕ) (g : Gal(M/K)) (ζ : M), Q.under (𝓞 K) ∉ S → 0 < k → 0 < N → r g ^ N = 1 →
      IsPrimitiveRoot ζ ((Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ k) ^ N - 1) → IsFr Q (Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ k) g →
        (r g).val.charpoly.roots = (a (Q.under (𝓞 K))).map (· ^ k)
def St_cross : Prop := Frs → Dch → Rig → Cross
def ArtinEverywhereOfWeakTransfers : Prop := ArtinAlmostEverywhere → Frs → Fac → Cross → Frame4 → AllWeakTransfers → ∀ (K : Type) [Field K] [NumberField K], ArtinEverywhere K

theorem infinite_places_conclusion_of_steps : St_ex → St_sh → St_cheb → RationalCharacterImplication → NumberFieldCharacterImplication → St_name → St_wt → LiftsAtInfinityImplication → ArtinAlmostEverywhereImplication → UnitarisationStatement → St_abs → St_irr → St_fr → St_fac → DirichletCharacterStep → St_rig →
    St_cross → ArtinEverywhereOfWeakTransfers → EndInf := by
  intro ex sh den tq tk nm wt li art unz abs irr fr fac dch rig cr all F K _ _
  have n := nm ex (tk (tq sh (den ex)))
  exact ⟨fun i b => ⟨n F K i b, li n F K i b, wt ex n F K i b, irr unz abs F K i b⟩, fun t => all (art n) fr (fac unz abs fr) (cr fr dch rig) F t K⟩

end GeneralLinearForms.LanglandsGroupStatements
