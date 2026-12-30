import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.RationalField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

section
variable (E : Type) [Field E] [NumberField E]
abbrev AdeleClassK : Type := Ad E ⧸ AdeleRing.principalSubgroup (𝓞 E) E
abbrev DegOne : Type := {v : Pl E // (Ideal.absNorm v.asIdeal).Prime}
variable {E} {n : ℕ}
def IsCuspidalK (φ : G E n → ℂ) : Prop := ∀ [MeasurableSpace (AdeleClassK E)] [BorelSpace (AdeleClassK E)] (μ : Measure (Fin n → Fin n → AdeleClassK E)) [μ.IsAddHaarMeasure] (i : ℕ),
  0 < i → i < n → ∀ g, ∫ x, φ (uni (fun p : Blk n i => Quotient.out (x p.1.1 p.1.2)) * g) ∂μ = 0
structure IsCuspK (φ : G E n → ℂ) : Prop where
  ne : φ ≠ 0
  cont : Continuous φ
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  inv : ∀ (γ : GL (Fin n) E) g, φ (GeneralLinearGroup.map (algebraMap E (Ad E)) γ * g) = φ g
  cusp : IsCuspidalK φ
structure HasSatakeK (v : Pl E) (φ : G E n → ℂ) (α : Fin n → ℂ) : Prop where
  unr : ∀ κ ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g
  eig : ∀ ϖ, Unif v ϖ → ∀ j, 1 ≤ j → j ≤ n → ∀ g,
    hecke v (blockScalarDiagonal j ϖ) φ g = (√(q v) ^ (j * (n - j)) * ∑ s ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ s, α i) * φ g
structure EigenformK (n : ℕ) (E : Type) [Field E] [NumberField E] where
  φ : G E n → ℂ
  S : Finset (Pl E)
  α : Pl E → Fin n → ℂ
  cusp : IsCuspK φ
  sat : ∀ v ∉ S, HasSatakeK v φ (α v)
def EigenformK.params (f : EigenformK n E) (v : Pl E) : Multiset ℂ := Finset.univ.val.map (f.α v)
def primeDegreeK (v : Pl E) : ℕ := ArithmeticFunction.cardFactors (Ideal.absNorm v.asIdeal)
def charAt (v : Pl E) (χ : IdeleClassGroup (𝓞 E) E →ₜ* Circle) : ℂ :=
  if h : ∃ z : ℂ, ∀ ϖ : (v.adicCompletion E)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → (χ (IdeleClassGroup.ofAdicCompletion (𝓞 E) E v ϖ) : ℂ) = z then h.choose else 0
end

abbrev GaussianRationalField : Type := CyclotomicField 4 ℚ
def BaseChange (E : Type) [Field E] [NumberField E] : Prop := ∀ n ≥ 1, ∀ f : Eigenform n, ∃ l : Multiset ((m : ℕ) × EigenformK (m + 1) E), ∀ p ∉ f.S, ∀ (v : Pl E) (j : ℕ),
  Ideal.absNorm v.asIdeal = Ideal.absNorm p.asIdeal ^ j → (∀ g ∈ l, v ∉ g.2.S) ∧ (l.bind fun x => x.2.params v) = (f.params p).map (· ^ j)

def Schur {H : Type} [Group H] [TopologicalSpace H] {d : ℕ} (σ : Param H d) : Prop :=
  0 < d ∧ ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ g, Commute M (σ g).val) → ∃ c : ℂ, M = c • 1

structure Level (E : Type) [Field E] [NumberField E] (Rep : (Pl E → Multiset ℂ) → Prop) : Type 1 where
  H : Type
  [grp : Group H]
  [top : TopologicalSpace H]
  real : ℝ → H
  real_comm : ∀ t z, real t * z = z * real t
  IsFrob : Pl E → H → Prop
  ex : ∀ᶠ v in cofinite, ∃ u, IsFrob v u
  absolute : ∀ α, Rep α → ∃ (d : ℕ) (ρ : Param H d), ∀ᶠ v in cofinite, ∀ u, IsFrob v u → (ρ u).val.charpoly.roots = α v
  param : ∀ (d : ℕ) (ρ : Param H d), ∃ α, Rep α ∧ ∀ᶠ v in cofinite, ∀ u, IsFrob v u → (ρ u).val.trace = (α v).sum
  Fr : DegOne E → H
  frob : ∀ᶠ v : DegOne E in cofinite, IsFrob v.1 (Fr v)
  cheb : ∀ (d : ℕ) (σ : Param H d), Schur σ → (∀ t, σ (real t) = 1) → (fun g => (σ g).val.trace) ≠ 1 → ∀ u : ℝ → ℂ, Continuous u → HasCompactSupport u →
    Tendsto (fun x : ℝ => (∑' v : DegOne E, ((Real.log (q v.1) / q v.1 : ℝ) : ℂ) * (σ (Fr v)).val.trace * u (Real.log (q v.1) - x)).re) atTop (𝓝 0)
attribute [instance] Level.grp Level.top

structure Frame2 : Type 1 extends Frame where
  RepK : ∀ (E : Type) [Field E] [NumberField E], (Pl E → Multiset ℂ) → Prop
  rep_rat : ∀ α, RepK ℚ α ↔ Rep α
  level : ∀ (E : Type) [Field E] [NumberField E], Level E (RepK E)
  congrK : ∀ (E : Type) [Field E] [NumberField E] α β, RepK E α → (∀ᶠ v in cofinite, α v = β v) → RepK E β
  addK : ∀ (E : Type) [Field E] [NumberField E] α β, RepK E α → RepK E β → RepK E fun v => α v + β v
  tensorK : ∀ (E : Type) [Field E] [NumberField E] α β, RepK E α → RepK E β → RepK E fun v => tensor (α v) (β v)
  dualK : ∀ (E : Type) [Field E] [NumberField E] α, RepK E α → RepK E fun v => (α v).map (·⁻¹)
  induce : ∀ (E : Type) [Field E] [NumberField E] α (γ : Pl ℚ → Multiset ℂ), RepK E α → (∀ᶠ p : Nat.Primes in cofinite, ∀ w : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal → 0 ∉ γ w ∧
    ∀ T : Finset (Pl E), (∀ v, v ∈ T ↔ ((p : ℕ) : 𝓞 E) ∈ v.asIdeal) → ∀ x : ℂ, ((γ w).map fun z => 1 - z * x).prod = ∏ v ∈ T, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod) → RepK ℚ γ
  restrict : ∀ (E : Type) [Field E] [NumberField E] α (γ : Pl ℚ → Multiset ℂ), RepK ℚ γ → (∀ᶠ p : Nat.Primes in cofinite, ∀ w : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal →
    ∀ v : Pl E, ((p : ℕ) : 𝓞 E) ∈ v.asIdeal → α v = (γ w).map (· ^ primeDegreeK v)) → RepK E α
  character : ∀ (E : Type) [Field E] [NumberField E] (χ : IdeleClassGroup (𝓞 E) E →ₜ* Circle), RepK E fun v => {charAt v χ}
  gauss : ∀ n ≥ 1, ∀ f : EigenformK n GaussianRationalField, RepK GaussianRationalField f.params
  base : BaseChange GaussianRationalField

def Tower (K : Type) [Field K] [NumberField K] : Prop := ∀ 𝒯 : ∀ (k : Type) [Field k] [NumberField k], Prop, 𝒯 ℚ →
  (∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L], Group.IsSolvable Gal(L/k) → 𝒯 k → 𝒯 L) → 𝒯 K
def PrimeSteps : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Tower k → (Module.finrank k K).Prime →
  WeakInduction k K ∧ WeakBaseChange k K
def EndsOver (K : Type) [Field K] [NumberField K] : Prop := Main.Everywhere K ∧ Main.SelbergClass ℚ K ∧ C1 ℚ K ∧ BaseChangeExists ℚ K
def EndTower : Prop := Frame2 → EndsOver GaussianRationalField ∧
  (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → EndsOver K) ∧
  (PrimeSteps → ∀ (k : Type) [Field k] [NumberField k], Tower k → EndsOver k ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → C1 k K ∧ BaseChangeExists k K)

end GeneralLinearForms.LanglandsGroupStatements
