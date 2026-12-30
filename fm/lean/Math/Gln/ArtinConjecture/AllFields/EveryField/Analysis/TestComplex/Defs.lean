import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R : Type} [Field K] [NumberField K] [CommRing R]

variable (N R) in
structure LocalMonoidModule (L : PField p) where
  M : Type
  [group : AddCommGroup M]
  [module : Module R M]
  A : GL (Fin N) L → Module.End R M

attribute [instance] LocalMonoidModule.group LocalMonoidModule.module

section
variable {L : PField p} [FiniteDimensional ℚ_[p] L]

def normUnitPart (z : L) : NormalClosureIntegers L := Function.invFun Subtype.val
  (algebraMap ℚ_[p] (PadicAlgCl p) (Algebra.norm ℚ_[p] z / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] z).valuation))

def LocalMonoidModule.of {M : Type} [AddCommGroup M] [Module (NormalClosureIntegers L)[X] M] (A : GL (Fin N) L → Module.End (NormalClosureIntegers L)[X] M) (k : ℤ) (j : NormalClosureIntegers L →+* R) (w : R) : LocalMonoidModule N R L :=
  letI := (Polynomial.eval₂RingHom j w).toAlgebra
  ⟨R ⊗[(NormalClosureIntegers L)[X]] M, fun x => j (normUnitPart (x.val.det ^ k)) • (A x).baseChange R⟩

def LocalMonoidModule.rows (𝒱 : Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R) : LocalMonoidModule N R L :=
  ⟨(Emb p L → 𝒱.d) → R, fun x => j (normUnitPart (x.val.det ^ k)) • ((rho 𝒱 x).map j).vecMulLinear⟩

def LocalMonoidModule.ofRow (s) (𝒱 : Weight N) (k) (j : NormalClosureIntegers L →+* R) : (rows 𝒱 k j).M →ₗ[R] (of (Crit.act s 𝒱) k j 0).M :=
  letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  Fintype.linearCombination R fun u : Emb p L → 𝒱.d => (1 : R) ⊗ₜ[(NormalClosureIntegers L)[X]] Crit.of s 𝒱 (An.gen s 𝒱 u 0)
end

variable (p K) in
structure Places where
  ι : Type
  [fin : Fintype ι]
  pl : ι ↪ Pl K
  𝒦 : ι → PField p
  [dim : ∀ u, FiniteDimensional ℚ_[p] (𝒦 u)]
  [quad : ∀ u, HasQuad (𝒦 u)]
  π : ∀ u, Af K →+* 𝒦 u
  cont : ∀ u, Continuous (π u)
  onto : ∀ u, Function.Surjective (π u)
  ker : ∀ u x, π u x = 0 ↔ ArtinAllFields.Cx.ev (pl u) x = 0
  ϖ : ∀ u, (𝒦 u)ˣ
  q : ι → ℕ
  unif : ∀ u, IsUnif (ϖ u) (q u)
  s : ι → Bool

namespace Places
attribute [instance] fin dim quad
variable (V : Places p K)

abbrev set : Set (Pl K) := .range V.pl
abbrev loc (u) : GA K N →* GL (Fin N) (V.𝒦 u) := Matrix.GeneralLinearGroup.map (V.π u)
def inc (u) (x : GL (Fin N) (V.𝒦 u)) : GA K N := Classical.epsilon fun g => part {V.pl u} g = g ∧ V.loc u g = x

variable (N) in
def J : Subgroup (GA K N) := MonoidHom.eqLocus (part V.set) (.id _) ⊓ ⨅ u, (iwahoriSubgroup₈ (V.𝒦 u) N).comap (V.loc u)

variable (M M' : ∀ u, LocalMonoidModule N R (V.𝒦 u))

abbrev rep : Rep.{0} R (V.J N) := .of (X := ⨂[R] u, (M u).M) <|
  Classical.epsilon fun ρ => ∀ g : V.J N, ρ g = PiTensorProduct.map fun u => (M u).A (V.loc u g.1⁻¹)

abbrev ind : Rep.{0} R (GA K N) := (compactInductionFunctor R V.set (V.J N)).obj (V.rep M)

def hecke (u) (h : IwahoriModuleEnd (V.𝒦 u) N) : V.ind M ⟶ V.ind M := Classical.epsilon fun T => ∀ f, (T.hom f).1 =
  h.op (fun x φ a => PiTensorProduct.map (Function.update (fun v => (1 : Module.End R (M v).M)) u ((M u).A x)) (φ (a * (V.inc u x)⁻¹))) f.1

variable (e : ℕ) (x : V.ι → Fin N → R)

def op (a : V.ι × Fin N) : V.ind M ⟶ V.ind M :=
  (p ^ (e * (N - a.2)) * V.q a.1 ^ (N - a.2).choose 2) • V.hecke M a.1 (.U N (V.ϖ a.1) a.2) - (∏ i ∈ .Ici a.2, x a.1 i) • 𝟙 _

def ops : Kos (V.ι × Fin N) (Rep.{0} R (GA K N)) := .of (one.obj (V.ind M)) fun a => one.map (V.op M e x a)

def test : RepCochainComplex R (GA K N) := kos.obj (V.ops M e x)

def incl : one.obj (V.ind M) ⟶ V.test M e x := (V.ops M e x).incl _

variable {M M'} (φ : ∀ u, (M u).M →ₗ[R] (M' u).M)

def indMap : V.ind M ⟶ V.ind M' := (compactInductionFunctor R V.set (V.J N)).map (lin _ _ (PiTensorProduct.map φ))

def map : V.test M e x ⟶ V.test M' e x := if h : ∃ f : V.ops M e x ⟶ V.ops M' e x, f.1 = one.map (V.indMap φ) then kos.map h.choose else 0

variable (𝒱 : Weight N) (k : V.ι → ℤ) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R)

abbrev crit (w : R) (u) : LocalMonoidModule N R (V.𝒦 u) := .of (Crit.act (V.s u) 𝒱) (k u) (j u) w
abbrev alg (u) : LocalMonoidModule N R (V.𝒦 u) := .rows 𝒱 (k u) (j u)

def toCrit : V.test (V.alg 𝒱 k j) e x ⟶ V.test (V.crit 𝒱 k j 0) e x := V.map e x fun u => LocalMonoidModule.ofRow (V.s u) 𝒱 (k u) (j u)

def ordRoots (a : V.ι → Fin N → Rˣ) (u : V.ι) (i : Fin N) : R := V.q u ^ (𝒱.hw i + i.rev) * a u i

def IsOrd [Algebra ℤ_[p] R] (X : Side p K) (δ : Fin N → (Af K)ˣ →* Rˣ) (a : V.ι → Fin N → Rˣ) : Prop :=
  ∀ b t, X.IsTri b t → ∀ n : V.ι → Fin N → ℤ, (∀ u i, ‖V.loc u b i i‖ = ‖(V.ϖ u).val‖ ^ n u i) →
    (X.wt V.set δ t : R) = ∏ u, ∏ i, j u (normUnitPart (V.loc u b i i ^ (k u + 𝒱.hw i))) * ↑(a u i ^ (-n u i))

end Places
end ArtinAllFields.EF.An
