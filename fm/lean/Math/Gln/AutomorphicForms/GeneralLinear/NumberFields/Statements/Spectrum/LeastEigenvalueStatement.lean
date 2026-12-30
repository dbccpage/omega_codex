import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.ClassicalForms.Statement

open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.ClassicalForms
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Least2
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

section
variable {E : Type} [Field E] [NumberField E] [Algebra K E] (r : Gal(E/K) → Matrix (Fin d) (Fin d) ℂ)
variable (K) in
def lower (Q : Pl E) (i : ℕ) : Subgroup Gal(E/K) := (Q.asIdeal ^ (i + 1)).inertia Gal(E/K)
def fixed (Q : Pl E) (i : ℕ) : Submodule ℂ (Fin d → ℂ) := ⨅ σ ∈ lower K Q i, LinearMap.ker (r σ - 1).toLin'
def exponent (Q : Pl E) : ℚ := ∑ᶠ i : ℕ, (Nat.card (lower K Q i) : ℚ) / Nat.card (lower K Q 0) * (d - Module.finrank ℂ (fixed r Q i))
def IsArtin (a : Pl K → ℕ) (β : Pl K → Multiset ℂ) : Prop := ∀ Q : Pl E, exponent r Q = a (Q.under (𝓞 K)) ∧
  ∀ σ : Gal(E/K), (∀ x : 𝓞 E, σ • x - x ^ Ideal.absNorm (Q.under (𝓞 K)).asIdeal ∈ Q.asIdeal) →
    ∃ h : ∀ w ∈ fixed r Q 0, (r σ).toLin' w ∈ fixed r Q 0, ((r σ).toLin'.restrict h).charpoly.roots = β (Q.under (𝓞 K))
def AtInfinity (x : ℂ) : Prop := ∀ (ι : E →+* ℂ) (σ : Gal(E/K)), (∀ y, ι (σ y) = conj (ι y)) → (r σ).trace = x
end

def OnInvariants (r : GaloisGroup K → GL (Fin d) ℂ) (v : Pl K) (c : ℂ) : Prop := ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal →
  ∀ σ : GaloisGroup K, (∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) → ∃ w ≠ 0, (∀ τ : GaloisGroup K, (∀ x, τ • x - x ∈ 𝔓) → (r τ).val *ᵥ w = w) ∧ (r σ).val *ᵥ w = c • w
structure Attached (π : CuspidalRep K) (r : GaloisRep K ℂ d) : Prop where
  finite : (Set.range r).Finite
  simple : Simple fun σ => (r σ).val
  unramified (v) : π.conductor v = 0 → HasPolynomial r v (monic (π.roots v))
  roots : ∃ k > 0, ∀ v, ∀ c ∈ π.roots v, c ^ k = 1 ∧ OnInvariants r v c

def bottom (m : ℕ) : ℝ := (((m : ℝ) + 1) ^ 3 - (m + 1)) / 24

structure Tied {N : ℕ} (χ : DirichletCharacter ℂ N) (l : Multiset ℂ) (φ : GL (Fin 2) ℝ → ℂ) (π : CuspidalRep ℚ) : Prop where
  rank : π.n = 2
  infinite (τ) : π.exponents τ = l
  conductor (p : ℕ) (v) : q v = p → π.conductor v ≤ N.factorization p
  hecke (p : ℕ) (v) : q v = p → ¬ p ∣ N → (π.roots v).prod = χ p ∧ ∃ c, IsInverseEulerSeries c (π.roots v) ∧ ∀ j x, HeckeEigen χ (p ^ j) φ x → x = c j
  level (p : ℕ) (v c) : q v = p → p ∣ N → (∀ g, Tm χ p φ g = c * φ g) → c = 0 ∨ c ∈ π.roots v

section
variable {m N : ℕ} (χ : DirichletCharacter ℂ N)
def anti {n : ℕ} (C : Fin n → Fin n → ℕ) (a b : Fin n) : ℕ := C b.rev a.rev
def HeckeDeterminantOperator (k : ℕ) (φ : GL (Fin (m + 1)) ℝ → ℂ) (g : GL (Fin (m + 1)) ℝ) : ℂ :=
  ((√k : ℝ) : ℂ)⁻¹ ^ m * ∑ C ∈ HermiteNormalForms (m + 1) k, χ (C 0 0) * φ ((realGLOfMatrix (anti C))⁻¹ * g)
def Roots (p : ℕ) (b : Multiset ℂ) (φ : GL (Fin (m + 1)) ℝ → ℂ) : Prop := ∃ c, IsInverseEulerSeries c b ∧ ∀ j, HeckeDeterminantOperator χ (p ^ j) φ = c j • φ
def Det (β : ℕ → Multiset ℂ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → (β p).prod = χ p
variable (m)
def Space (l : Multiset ℂ) : Set (GL (Fin (m + 1)) ℝ → ℂ) := {φ | φ = 0 ∨ IsMaassCuspFormGammaZero χ l φ}
def Part (l : Multiset ℂ) (β : ℕ → Multiset ℂ) : Set (GL (Fin (m + 1)) ℝ → ℂ) := {φ ∈ Space m χ l | ∀ᶠ p : ℕ in atTop, p.Prime → Roots χ p (β p) φ}
def Eigenspace (c : ℂ) : Set (GL (Fin (m + 1)) ℝ → ℂ) := {φ | φ = 0 ∨ LapFn N c φ ∧ ∀ γ : SpecialLinearGroup (Fin (m + 1)) ℤ,
  (∀ b : Fin m, (N : ℤ) ∣ γ.val (Fin.last m) b.castSucc) → ∀ g, φ (integralToRealGL γ * g) = χ (γ.val (Fin.last m) (Fin.last m) : ℤ) * φ g}
end

structure Data where
  f : ℕ
  e : ℕ
  β : ℕ → Multiset ℂ
  pos : 0 < f
  le : e ≤ 1
  off : ∀ p : ℕ, ¬ p.Prime → β p = 0
structure IsSystem (m : ℕ) (l : Multiset ℂ) (x : Data) : Prop where
  roots : ∀ p : ℕ, p.Prime → 0 ∉ x.β p ∧ (x.β p).card ≤ m + 1 ∧ ((x.β p).card = m + 1 ↔ ¬ p ∣ x.f)
  char : ∃ χ : DirichletCharacter ℂ x.f, Det χ x.β
  dim : ∀ N ≠ 0, ∀ χ : DirichletCharacter ℂ N, Set.finrank ℂ (Part m χ l x.β) = if x.f ∣ N ∧ Det χ x.β then dn (m + 1) (N / x.f) else 0
  eigen : ∀ N ≠ 0, ∀ χ : DirichletCharacter ℂ N, ∀ φ ∈ Part m χ l x.β, (∀ g, φ (blockScalarDiagonal 1 (-1) * g) = (-1) ^ x.e * φ g) ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ N / x.f → Roots χ p (x.β p) φ ∧ Tm χ p φ = (x.β p).esymm m • φ
def Data.HasConductorAndEulerFactors (x : Data) (π : CuspidalRep ℚ) : Prop := ∀ (p : ℕ) v, q v = p → π.conductor v = x.f.factorization p ∧ π.roots v = x.β p
def Data.Belongs (x : Data) {E : Type} [Field E] [NumberField E] (r : Gal(E/ℚ) →* GL (Fin d) ℂ) : Prop :=
  IsArtin (fun σ => (r σ).val) (fun v => x.f.factorization v.asIdeal.absNorm) (fun v => x.β v.asIdeal.absNorm) ∧ AtInfinity (fun σ => (r σ).val) ((-1) ^ x.e * d)

def ofWeight (π : CuspidalRep ℚ) (k : ℕ) (𝔫 : Pl ℚ → ℕ) : Set (AlternatingMap ℝ (Fin π.n → ℝ) (G ℚ π.n → ℂ) (Fin k)) :=
  {Φ | (∀ (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) (o : GL (Fin π.n) ℝ) x g, o.val * o.valᵀ = 1 → Φ x (g * infinitePlaceEmbedding w e o) = Φ (fun a => o.val *ᵥ x a) g) ∧
    ∀ x, (Φ x = 0 ∨ Φ x ∈ π.forms) ∧ ∀ v, HasLevel v (𝔫 v) (Φ x)}
def HasWeight (π : CuspidalRep ℚ) (k : ℕ) : Prop :=
  (∀ j : Pl ℚ →₀ ℕ, Set.finrank ℂ (ofWeight π k (π.conductor + j)) = j.prod fun _ x => (π.n - 1 + x).choose (π.n - 1)) ∧
  ∀ k' (𝔫 : Pl ℚ →₀ ℕ), ∀ Φ ∈ ofWeight π k' 𝔫, Φ ≠ 0 → k' = k ∧ π.conductor ≤ 𝔫

structure Newforms (m : ℕ) : Prop where
  atkinLehner : ∀ N ≠ 0, ∀ (χ : DirichletCharacter ℂ N) l, ∃ (U : Submodule ℂ (GL (Fin (m + 1)) ℝ → ℂ)) (S : Finset Data),
    (U : Set _) = Space m χ l ∧ FiniteDimensional ℂ U ∧ (∀ x, x ∈ S ↔ IsSystem m l x ∧ x.f ∣ N ∧ Det χ x.β) ∧
    U = Submodule.span ℂ (⋃ x ∈ S, Part m χ l x.β) ∧ Module.finrank ℂ U = ∑ x ∈ S, dn (m + 1) (N / x.f)
  toCusp (l x) : IsSystem m l x → ∃ π : CuspidalRep ℚ, π.n = m + 1 ∧ (∀ τ, π.exponents τ = l) ∧ x.HasConductorAndEulerFactors π ∧ ∃ Λ, IsCompletion {π} (l.map ((x.e : ℂ) + ·)) 0 Λ
  ofCusp (π : CuspidalRep ℚ) (l : Multiset ℂ) (e : ℕ) (T Λ) : π.n = m + 1 → e ≤ 1 → (∀ z ∈ l, z.re = 0) → l.sum = 0 → IsCompletion {π} (l.map ((e : ℂ) + ·)) T Λ →
    ∃ x, IsSystem m l x ∧ x.e = e ∧ x.HasConductorAndEulerFactors π

structure Bottom (m : ℕ) : Prop where
  zero (N : ℕ) (φ : GL (Fin (m + 1)) ℝ → ℂ) : LapFn N (bottom m) φ ↔ MaassFn N (Multiset.replicate (m + 1) 0) φ
  space (N : ℕ) (χ : DirichletCharacter ℂ N) : Eigenspace m χ (bottom m) = Space m χ (Multiset.replicate (m + 1) 0)
  attached (N : ℕ) (χ : DirichletCharacter ℂ N) (l) (φ : GL (Fin (m + 1)) ℝ → ℂ) : IsMaassCuspFormGammaZero χ l φ → LapAt (MonoidHom.id _) φ (bottom m) → l = Multiset.replicate (m + 1) 0 ∧
    ∃ (π : CuspidalRep ℚ) (r : GaloisRep ℚ ℂ (m + 1)), π.n = m + 1 ∧ Attached π r ∧
      ∀ (p : ℕ) v, q v = p → ¬ p ∣ N → π.conductor v = 0 ∧ ∀ c : ℕ → ℂ, (∀ j, HeckeEigen χ (p ^ j) φ (c j)) → IsInverseEulerSeries c (π.roots v)
  system (x) : IsSystem m (Multiset.replicate (m + 1) 0) x ↔
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (r : Gal(E/ℚ) →* GL (Fin (m + 1)) ℂ), (Simple fun σ => (r σ).val) ∧ x.Belongs r
  data (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin (m + 1)) ℂ) (e : ℕ) : (Simple fun σ => (r σ).val) →
    AtInfinity (fun σ => (r σ).val) ((-1) ^ e * (m + 1)) → ∃ x : Data, x.Belongs r
  strict (N : ℕ) : Squarefree N → ∀ c, ∀ φ ∈ Eigenspace m (1 : DirichletCharacter ℂ N) c, φ ≠ 0 → ∃ x : ℝ, c = x ∧ bottom m < x
  attained : ∃ (N : ℕ) (χ : DirichletCharacter ℂ N) (φ : GL (Fin (m + 1)) ℝ → ℂ), IsMaassCuspFormGammaZero χ (Multiset.replicate (m + 1) 0) φ ∧
    LapFn N (bottom m) φ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ c : ℕ → ℂ, ∀ j, HeckeEigen χ (p ^ j) φ (c j)

open Classical2 (Normal roots) in
def Powers : Prop := ∀ t N f b e η, Squarefree N → Normal (.maass t) (1 : DirichletCharacter ℂ N) f b e η → ∀ k > 0, ∃ x,
  IsSystem k ((Multiset.range (k + 1)).map fun j : ℕ => ((k : ℂ) - 2 * j) * t * Complex.I) x ∧ x.f = N ^ k ∧ x.e = e * k % 2 ∧ Det (1 : DirichletCharacter ℂ x.f) x.β ∧
    ∀ p : ℕ, p.Prime → x.β p = symmetric k (roots (1 : DirichletCharacter ℂ N) b p)

structure Free : Prop where
  newforms : ∀ m > 0, Newforms m
  least : ∀ m > 0, Bottom m
  maass (N : ℕ) (χ : DirichletCharacter ℂ N) (l φ) : IsMaassCuspFormGammaZero (n := 1) χ l φ → ∃ π, Tied χ l φ π
  quarter (N : ℕ) (χ : DirichletCharacter ℂ N) (l φ) : IsMaassCuspFormGammaZero (n := 1) χ l φ → LapAt (MonoidHom.id _) φ (1 / 4) → ∃ (π : CuspidalRep ℚ) (r : GaloisRep ℚ ℂ 2), Tied χ l φ π ∧ Attached π r ∧
    (∀ σ ζ (c : ℕ), IsPrimitiveRoot ζ N → σ ζ = ζ ^ c → (r σ).val.det = χ c) ∧
    ∀ σ (ι : AlgebraicClosure ℚ →+* ℂ), (∀ z, ι (σ z) = conj (ι z)) → r σ = 1 ∨ r σ = -1
  weights (π : CuspidalRep ℚ) (τ) : 2 ≤ π.n → (∀ z ∈ π.exponents τ, z.re = 0) → ∃ k, HasWeight π k ∧ (∀ μ T Λ, IsCompletion {π} μ T Λ → μ.countP (·.re = 1) = k) ∧
    (π.exponents τ = Multiset.replicate π.n 0 → ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin π.n) ℂ),
      IsArtin (fun σ => (r σ).val) π.conductor π.roots → AtInfinity (fun σ => (r σ).val) (π.n - 2 * k))
  powers : Powers

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  attached (π : CuspidalRep K) : (∀ τ, π.exponents τ = Multiset.replicate π.n 0) → ∃ r : GaloisRep K ℂ π.n, Attached π r
  conductor (r : Artin K) (P : Isobaric K) : IsGalois ℚ r.N → r.Gives P → IsArtin (fun σ => (r.ρ σ).val) P.conductor P.roots
  toArtin (π : CuspidalRep K) : (∀ τ, π.exponents τ = Multiset.replicate π.n 0) → ∃ r : Artin K, IsGalois ℚ r.N ∧ r.Gives {π}
  ofArtin (E : Type) [Field E] [NumberField E] [Algebra K E] [IsGalois ℚ E] (d : ℕ) (r : Gal(E/K) →* GL (Fin d) ℂ) : (Simple fun σ => (r σ).val) →
    ∃ π : CuspidalRep K, π.n = d ∧ (∀ τ, π.exponents τ = Multiset.replicate d 0) ∧ IsArtin (fun σ => (r σ).val) π.conductor π.roots

structure Group (𝒢 : FieldClass) (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  parameter (d : ℕ) (r : GaloisRep K ℂ d) (P : Isobaric K) (ε : AlgebraicClosure K →+* Qbar) (z σ) : (Set.range r).Finite →
    (∀ᶠ v in cofinite, HasPolynomial r v (monic (P.roots v))) → (∀ a, ε (σ a) = L.gal z (ε a)) → L.χ (ε.comp (algebraMap K _)) P z = (r σ).val.trace

end GeneralLinearForms.MainStatements₂.Least2
