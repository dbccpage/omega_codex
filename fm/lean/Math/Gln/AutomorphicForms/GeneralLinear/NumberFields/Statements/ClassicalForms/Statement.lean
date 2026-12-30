import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter Topology Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ContDiff

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.SatakeSystemBackground (IsSpecialOrthogonalInvariant Eigen)
open GeneralLinearForms.ClassicalForms (IsMaassCuspFormGammaZero LapFn HeckeEigen IsInverseEulerSeries)

structure IsMaassForm {N : ℕ} (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) = μ * f z
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z
  growth (γ : SL(2, ℤ)) : ∃ n : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ n
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0

inductive Kind | hol (w : ℕ) | maass (t : ℝ)
def Kind.k : Kind → ℤ | .hol w => w + 1 | .maass _ => 0
def Kind.s : Kind → ℂ | .hol w => w / 2 | .maass t => t * I
def Kind.W : Kind → ℝ → ℝ
  | .hol w, y => √y ^ (w + 1) * Real.exp (-2 * π * y)
  | .maass t, y => √y * ∫ u : ℝ, Real.exp (-2 * π * y * Real.cosh u) * Real.cos (t * u)
def Kind.refl : Kind → (ℍ → ℂ) → ℍ → ℂ | .hol _, f => f | .maass _, f => fun z => f (J • z)
def Kind.shifts (e m : ℕ) : Kind → Multiset ℂ
  | .hol w => ((Multiset.range ((m + 1) / 2)).bind fun j : ℕ => {((m : ℂ) - 2 * j) * w / 2, ((m : ℂ) - 2 * j) * w / 2 + 1}) + if 2 ∣ m then {((m / 2 % 2 : ℕ) : ℂ)} else 0
  | .maass t => (Multiset.range (m + 1)).map fun j : ℕ => ((e * m % 2 : ℕ) : ℂ) + ((m : ℂ) - 2 * j) * t * I
open Polynomial in
def two (t d : ℂ) : Multiset ℂ := (X ^ 2 - C t * X + C d).roots
abbrev nm {K : Type} [Field K] [NumberField K] (v : Pl K) : ℕ := Ideal.absNorm v.asIdeal
abbrev rt (n : ℕ) : ℂ := (√(n : ℝ) : ℝ)

section
variable (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (b : ℕ → ℂ)
def IsForm : Prop := match κ with
  | .hol w => (∃ g : CuspForm (Gamma1 N) (w + 1), ⇑g = f) ∧ ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * z + γ 1 1) ^ (w + 1) * f z
  | .maass t => IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f
def hecke (p : ℕ) (z : ℍ) : ℂ := (χ p * (p : ℂ) ^ (κ.k - 1) * f (ofComplex (p * z)) + (∑ j ∈ .range p, f (ofComplex ((z + j) / p))) / p) / (√(p : ℝ) : ℂ) ^ (κ.k - 1)
def dil (d : ℕ) (z : ℍ) : ℂ := f (ofComplex (d * z))
def oldForms (N : ℕ) : Set (ℍ → ℂ) := {h | ∃ (M d : ℕ) (ψ : DirichletCharacter ℂ M) (g : ℍ → ℂ), M < N ∧ M * d ∣ N ∧ IsForm κ ψ g ∧ h = dil g d}
def peterssonIntegral₂ (N : ℕ) (g f : ℍ → ℂ) : ℂ := ∑ᶠ γ : SL(2, ℤ) ⧸ Gamma1 N, ∫ z in ModularGroup.fd, petersson κ.k g f (γ.out⁻¹ • z)
structure IsEigenform : Prop where
  pos : 0 < N
  form : IsForm κ χ f
  ne : f ≠ 0
  eigen : ∀ p : ℕ, p.Prime → ¬p ∣ N → hecke κ χ f p = b p • f
structure IsNew : Prop extends IsEigenform κ χ f b where
  new : ∀ g ∈ oldForms κ N, peterssonIntegral₂ κ N g f = 0
def Expands (c : ℤ → ℂ) : Prop := c 0 = 0 ∧ (∃ C, ∀ n, ‖c n‖ ≤ C) ∧
  ∀ z : ℍ, HasSum (fun n : ℤ => c n * κ.W (|(n : ℝ)| * z.im) * exp (2 * π * I * n * z.re)) ((√z.im : ℂ) ^ κ.k * f z)
def roots (p : ℕ) : Multiset ℂ := (two (b p) (χ p)).filter (· ≠ 0)
def Complete (β : ℕ → Multiset ℂ) (μ : Multiset ℂ) (Q : ℕ) (ε : ℂ) (Λ : ℂ → ℂ) : Prop := Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧
  ∀ s : ℂ, 2 < s.re → HasProd (fun p : Nat.Primes => ((β p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (Λ s / ((Q : ℂ) ^ (s / 2) * (μ.map fun m => Gammaℝ (s + m)).prod))
structure Normal (e : ℕ) (η : ℂ) : Prop extends IsNew κ χ f b where
  coeff : b 1 = 1 ∧ ∃ c, Expands κ f c ∧ ∀ n : ℕ, b n = √(n : ℝ) * c n
  all : ∀ p : ℕ, p.Prime → hecke κ χ f p = b p • f
  parity : e ≤ 1 ∧ κ.refl f = (-1 : ℂ) ^ e • f
  fricke : ‖η‖ = 1 ∧ ∀ z : ℍ, f (ofComplex (-1 / (N * z))) = η * (√(N : ℝ) * z : ℂ) ^ κ.k * conj (f (J • z))
def sign (e : ℕ) (η : ℂ) : ℂ := I ^ κ.k * (-1) ^ e * η
def Alike {M : ℕ} (ψ : DirichletCharacter ℂ M) (a : ℕ → ℂ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → a p = b p ∧ ψ p = χ p
end

structure AtkinLehner : Prop where
  normal : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f a}, IsNew κ χ f a → ∃ (x : ℂ), ∃ b e η, Normal κ χ (x • f) b e η
  equation : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f b e η}, Normal κ χ f b e η → (∀ p : ℕ, p.Prime → ∀ z ∈ roots χ b p, ‖z‖ < √(p : ℝ)) ∧
    ∃ Λ, Complete (roots χ b) (κ.shifts e 1) N (sign κ e η) Λ
  span : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f}, 0 < N → IsForm κ χ f → f ∈ Submodule.span ℂ
    {h | ∃ (M d : ℕ) (m : M ∣ N) (ψ : DirichletCharacter ℂ M), ∃ g a, M * d ∣ N ∧ DirichletCharacter.changeLevel m ψ = χ ∧ IsNew κ ψ g a ∧ h = dil g d}
  source : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f a}, IsEigenform κ χ f a → ∃ (M : ℕ) (ψ : DirichletCharacter ℂ M), ∃ g b e η,
    Normal κ ψ g b e η ∧ Alike χ a ψ b ∧ M ∣ N ∧ f ∈ Submodule.span ℂ (dil g '' {d | M * d ∣ N})
  unique : ∀ {κ N M} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M} {f g b a e e' η η'}, Normal κ χ f b e η → Normal κ ψ g a e' η' → Alike χ b ψ a → N = M ∧ f = g
  tfae : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f b}, IsEigenform κ χ f b → [IsNew κ χ f b, f ∉ Submodule.span ℂ (oldForms κ N),
    ∀ (M : ℕ) (ψ : DirichletCharacter ℂ M) g a, IsEigenform κ ψ g a → Alike χ b ψ a → N ≤ M].TFAE

section
variable {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) (P : Ideal (𝓞 E))
def ramification (i : ℕ) : Subgroup Gal(E/ℚ) := (P ^ (i + 1)).inertia Gal(E/ℚ)
def fixed (i : ℕ) : Submodule ℂ (Fin d → ℂ) := ⨅ σ ∈ ramification P i, LinearMap.ker ((r σ).val - 1).toLin'
def exponent : ℚ := ∑ᶠ i : ℕ, (Nat.card (ramification P i) : ℚ) / Nat.card (ramification P 0) * (d - Module.finrank ℂ (fixed r P i))
def IsArtin (β : ℕ → Multiset ℂ) (a : ℕ → ℚ) : Prop := ∀ (p : ℕ) (P : Ideal (𝓞 E)), p.Prime → P.IsPrime → (p : 𝓞 E) ∈ P → exponent r P = a p ∧
  ∀ σ : Gal(E/ℚ), (∀ x : 𝓞 E, σ • x - x ^ p ∈ P) → ∃ h : ∀ w ∈ fixed r P 0, (r σ).val.toLin' w ∈ fixed r P 0, ((r σ).val.toLin'.restrict h).charpoly.roots = β p
def Conjugation (x : ℂ) : Prop := ∀ (τ : E →+* ℂ) (c : Gal(E/ℚ)), (∀ y, τ (c y) = conj (τ y)) → (r c).val.trace = x
end
def Belongs (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) {E : Type} [Field E] [NumberField E] (r : Gal(E/ℚ) →* GL (Fin 2) ℂ) (e : ℕ) : Prop :=
  IsArtin r (roots χ b) (fun p => N.factorization p) ∧ (κ = .hol 0 ∧ Conjugation r 0 ∨ κ = .maass 0 ∧ Conjugation r (2 * (-1) ^ e))

structure Newforms : Prop where
  atkinLehner : AtkinLehner
  toArtin (κ N) (χ : DirichletCharacter ℂ N) (f b e η) : Normal κ χ f b e η → κ = .hol 0 ∨ κ = .maass 0 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (r : Gal(E/ℚ) →* GL (Fin 2) ℂ), Function.Injective r ∧ Simple (fun σ => (r σ).val) ∧ Belongs κ χ b r e
  ofArtin (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin 2) ℂ) : Simple (fun σ => (r σ).val) →
    ∃ κ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e η, Normal κ χ f b e η ∧ Belongs κ χ b r e ∧
      (∀ κ' M (ψ : DirichletCharacter ℂ M) g a e' η', Normal κ' ψ g a e' η' → Belongs κ' ψ a r e' → κ' = κ ∧ M = N ∧ g = f) ∧
      ∀ r' : Gal(E/ℚ) →* GL (Fin 2) ℂ, Belongs κ χ b r' e → ∀ σ, (r' σ).val.trace = (r σ).val.trace
  table (κ N) (χ : DirichletCharacter ℂ N) (f b e η) : Normal κ χ f b e η → (∀ p ∈ N.primeFactors,
      if N.factorization p = χ.conductor.factorization p then ‖b p‖ = 1 else if N.factorization p = 1 then p * b p ^ 2 = χ.primitiveCharacter p else b p = 0) ∧
    ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ z ∈ roots χ b p, ‖z‖ = 1
  powers (κ N f b e η) : Squarefree N → Normal κ (1 : DirichletCharacter ℂ N) f b e η → (∀ p ∈ N.primeFactors, p * b p ^ 2 = 1) ∧ ∀ m ≥ 1, ∃ ε Λ,
    (ε = 1 ∨ ε = -1) ∧ Complete (fun p => symmetric m (roots (1 : DirichletCharacter ℂ N) b p)) (κ.shifts e m) (N ^ m) ε Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2
  noQuarter (N f) : Squarefree N → IsMaassForm (1 : DirichletCharacter ℂ N) (1 / 4) f → f = 0

section
variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (s : ℂ)
structure IsAdelisation₂ (k : ℤ) (f : ℍ → ℂ) (φ : G ℚ 2 → ℂ) : Prop where
  cusp : RamanujanSelberg.IsCuspForm φ
  real (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) (g : GL (Fin 2) ℝ) : 0 < g.val.det →
    φ (infinitePlaceEmbedding w e g) = f (g • UpperHalfPlane.I) * (((√g.val.det : ℝ) : ℂ) / ((g.val 1 0 : ℝ) * I + (g.val 1 1 : ℝ))) ^ k
  rot (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) : k = 0 → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding w e) φ
  sat (v : Pl ℚ) (a) : ¬nm v ∣ N → (Sat v φ a ↔ a = two (b (nm v)) (χ (nm v)))
  inf (τ : ℚ →+* ℂ) (l) : RamanujanSelberg.HasInfinitesimalCharacter τ φ l ↔ l = {s, -s}
def IsMaass (ψ : GL (Fin 2) ℝ → ℂ) : Prop := IsMaassCuspFormGammaZero (n := 1) χ {s, -s} ψ ∧ LapFn N (1 / 4 - s ^ 2) ψ ∧
  ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ c : ℕ → ℂ, (∀ j, HeckeEigen (n := 1) χ (p ^ j) ψ (c j)) ∧ IsInverseEulerSeries c (two (b p) (χ p))
variable (N) in
def OfLevel (φ : G ℚ 2 → ℂ) : Prop := FiniteLevel φ ∧ ∀ v, HasLevel v (N.factorization (nm v)) φ
end

structure AutomorphicFormDictionary : Prop where
  eigenforms (κ N) (χ : DirichletCharacter ℂ N) (f b) : IsEigenform κ χ f b → ∃ φ, IsAdelisation₂ χ b κ.s κ.k f φ ∧ OfLevel N φ
  maass : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) (s : ℂ) f (b : ℕ → ℂ), IsMaassForm χ (1 / 4 - s ^ 2) f → f ≠ 0 → (∀ p : ℕ, p.Prime → ¬p ∣ N → hecke (.maass 0) χ f p = b p • f) →
    (∃ φ, IsAdelisation₂ χ b s 0 f φ ∧ OfLevel N φ) ∧ IsMaass χ b s fun g => f (g • UpperHalfPlane.I)

structure Attached (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) (σ : CuspidalRep ℚ) : Prop where
  vector : σ.n = 2 ∧ ∃ φ, IsAdelisation₂ χ b κ.s κ.k f φ ∧ OfLevel N φ ∧ ∃ ψ ∈ σ.forms, HEq ψ φ
  exponents (τ) : σ.exponents τ = {κ.s, -κ.s}
  finite (v) : σ.roots v = roots χ b (nm v) ∧ σ.conductor v = N.factorization (nm v)
  fricke : η = ∏ᶠ v, σ.rootNumber v
  completion : (∃ Λ, IsCompletion {σ} (κ.shifts e 1) 0 Λ ∧ Complete (roots χ b) (κ.shifts e 1) N (sign κ e η) Λ) ∧ ∀ μ T Λ, IsCompletion {σ} μ T Λ → μ = κ.shifts e 1
  bound : ∀ m ≥ 1, ∀ v, (symPow m σ).conductor v ≤ m * N.factorization (nm v)
  squarefree : Squarefree N → χ = 1 → ∀ m ≥ 1, (symPow m σ).card = 1 ∧
    (∀ v, (symPow m σ).roots v = symmetric m (roots χ b (nm v)) ∧ (symPow m σ).conductor v = m * N.factorization (nm v) ∧
      (symPow m σ).rootNumber v = if nm v ∣ N then (-rt (nm v) * b (nm v)) ^ m else 1) ∧
    ∃ Λ, IsCompletion (symPow m σ) (κ.shifts e m) 0 Λ ∧ Complete (fun p => symmetric m (roots χ b p)) (κ.shifts e m) (N ^ m) (I ^ ⌊(κ.shifts e m).sum.re⌋ * η ^ m) Λ

def FiniteOrder (σ : CuspidalRep ℚ) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in cofinite, (σ.roots v).prod ^ m = 1

structure Correspondence : Prop where
  forth (κ N) (χ : DirichletCharacter ℂ N) (f b e η) : Normal κ χ f b e η → ∃! σ, Attached κ χ f b e η σ
  back (σ : CuspidalRep ℚ) (κ : Kind) (e T Λ) : σ.n = 2 → FiniteOrder σ → (e = 0 ∨ e = 1 ∧ κ.k = 0) → IsCompletion {σ} (κ.shifts e 1) T Λ →
    ∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b η, Normal κ χ f b e η ∧ Attached κ χ f b e η σ
  evenWeight (σ : CuspidalRep ℚ) (w : ℕ) : σ.n = 2 → FiniteOrder σ → Odd w → (∀ τ, σ.exponents τ = {(w : ℂ) / 2, -((w : ℂ) / 2)}) →
    ∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b η, Normal (.hol w) χ f b 0 η ∧ Attached (.hol w) χ f b 0 η σ

def tau (n : ℕ) : ℂ := (qExpansion 1 ModularForm.discriminant).coeff n
def tau₀ (n : ℕ) : ℂ := tau n / rt n ^ 11
def HasMean (a : Pl ℚ → ℂ) (m : ℂ) : Prop := Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl ℚ | q v ≤ x}, a v) / {v : Pl ℚ | q v ≤ x}.ncard) atTop (𝓝 m)
def Arc (a : Pl ℚ → ℝ) (l c : ℝ) : Prop := ∀ x y : ℝ, l ≤ x → x ≤ y → y ≤ 2 →
  HasMean (fun v => if a v ∈ Set.Icc x y then 1 else 0) ((c * ∫ t in x..y, √(4 - t ^ 2) / (2 * π) : ℝ) : ℂ)

structure Discriminant : Prop where
  value : tau 2 = -24
  bound (n : ℕ) : ‖tau n‖ ≤ n.divisors.card * √(n : ℝ) ^ 11
  riemann (s : ℂ) : ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant s = 0 → s.re = 6
  satoTate : (∀ᶠ v : Pl ℚ in cofinite, (tau₀ (nm v)).im = 0) ∧ Arc (fun v => (tau₀ (nm v)).re) (-2) 1 ∧ Arc (fun v => ‖tau₀ (nm v)‖) 0 2
  moment : HasMean (fun v => (‖tau₀ (nm v)‖ : ℂ) ^ 4) 2 ∧ (Set.range fun v : Pl ℚ => ‖tau₀ (nm v)‖).Infinite
  adelic : ∃ φ, IsAdelisation₂ (1 : DirichletCharacter ℂ 1) tau₀ (11 / 2) 12 ModularForm.discriminant φ
  generic : ∃ σ : CuspidalRep ℚ, (∀ v, Satake {σ} v (two (tau₀ (nm v)) 1)) ∧ σ.AdjointCuspidal ∧ σ.HasDistinctExponents ∧ ∀ m, (symPow m σ).card = 1

structure Examples : Prop where
  weightOne : ∃ χ : DirichletCharacter ℂ 144, ∃ b φ, IsAdelisation₂ χ b 0 1 (fun z => ModularForm.eta (12 * z) ^ 2) φ
  maass : ∃ b s f φ, IsAdelisation₂ (1 : DirichletCharacter ℂ 1) b s 0 f φ ∧ IsMaass (1 : DirichletCharacter ℂ 1) b s fun g => f (g • UpperHalfPlane.I)
  quarter : ∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ b ψ, IsMaass χ b 0 ψ
  every (K : Type) [Field K] [NumberField K] : ∀ n ≥ 1, (∃ f : RamanujanSelberg.Form K, f.n = n ∧ Eigen f ∧ ∀ τ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l) ∧ ∃ σ : CuspidalRep K, σ.n = n
  sharp (v : Pl ℚ) : ∃ (ψ : G ℚ 2 → ℂ) (c : ℂ), RamanujanSelberg.IsCuspForm ψ ∧ IsUOperatorEigenfunction v 1 ψ c ∧ ‖c‖ = √(q v)
  constant (v : Pl ℚ) (τ : ℚ →+* ℂ) : let φ : G ℚ 2 → ℂ := fun _ => 1
    ¬RamanujanSelberg.IsCuspForm φ ∧ Sat v φ {rt (nm v), (rt (nm v))⁻¹} ∧ RamanujanSelberg.HasInfinitesimalCharacter τ φ {1 / 2, -(1 / 2)} ∧ ¬HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) φ ∧
      ∀ (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ), ¬HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w e) φ

def ap {F : Type} [CommRing F] (W : WeierstrassCurve F) : ℤ := Nat.card F - Nat.card {P : F × F // W.toAffine.Equation P.1 P.2}
def trace {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) (v : Pl K) : ℤ := nm v + 1 -
  Nat.card (((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).reduction (v.adicCompletionIntegers K)).toAffine.Point

structure Curves : Prop where
  points (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve (𝓞 K)) : W.Δ ≠ 0 → ∃ h h', ∀ v : Pl K, W.Δ ∉ v.asIdeal →
    let α := two (ap (W.map (Ideal.Quotient.mk v.asIdeal))) (nm v)
    (∀ z ∈ α, ‖z‖ ^ 2 = nm v) ∧ ∀ (F : Type) [Field F] [Finite F] (φ : 𝓞 K →+* F) (m : ℕ), RingHom.ker φ = v.asIdeal → Nat.card F = nm v ^ m →
      ((Variety.points ⟨1, 1, {W.toProjective.polynomial}, h, h'⟩ φ).ncard : ℂ) = nm v ^ m + 1 - powerSum m α
  primes (W : WeierstrassCurve ℤ) (p : ℕ) : W.Δ ≠ 0 → W.Δ.natAbs < p → p.Prime → let α := two (ap (W.map (Int.castRingHom (ZMod p)))) p
    (∀ z ∈ α, ‖z‖ ^ 2 = p) ∧ ∀ (F : Type) [Field F] [Finite F] (m : ℕ), Nat.card F = p ^ m →
      ({x : Projectivization F (Fin 3 → F) | MvPolynomial.aeval x.rep W.toProjective.polynomial = 0}.ncard : ℂ) = p ^ m + 1 - powerSum m α
  first : (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℤ).Δ = -496 ∧ ap (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve (ZMod 5)) = -3
  modularity (W : WeierstrassCurve ℤ) : W.Δ ≠ 0 → ∃ N > 0, ∃ f : CuspForm (Gamma0 N) 2, (qExpansion 1 f).coeff 1 = 1 ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → (qExpansion 1 f).coeff p = ap (W.map (Int.castRingHom (ZMod p))) ∧ ∀ z : ℍ,
      p * f (ofComplex (p * z)) + (∑ j ∈ .range p, f (ofComplex ((z + j) / p))) / p = (qExpansion 1 f).coeff p * f z

structure Free : Prop where
  newforms : Newforms
  dictionary : AutomorphicFormDictionary
  correspondence : Correspondence
  discriminant : Discriminant
  examples : Examples
  curves : Curves

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  elliptic (E : WeierstrassCurve K) [E.IsElliptic] : ∃ P : Isobaric K, (∀ᶠ v in cofinite, P.roots v = two (trace E v / rt (nm v)) 1) ∧ P.rank = 2 ∧
    (∀ τ, P.exponents τ = {1 / 2, -(1 / 2)}) ∧ (Nonempty (K →+* ℝ) → P.card = 1)

structure Shape (L : Langlands) : Prop where
  infinite (κ N) (χ : DirichletCharacter ℂ N) (f b e η σ) (ε : ℚ →+* Qbar) : Attached κ χ f b e η σ → HasShifts (fun w => L.χ ε {σ} (L.inf w)) (κ.shifts e 1)

end GeneralLinearForms.MainStatements₂.Classical2
