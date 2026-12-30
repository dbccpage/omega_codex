import Gln.GaussianModel.FiniteCovers.Statement.ClassicalModularForms

open NumberField Filter Complex CongruenceSubgroup Polynomial
open UpperHalfPlane hiding I
open FiniteCoverTheory.Statement (IsMaassForm IsIrreducible)
open scoped MatrixGroups ComplexConjugate Real Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms

inductive ArchimedeanType | hol (w : ℕ) | maass (t : ℝ)
def ArchimedeanType.k : ArchimedeanType → ℤ | .hol w => w + 1 | .maass _ => 0
def ArchimedeanType.W : ArchimedeanType → ℝ → ℝ
  | .hol w, y => √y ^ (w + 1) * Real.exp (-2 * π * y)
  | .maass t, y => √y * ∫ u : ℝ, Real.exp (-2 * π * y * Real.cosh u) * Real.cos (t * u)
def ArchimedeanType.refl : ArchimedeanType → (ℍ → ℂ) → ℍ → ℂ | .hol _, f => f | .maass _, f => fun z => f (J • z)
def ArchimedeanType.shifts (e m : ℕ) : ArchimedeanType → Multiset ℂ
  | .hol w => ((Multiset.range ((m + 1) / 2)).bind fun j : ℕ => {((m : ℂ) - 2 * j) * w / 2, ((m : ℂ) - 2 * j) * w / 2 + 1}) + if 2 ∣ m then {((m / 2 % 2 : ℕ) : ℂ)} else 0
  | .maass t => (Multiset.range (m + 1)).map fun j : ℕ => ((e * m % 2 : ℕ) : ℂ) + ((m : ℂ) - 2 * j) * t * I

variable (κ : ArchimedeanType) {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (b : ℕ → ℂ)
def IsForm : Prop := match κ with
  | .hol w => (∃ g : CuspForm (Gamma1 N) (w + 1), ⇑g = f) ∧ ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * z + γ 1 1) ^ (w + 1) * f z
  | .maass t => IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f
def hecke (p : ℕ) (z : ℍ) : ℂ := (χ p * (p : ℂ) ^ (κ.k - 1) * f (ofComplex (p * z)) + (∑ j ∈ .range p, f (ofComplex ((z + j) / p))) / p) / (√(p : ℝ) : ℂ) ^ (κ.k - 1)
def dilateUpperHalfPlane (d : ℕ) (z : ℍ) : ℂ := f (ofComplex (d * z))
def oldForms (N : ℕ) : Set (ℍ → ℂ) := {h | ∃ (M d : ℕ) (ψ : DirichletCharacter ℂ M) (g : ℍ → ℂ), M < N ∧ M * d ∣ N ∧ IsForm κ ψ g ∧ h = dilateUpperHalfPlane g d}
def peterssonIntegral (N : ℕ) (g f : ℍ → ℂ) : ℂ := ∑ᶠ γ : SL(2, ℤ) ⧸ Gamma1 N, ∫ z in ModularGroup.fd, petersson κ.k g f (γ.out⁻¹ • z)
structure IsEigen : Prop where
  pos : 0 < N
  form : IsForm κ χ f
  ne : f ≠ 0
  eigen : ∀ p : ℕ, p.Prime → ¬p ∣ N → hecke κ χ f p = b p • f
structure IsNew : Prop extends IsEigen κ χ f b where
  new : ∀ g ∈ oldForms κ N, peterssonIntegral κ N g f = 0
def Expands (c : ℤ → ℂ) : Prop := c 0 = 0 ∧ (∃ C, ∀ n, ‖c n‖ ≤ C) ∧
  ∀ z : ℍ, HasSum (fun n : ℤ => c n * κ.W (|(n : ℝ)| * z.im) * exp (2 * π * I * n * z.re)) ((√z.im : ℂ) ^ κ.k * f z)
def roots (p : ℕ) : Multiset ℂ := (X ^ 2 - C (b p) * X + C (χ p)).roots.filter (· ≠ 0)
def Complete (β : ℕ → Multiset ℂ) (μ : Multiset ℂ) (Q : ℕ) (ε : ℂ) (Λ : ℂ → ℂ) : Prop := Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧
  ∀ s : ℂ, 2 < s.re → HasProd (fun p : Nat.Primes => ((β p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (Λ s / ((Q : ℂ) ^ (s / 2) * (μ.map fun m => Gammaℝ (s + m)).prod))
structure Normal (e : ℕ) (η : ℂ) : Prop extends IsNew κ χ f b where
  coeff : b 1 = 1 ∧ ∃ c, Expands κ f c ∧ ∀ n : ℕ, b n = √(n : ℝ) * c n
  all : ∀ p : ℕ, p.Prime → hecke κ χ f p = b p • f
  parity : e ≤ 1 ∧ κ.refl f = (-1 : ℂ) ^ e • f
  fricke : ‖η‖ = 1 ∧ ∀ z : ℍ, f (ofComplex (-1 / (N * z))) = η * (√(N : ℝ) * z : ℂ) ^ κ.k * conj (f (J • z))
def sign (e : ℕ) (η : ℂ) : ℂ := I ^ κ.k * (-1) ^ e * η
def Alike {M : ℕ} (ψ : DirichletCharacter ℂ M) (a : ℕ → ℂ) : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → a p = b p ∧ ψ p = χ p

structure AtkinLehner : Prop where
  normal : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f a}, IsNew κ χ f a → ∃ (x : ℂ), ∃ b e η, Normal κ χ (x • f) b e η
  equation : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f b e η}, Normal κ χ f b e η → (∀ p : ℕ, p.Prime → ∀ z ∈ roots χ b p, ‖z‖ < √(p : ℝ)) ∧
    ∃ Λ, Complete (roots χ b) (κ.shifts e 1) N (sign κ e η) Λ
  span : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f}, 0 < N → IsForm κ χ f → f ∈ Submodule.span ℂ
    {h | ∃ (M d : ℕ) (m : M ∣ N) (ψ : DirichletCharacter ℂ M), ∃ g a, M * d ∣ N ∧ DirichletCharacter.changeLevel m ψ = χ ∧ IsNew κ ψ g a ∧ h = dilateUpperHalfPlane g d}
  source : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f a}, IsEigen κ χ f a → ∃ (M : ℕ) (ψ : DirichletCharacter ℂ M), ∃ g b e η,
    Normal κ ψ g b e η ∧ Alike χ a ψ b ∧ M ∣ N ∧ f ∈ Submodule.span ℂ (dilateUpperHalfPlane g '' {d | M * d ∣ N})
  unique : ∀ {κ N M} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M} {f g b a e e' η η'}, Normal κ χ f b e η → Normal κ ψ g a e' η' → Alike χ b ψ a → N = M ∧ f = g
  tfae : ∀ {κ N} {χ : DirichletCharacter ℂ N} {f b}, IsEigen κ χ f b → [IsNew κ χ f b, f ∉ Submodule.span ℂ (oldForms κ N),
    ∀ (M : ℕ) (ψ : DirichletCharacter ℂ M) g a, IsEigen κ ψ g a → Alike χ b ψ a → N ≤ M].TFAE

section
variable {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) (P : Ideal (𝓞 E))
def lower (i : ℕ) : Subgroup Gal(E/ℚ) := (P ^ (i + 1)).inertia Gal(E/ℚ)
def fixed (i : ℕ) : Submodule ℂ (Fin d → ℂ) := ⨅ σ ∈ lower P i, LinearMap.ker ((r σ).val - 1).toLin'
def exponent : ℚ := ∑ᶠ i : ℕ, (Nat.card (lower P i) : ℚ) / Nat.card (lower P 0) * (d - Module.finrank ℂ (fixed r P i))
def IsArtin (β : ℕ → Multiset ℂ) (a : ℕ → ℚ) : Prop := ∀ (p : ℕ) (P : Ideal (𝓞 E)), p.Prime → P.IsPrime → (p : 𝓞 E) ∈ P → exponent r P = a p ∧
  ∀ σ : Gal(E/ℚ), (∀ x : 𝓞 E, σ • x - x ^ p ∈ P) → ∃ h : ∀ w ∈ fixed r P 0, (r σ).val.toLin' w ∈ fixed r P 0, ((r σ).val.toLin'.restrict h).charpoly.roots = β p
def AtInfinity (x : ℂ) : Prop := ∀ (τ : E →+* ℂ) (c : Gal(E/ℚ)), (∀ y, τ (c y) = conj (τ y)) → (r c).val.trace = x
def Belongs (e : ℕ) : Prop := IsArtin r (roots χ b) (fun p => N.factorization p) ∧ (κ = .hol 0 ∧ AtInfinity r 0 ∨ κ = .maass 0 ∧ AtInfinity r (2 * (-1) ^ e))
end
def LevelIsConductor : Prop := ∀ κ N (χ : DirichletCharacter ℂ N) f b e η, Normal κ χ f b e η → κ = .hol 0 ∨ κ = .maass 0 →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (r : Gal(E/ℚ) →* GL (Fin 2) ℂ), Function.Injective r ∧ IsIrreducible r ∧ Belongs κ χ b r e
def sym (m : ℕ) (β : Multiset ℂ) : Multiset ℂ := (Finset.univ : Finset (Sym β.ToType m)).val.map fun s => (s.1.map (·.1)).prod
def Powers : Prop := ∀ κ N f b e η, Squarefree N → Normal κ (1 : DirichletCharacter ℂ N) f b e η → (∀ p ∈ N.primeFactors, p * b p ^ 2 = 1) ∧ ∀ m ≥ 1, ∃ ε Λ,
  (ε = 1 ∨ ε = -1) ∧ Complete (fun p => sym m (roots (1 : DirichletCharacter ℂ N) b p)) (κ.shifts e m) (N ^ m) ε Λ ∧ ∀ s, Λ s = 0 → s.re = 1 / 2
def NoQuarter : Prop := ∀ N f, Squarefree N → IsMaassForm (1 : DirichletCharacter ℂ N) (1 / 4) f → f = 0
def Converse : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (r : Gal(E/ℚ) →* GL (Fin 2) ℂ), IsIrreducible r →
  ∃ κ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e η, Normal κ χ f b e η ∧ Belongs κ χ b r e ∧
    (∀ κ' M (ψ : DirichletCharacter ℂ M) g a e' η', Normal κ' ψ g a e' η' → Belongs κ' ψ a r e' → κ' = κ ∧ M = N ∧ g = f) ∧
    ∀ r' : Gal(E/ℚ) →* GL (Fin 2) ℂ, Belongs κ χ b r' e → ∀ σ, (r' σ).val.trace = (r σ).val.trace
def Table : Prop := ∀ κ N (χ : DirichletCharacter ℂ N) f b e η, Normal κ χ f b e η → (∀ p ∈ N.primeFactors,
    if N.factorization p = χ.conductor.factorization p then ‖b p‖ = 1 else if N.factorization p = 1 then p * b p ^ 2 = χ.primitiveCharacter p else b p = 0) ∧
  ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ z ∈ roots χ b p, ‖z‖ = 1
def Newforms : Prop := AtkinLehner ∧ LevelIsConductor ∧ Converse ∧ Table ∧ Powers ∧ NoQuarter

end GeneralLinearForms.ClassicalNewforms
