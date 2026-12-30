import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs
import Gln.GaussianModel.FiniteCovers.Statement.GaloisEigenvalues
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Defs
import Gln.GaussianModel.Foundations.Statement.Representations

namespace FiniteCoverTheory.Statement
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Filter Topology NumberField IsDedekindDomain
open QuaternionForms (WeilReal)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped ComplexConjugate

def Always (P : ∀ {L : Lin} [World L] {Θ : Integers.Theta L} (Z : Flow), Cover Θ Z → (WeilReal →ₜ* Z) → Prop) : Prop :=
  ∀ ⦃L : Lin⦄ [World L] [Integers.Large L] ⦃Θ : Integers.Theta L⦄ ⦃Z : Flow⦄ ⦃N : Cover Θ Z⦄ ⦃ι⦄,
    Equipped L → IsAbsolute N → IsInfinite N ι → P Z N ι

section
variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {F : Type} [Field F] [NumberField F] {H : Subgroup Z} {d : ℕ}

def HasWeight (ι : WeilReal →ₜ* Z) (ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (a : ℕ) : Prop :=
  ∀ g, ∃ h : Fin d → ℕ, (∀ i, h i ≤ a) ∧ ∀ u : ℂˣ, ∃ x : H, x.1 = g * ι (toWeil u) * g⁻¹ ∧
    ‖u.1‖ ^ a * (ρ x).1.trace = ∑ i, u.1 ^ h i * conj u.1 ^ (a - h i)

def HasEigenvalues (Λ : Labels N F) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) : Prop :=
  ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = α v

variable (N) in
def IsGood (p : Nat.Primes) : Prop :=
  ∃ (Ω : Lin) (_ : Tensor Ω) (x : Maass.Legs.CoverPoint N Ω), Z.HasLength x.periods (Real.log p) ∧ ∀ u ∈ x.periods, Z.pos u = 0 → u = 1

def IsMotiveAt {ℓ : ℕ} [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) (w : ℤ) : Prop :=
  ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (e : k ≃+* F) (S : SlidingFunctions.System k ℓ) (U : SlidingFunctions.Motive S j),
    U.HasWeight w ∧ ∀ᶠ v in cofinite, ∀ (𝔭 : HeightOneSpectrum (𝓞 k)) σ, 𝔭.asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingHom e.toRingHom) →
      SlidingFunctions.IsFrobAt 𝔭 σ → α v = (U.ρ σ).charpoly.roots.map (· / (((v.asIdeal.absNorm : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ))

def IsAdic (ℓ : ℕ) [Fact ℓ.Prime] (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) (d a : ℕ) : Prop :=
  ∃ (E : Subfield ℂ) (P : HeightOneSpectrum (𝓞 F) → Polynomial E), NumberField E ∧ (∀ᶠ v in cofinite, (P v).map E.subtype = polynomial α a v) ∧
    ∀ μ : E →+* PadicAlgCl ℓ, ∃ r : GaloisGroup F →ₜ* GL (Fin d) (PadicAlgCl ℓ), ∀ᶠ v in cofinite, HasPolynomial r v ((P v).map μ)

end

namespace Covers

structure Setting : Prop where
  world : ∃ (L : Lin) (_ : World L), Integers.Large L ∧ Nonempty (Integers.Theta L) ∧ Equipped L
  closure {L : Lin} [World L] [Integers.Large L] (Θ : Integers.Theta L) : ∃ (Z : Flow) (N : Cover Θ Z), IsAbsolute N
  infinite {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z} (M : Cover Θ Z) : Equipped L → ∃ ι, IsInfinite M ι
  good {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z} (M : Cover Θ Z) : Z.Lie → ∀ᶠ p in cofinite, IsGood M p
  frobenius {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z} (M : Cover Θ Z) (p) : ∃ θ, IsFrobenius M p θ
  labels : Always fun _ N _ => ∀ (F : Type) [Field F] [NumberField F], Nonempty (Labels N F) ∧ ∀ Λ : Labels N F,
    (∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u) ∧ ∀ (d : ℕ) ρ, ∃ α, HasEigenvalues (d := d) Λ ρ α

def NoFlow : Prop := Always fun Z _ ι => ∀ (H : Subgroup Z) (d : ℕ) (ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (a : ℕ), IsOpen (H : Set Z) →
  HasWeight ι ρ a → ∀ (t : ℝ) (x : H), x.1 = Z.real t → ρ x = 1

def NoLegs : Prop := Always fun Z _ ι => ∀ (H : Subgroup Z) (d : ℕ) (ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ), IsOpen (H : Set Z) →
  (∀ g u (x : H), x.1 = g * ι (toWeil u) * g⁻¹ → ρ x = 1) → (Set.range ρ).Finite

def Generation : Prop := Always fun Z _ ι =>
  closure (Subgroup.normalClosure (Set.range fun u => ι (toWeil u))) = connectedComponent (1 : Z)

def Weil : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ α,
  HasWeight (d := d) ι ρ a → HasEigenvalues Λ ρ α → IsWeil α a

def GoodPrimes : Prop := ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (M : Cover Θ Z) (ι) (H : Subgroup Z) (d a : ℕ)
  (ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ), Equipped L → Z.Lie → IsInfinite M ι → IsOpen (H : Set Z) → HasWeight ι ρ a →
    ∃ E : Subfield ℂ, NumberField E ∧ ∀ p θ (n : ℕ) (x : H), IsGood M p → IsFrobenius M p θ → 0 < n → x.1 = θ ^ n →
      letI P := (((√p ^ (a * n) : ℝ) : ℂ) • (ρ x).1).charpoly
      (∀ i, P.coeff i ∈ E) ∧ ∀ z ∈ P.roots, IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √p ^ (a * n)

def Components : Prop := Always fun Z N _ => ∃ γ : Z →ₜ* GalQ, Function.Surjective γ ∧ (∀ z, γ z = 1 ↔ z ∈ connectedComponent 1) ∧
  ∀ U ∈ 𝓝 1, ∀ᶠ p : Nat.Primes in cofinite, ∀ z, IsFrobenius N p z → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * γ z ∈ U

def Artin : Prop := Always fun _ N _ => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d : ℕ) ρ α,
  HasEigenvalues (d := d) Λ ρ α → (Set.range ρ).Finite → IsArtin α d

def Compatible : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ α,
  HasWeight (d := d) ι ρ a → HasEigenvalues Λ ρ α → IsCompatible α d a

def Integral : Prop := Always fun Z N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ α,
  HasEigenvalues (d := d) Λ ρ α → (∀ t x, x.1 = Z.real t → ρ x = 1) →
    (IsWeil α a ∨ ∀ᶠ v in cofinite, ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℂ) = polynomial α a v) → HasWeight ι ρ a ∧ IsCompatible α d a

def Reciprocity : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) α,
  (∃ ρ, HasWeight (d := d) ι ρ a ∧ HasEigenvalues Λ ρ α) ↔ IsWeil α a ∧ IsCompatible α d a

def OnePrime : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a ℓ : ℕ) [Fact ℓ.Prime] α,
  IsWeil α a → IsAdic ℓ α d a → ∃ ρ, HasWeight (d := d) ι ρ a ∧ HasEigenvalues Λ ρ α

def Motivic : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ α (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ),
  HasEigenvalues (d := d) Λ ρ α → (SlidingFunctions.IsIrreducible fun x => (ρ x).1) → (HasWeight ι ρ a ↔ IsMotiveAt j α a)

def Central : Prop := Always fun Z _ ι => ∀ (d : ℕ) (ρ : (⊤ : Subgroup Z) →ₜ* Matrix.unitaryGroup (Fin d) ℂ), (SlidingFunctions.IsIrreducible fun x => (ρ x).1) →
  (∀ t x, x.1 = Z.real t → ρ x = 1) → ((∃ a, HasWeight ι ρ a) ↔ ∀ (u : ℂˣ) x y, u.1.im = 0 → x.1 = ι (toWeil u) → Commute (ρ x) (ρ y))

def Conjugates : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ α (σ : ℂ →+* ℂ),
  HasWeight (d := d) ι ρ a → HasEigenvalues Λ ρ α →
    ∃ ρ' α', HasWeight (d := d) ι ρ' a ∧ HasEigenvalues Λ ρ' α' ∧ ∀ᶠ v in cofinite, polynomial α' a v = (polynomial α a v).map σ

end Covers
end FiniteCoverTheory.Statement
