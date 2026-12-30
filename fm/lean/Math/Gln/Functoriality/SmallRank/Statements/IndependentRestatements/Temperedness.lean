import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace CuspFormRestatements
variable {F : Type} [Field F] [NumberField F]

def Irr (f : Form F) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a
def TemperedAtSomePlace (f : Form F) : Prop := (∃ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) ∨
  (∃ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f.φ) ∨
  ∃ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f.φ
def TemperedAtEveryPlace (f : Form F) : Prop := (∀ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) ∧
  (∀ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f.φ) ∧
  ∀ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f.φ
def TrivPos (f : Form F) : Prop := ∀ (z : (Ad F)ˣ) (t : ℝ), 0 < t → z.val.2 = 1 →
  (∀ w, extensionEmbedding w (z.val.1 w) = t) → ∀ g, f.φ (blockScalarDiagonal f.n z * g) = f.φ g
def Level (f : Form F) (m : Pl F →₀ ℕ) : Prop := ∀ v, ∀ k ∈ KO v f.n,
  (∀ a b, Valued.v ((k.val - 1) a b) ≤ WithZero.exp (-(m v : ℤ))) → ∀ g, f.φ (g * finitePlaceEmbedding v k) = f.φ g
def cond (m : Pl F →₀ ℕ) (l : (F →+* ℂ) → Multiset ℂ) : ℝ :=
  |(discr F : ℝ)| * (m.prod fun v e => q v ^ e) * ∏ τ, ((l τ).map fun z => 3 + ‖z‖).prod
def IsEntirePartialEulerProduct (S : Finset (Pl F)) (a : Pl F → Multiset ℂ) (L : ℂ → ℂ) : Prop := Differentiable ℂ L ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v : Pl F // v ∉ S} =>
    ((a v.1).map fun z => (1 - z * (q v.1 : ℂ) ^ (-s))⁻¹).prod) (L s)

def NoSiegel : Prop := ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ f : Form F, f.n = n → TemperedAtEveryPlace f → TrivPos f →
  ∀ (m : Pl F →₀ ℕ) (a : Pl F → Multiset ℂ) (l : (F →+* ℂ) → Multiset ℂ), Level f m →
    (∀ v ∉ m.support, Sat v f.φ (a v)) → (∀ τ, HasInfinitesimalCharacter τ f.φ (l τ)) →
    ∃ L, IsEntirePartialEulerProduct m.support a L ∧ ∀ σ : ℝ, 1 - c / Real.log (cond m l) < σ → σ < 1 → L σ ≠ 0

def OneToAll : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F →
  ∀ f : Form F, Irr f → TemperedAtSomePlace f → TemperedAtEveryPlace f

section
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
def IsBC (f : Form K) (g : Form K') : Prop := g.n = f.n ∧ ∀ᶠ w : Pl K' in cofinite, ∀ a,
  Sat (w.under (𝓞 K)) f.φ a → Sat w g.φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 K)))
def SelfTwist (f : Form K) (η : (K' ≃ₐ[K] K') →* ℂˣ) : Prop := ∀ᶠ w : Pl K' in cofinite, ∀ σ : K' ≃ₐ[K] K',
  (∀ x : 𝓞 K', σ • x - x ^ Ideal.absNorm (w.under (𝓞 K)).asIdeal ∈ w.asIdeal) →
  ∀ a, Sat (w.under (𝓞 K)) f.φ a → a.map ((η σ : ℂ) * ·) = a
variable (K) in
def GalInv (g : Form K') : Prop := ∀ᶠ w : Pl K' in cofinite, ∀ w' : Pl K',
  w'.under (𝓞 K) = w.under (𝓞 K) → ∀ a, Sat w g.φ a → Sat w' g.φ a
end

def ArthurClozel : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K'], (Module.finrank K K').Prime → BaseChangeExists K K' ∧ C1 K K' ∧
  (∀ f : Form K, Irr f → ∀ η : (K' ≃ₐ[K] K') →* ℂˣ, η ≠ 1 → ((∃ g : Form K', IsBC f g) ↔ ¬ SelfTwist f η)) ∧
  ∀ g : Form K', Irr g → GalInv K g → ∃ f : Form K, Irr f ∧ IsBC f g
end CuspFormRestatements
