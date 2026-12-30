import Gln.AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02

open Matrix Topology Filter Complex

noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)

abbrev Pl (S : Finset ℂ) := {z : ℂ // z ∉ S}
variable {S : Finset ℂ} {x : Pl S}
def o (x : Pl S) : UniversalCover₂ x := ⟨x, Path.Homotopic.Quotient.mk (Path.refl x)⟩
def Hol (F : UniversalCover₂ x → ℂ) : Prop := ∀ y : UniversalCover₂ x, ∃ g : ℂ → ℂ, AnalyticAt ℂ g y.1.1 ∧ ∀ᶠ y' in 𝓝 y, F y' = g y'.1.1
def Lifts (κ : ℂ → UniversalCover₂ x) (p : ℂ → ℂ) : Prop :=
  ContinuousOn κ {w | 0 < w.im} ∧ ∀ w, 0 < w.im → (κ w).1.1 = p (exp (I * w))
def Mod (F : UniversalCover₂ x → ℂ) : Prop := Hol F ∧ ∀ (κ : ℂ → UniversalCover₂ x) (r : ℝ), 0 < r →
  ((∃ s ∈ S, Lifts κ fun q => s + r * q) ∨ Lifts κ fun q => r / q) →
  ∃ C : ℕ, ∀ w, 1 ≤ w.im → ‖F (κ w)‖ ≤ (Real.exp w.im * (2 + |w.re|)) ^ C
def HasGeometricCoefficientBound (M : ℕ) (f : PowerSeries ℂ) : Prop := ∃ c : ℕ, c ≠ 0 ∧ ∀ j,
  IsIntegral ℤ ((c * M ^ j : ℕ) * PowerSeries.coeff j f) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (PowerSeries.coeff j f)‖ ≤ c * M ^ j
def At (f : PowerSeries ℂ) (z a : ℂ) : Prop := HasSum (fun j => PowerSeries.coeff j f * z ^ j) a
def md {n : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) (ZMod N) := A.map (↑)

structure Cusped (K : IntermediateField ℚ ℂ) (n : ℕ) where
  S : Finset ℂ
  S_mem : 0 ∈ S ∧ ∀ s ∈ S, s ∈ K
  x : Pl S
  x_mem : x.1 ∈ K
  ρ : FundamentalGroup (Pl S) x →* Matrix (Fin n) (Fin n) ℤ
  pure : ∀ U : Submodule ℚ (Fin n → ℚ), (∀ g, ∀ v ∈ U, (ρ g).map (↑) *ᵥ v ∈ U) →
    ∃! U' : Submodule ℚ (Fin n → ℚ), IsCompl U U' ∧ ∀ g, ∀ v ∈ U', (ρ g).map (↑) *ᵥ v ∈ U'
  Y : UniversalCover₂ x → Matrix (Fin n) (Fin n) ℂ
  Y_mod : ∀ a b, Mod fun y => Y y a b
  Y_unit : ∀ y, IsUnit (Y y)
  Y_mon : ∀ g y, Y (g • y) * (ρ g).map (↑) = Y y
  rad : ℝ
  κ : ℂ → UniversalCover₂ x
  lifts : 0 < rad ∧ Lifts κ fun q => rad * q
  δ : Fin n → ℤ
  spans : Submodule.span ℤ (Set.range fun g => ρ g *ᵥ δ) = ⊤
  f : Fin n → PowerSeries ℂ
  f_mem : ∀ a j, PowerSeries.coeff j (f a) ∈ K
  f_globallyBounded : ∃ M, M ≠ 0 ∧ ∀ a, HasGeometricCoefficientBound M (f a)
  f_eq : ∀ a w, 0 < w.im → At (f a) (κ w).1.1 ((Y (κ w) *ᵥ fun b => (δ b : ℂ)) a)
  r : (N : ℕ) → (ℂ ≃ₐ[K] ℂ) →* Matrix (Fin n) (Fin n) (ZMod N)
  rep_castHom_compatible : ∀ {M N : ℕ} (h : M ∣ N), N ≠ 0 → ∀ σ, (r N σ).map (ZMod.castHom h (ZMod M)) = r M σ

namespace Cusped
variable {K : IntermediateField ℚ ℂ} {n : ℕ} (Δ : Cusped K n)
open Classical in
structure Level (M N : ℕ) where
  m : ℕ
  rep : Fin m → FundamentalGroup (Pl Δ.S) Δ.x
  rep_all : ∀ g, ∃! k, md N (Δ.ρ (rep k)) = md N (Δ.ρ g)
  b : Fin m → UniversalCover₂ Δ.x → ℂ
  b_mod : ∀ i, Mod (b i)
  b_inv : ∀ i g y, md N (Δ.ρ g) = 1 → b i (g • y) = b i y
  b_unit : ∀ y, IsUnit (Matrix.of fun k i => b i (rep k • y))
  b_gal : ∀ σ g, ∃ g', (∀ i, σ (b i (g • o Δ.x)) = b i (g' • o Δ.x)) ∧
    md N (Δ.ρ g') * Δ.r N σ = Δ.r N σ * md N (Δ.ρ g)
  e : ℕ
  ε : (Fin n → ZMod N) → Fin m → Fin m → PowerSeries ℂ
  ε_eq : ∀ a i w, 0 < w.im → ∃ v : Fin m → ℂ, (∀ k, At (ε a i k) (Δ.κ w).1.1 (v k)) ∧ ∀ g,
    ∑ k, v k * b k (g • Δ.κ w) =
      if md N (Δ.ρ g) *ᵥ (fun c => (Δ.δ c : ZMod N)) = a then (Δ.κ w).1.1 ^ e * b i (g • Δ.κ w) else 0
  ε_gal : ∀ (σ : ℂ ≃ₐ[K] ℂ) a i k, PowerSeries.map (σ : ℂ →+* ℂ) (ε a i k) = ε (Δ.r N σ *ᵥ a) i k
  epsilon_globallyBounded : ∀ a i k, HasGeometricCoefficientBound M (ε a i k)
def Bdd (P : ℕ) : Prop := ∃ M, M ≠ 0 ∧ ∀ a, Nonempty (Δ.Level M (P ^ a))

variable {J : Type} (j : J → ℕ)
def Ω : Matrix (Fin n) (Fin n) ℂ := Δ.Y (o Δ.x)
def conj (N : ℕ) (v : Idx n j → ℤ) (γ : ℂ ≃ₐ[K] ℂ) : Idx n j → ZMod N :=
  MumfordTateTateForms.tensorPowerAction j (Δ.r N γ⁻¹)ᵀ fun x => (v x : ZMod N)
def Indep (l : ℕ) (v : Idx n j → ℤ) {ρ : ℕ} (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)) : Prop :=
  ∃ c : ℕ, ∀ (a : ℕ) (x : Fin ρ → ZMod (l ^ a)),
    ∑ k, x k • Δ.conj j (l ^ a) v (γ k) = 0 → ∀ k, (l : ZMod (l ^ a)) ^ c * x k = 0
def Within [Fintype J] (l : ℕ) (A : Set (ℂ ≃ₐ[K] ℂ)) (v : Idx n j → ℤ) (V : Submodule ℚ (Idx n j → ℚ)) : Prop :=
  ∀ lam : Idx n j → ℤ, (∀ w ∈ V, ∑ x, (lam x : ℚ) * w x = 0) →
    ∀ a, ∀ γ ∈ A, ∑ x, (lam x : ZMod (l ^ a)) * Δ.conj j (l ^ a) v γ x = 0
def GalIndep (l : ℕ) [Fact l.Prime] {s : ℕ} (p : Fin s → Fin n × Fin n) : Prop :=
  ∀ q : MvPolynomial (Fin s) ℤ_[l], (∀ (a : ℕ) (γ : ℂ ≃ₐ[K] ℂ), MvPolynomial.eval₂ (PadicInt.toZModPow a)
    (fun k => Δ.r (l ^ a) γ (p k).1 (p k).2) q = 0) → q = 0
end Cusped

def All (p : ∀ {K : IntermediateField ℚ ℂ} {n : ℕ} (_ : Cusped K n) (l : ℕ) [Fact l.Prime], Prop) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n) (l : ℕ) [Fact l.Prime],
    I ∈ K → Δ.Bdd l → p Δ l

def Sharp : Prop := All fun {K n} Δ l _ => ∀ (J : Type) [Fintype J] (j : J → ℕ) (v : Idx n j → ℤ)
  (U : Submodule K (Idx n j → K)) (V : Submodule ℚ (Idx n j → ℚ)) (W : Submodule ℂ (Idx n j → ℂ)) (ρ : ℕ)
  (γ : Fin ρ → (ℂ ≃ₐ[K] ℂ)), MumfordTateTateForms.tensorPowerAction j Δ.Ω⁻¹ᵀ (fun x => (v x : ℂ)) ∈ cspan U → Δ.Within j l Set.univ v V →
  Δ.Indep j l v γ → (∀ w ∈ cspan V, MumfordTateTateForms.tensorPowerAction j Δ.Ω⁻¹ᵀ w ∈ cspan U → w ∈ W) → ρ ≤ Module.finrank ℂ W
def Degree : Prop := All fun {_ n} Δ l _ => ∀ (s : ℕ) (p : Fin s → Fin n × Fin n), Δ.GalIndep l p →
  (s : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (Function.uncurry Δ.Ω)))
def Stable : Prop := All fun {K n} Δ l _ => ∀ (J : Type) [Fintype J] (j : J → ℕ) (U : Submodule K (Idx n j → K))
  (V : Submodule ℚ (Idx n j → ℚ)), (∀ w, w ∈ cspan V ↔ MumfordTateTateForms.tensorPowerAction j Δ.Ω⁻¹ᵀ w ∈ cspan U) →
  ∀ v : Idx n j → ℤ, (fun x => (v x : ℚ)) ∈ V → Δ.Within j l Set.univ v V
def Orbit : Prop := All fun {K n} Δ l _ => ∀ (J : Type) [Fintype J] (j : J → ℕ) (v : Idx n j → ℤ)
  (U : Submodule K (Idx n j → K)) (V : Submodule ℚ (Idx n j → ℚ)) (γ : Fin (Module.finrank ℚ V) → (ℂ ≃ₐ[K] ℂ)),
  MumfordTateTateForms.tensorPowerAction j Δ.Ω⁻¹ᵀ (fun x => (v x : ℂ)) ∈ cspan U → Δ.Within j l Set.univ v V → Δ.Indep j l v γ →
  ∀ w ∈ cspan V, MumfordTateTateForms.tensorPowerAction j Δ.Ω⁻¹ᵀ w ∈ cspan U
def Rational : Prop := ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) (Δ : Cusped K n), I ∈ K →
  (∀ l l' : ℕ, l.Prime → l'.Prime → Δ.Bdd (l * l')) → ∀ i k : ℕ,
  ∃ W : Submodule ℤ (Matrix (Fin i → Fin n) (Fin k → Fin n) ℤ), ∀ (l : ℕ) [Fact l.Prime]
    (e : Matrix (Fin i → Fin n) (Fin k → Fin n) ℤ_[l]),
    (∀ a σ, V.tensorPowerMatrix i (Δ.r (l ^ a) σ) * e.map (PadicInt.toZModPow a) =
      e.map (PadicInt.toZModPow a) * V.tensorPowerMatrix k (Δ.r (l ^ a) σ)) ↔
    e ∈ Submodule.span ℤ_[l] ((fun w : Matrix _ _ ℤ => w.map (Int.cast : ℤ → ℤ_[l])) '' (W : Set _))

def Head : Prop := Sharp ∧ Degree ∧ Stable ∧ Orbit

end MumfordTateTateForms.Q
