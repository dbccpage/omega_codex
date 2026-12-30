import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField IsDedekindDomain Filter Topology Matrix Polynomial

abbrev GaloisGroup (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

section galois
variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]

def NaturalDensityOne (S : Set (Place K)) : Prop :=
  Tendsto (fun x : ℕ => ({v ∈ S | v.asIdeal.absNorm ≤ x}.ncard : ℝ) /
    {v : Place K | v.asIdeal.absNorm ≤ x}.ncard) atTop (𝓝 1)

def IsInertia (v : Place K) (σ : GaloisGroup K) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ∈ 𝔓

def IsFrobenius (v : Place K) (σ : GaloisGroup K) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧
    ∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓

def IsWeilPolynomial (q : ℕ) (P : ℤ[X]) : Prop := P.Monic ∧ ∀ z ∈ P.aroots ℂ, ‖z‖ = √(q : ℝ)

variable (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ])

def UnramifiedAt (v : Place K) : Prop := ∀ σ, IsInertia v σ → ρ σ = 1

def FrobeniusPolynomial (v : Place K) (P : ℤ[X]) : Prop :=
  ∀ σ, IsFrobenius v σ → (ρ σ).val.charpoly = P.map (Int.castRingHom _)

def matrixOver (k : Type) [Field k] [Algebra ℚ_[ℓ] k] (σ : GaloisGroup K) :
    Matrix (Fin N) (Fin N) k := (ρ σ).val.map (algebraMap _ _)

def HasFiniteConstituent : Prop :=
  ∃ (W W' : Submodule (PadicAlgCl ℓ) (Fin N → PadicAlgCl ℓ)) (U : Subgroup (GaloisGroup K)),
    W < W' ∧ U.FiniteIndex ∧ (∀ σ, ∀ x ∈ W, matrixOver ρ _ σ *ᵥ x ∈ W) ∧
    (∀ σ, ∀ x ∈ W', matrixOver ρ _ σ *ᵥ x ∈ W') ∧ ∀ σ ∈ U, ∀ x ∈ W', matrixOver ρ _ σ *ᵥ x - x ∈ W

def hodgeTatePart (ι : AlgebraicClosure K →+* ℂ_[ℓ]) (w : ℕ) : Submodule ℂ_[ℓ] (Fin N → ℂ_[ℓ]) :=
  Submodule.span ℂ_[ℓ] {x | ∀ (σ : GaloisGroup K) (σ' : ℂ_[ℓ] ≃+* ℂ_[ℓ]), Continuous σ' →
    (∀ y, σ' (ι y) = ι (σ y)) → matrixOver ρ ℂ_[ℓ] σ *ᵥ (σ' ∘ x) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter _ ℓ σ.toRingEquiv : ℤ_[ℓ]) ^ w • x}

def HodgeTateZeroOne (ι : AlgebraicClosure K →+* ℂ_[ℓ]) : Prop :=
  hodgeTatePart ρ ι 0 ⊔ hodgeTatePart ρ ι 1 = ⊤ ∧ hodgeTatePart ρ ι 0 ≠ ⊥ ∧ hodgeTatePart ρ ι 1 ≠ ⊥

end galois

def surfaceWord {G : Type} [Group G] {g n : ℕ} (a b : Fin g → G) (c : Fin n → G) : G :=
  (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod * (List.ofFn c).prod

def IsSurfacePresentation {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} (a b : Fin g → G)
    (c : Fin n → G) : Prop :=
  surfaceWord a b c = 1 ∧ ∀ (Q : Type) [Group Q] [Finite Q] (a' b' : Fin g → Q) (c' : Fin n → Q),
    surfaceWord a' b' c' = 1 →
    ∃! f : G →* Q, IsLocallyConstant f ∧ f ∘ a = a' ∧ f ∘ b = b' ∧ f ∘ c = c'

structure Extension (K : Type) [Field K] where
  E : Type
  [group : Group E]
  [topology : TopologicalSpace E]
  [isTopologicalGroup : IsTopologicalGroup E]
  [compact : CompactSpace E]
  [t2 : T2Space E]
  [totallyDisconnected : TotallyDisconnectedSpace E]
  proj : E →* GaloisGroup K
  continuous : Continuous proj
  surjective : Function.Surjective proj
  cuspGroups : Set (Subgroup E)

namespace Extension
attribute [instance] group topology isTopologicalGroup compact t2 totallyDisconnected
variable {K : Type} [Field K] (X : Extension K)

abbrev Δ : Subgroup X.E := X.proj.ker

def HasType (g n : ℕ) : Prop :=
  ∃ (a b : Fin g → X.Δ) (c : Fin n → X.Δ), IsSurfacePresentation a b c ∧
    X.cuspGroups = {I | ∃ (i : Fin n) (d : X.Δ),
      I = (Subgroup.zpowers ((d * c i * d⁻¹ : X.Δ) : X.E)).topologicalClosure}

def cuspidal : Set X.E := {x | ∃ I ∈ X.cuspGroups, x ∈ I}

structure IsHyperbolic : Prop where
  type : ∃ g n, 2 < 2 * g + n ∧ X.HasType g n
  conj_mem : ∀ e : X.E, ∀ x ∈ X.cuspidal, e * x * e⁻¹ ∈ X.cuspidal

structure Level where
  R : OpenSubgroup X.E
  L : Type
  [field : Field L]
  [numberField : NumberField L]
  [algebra : Algebra K L]
  τ : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure K
  proj : R →* GaloisGroup L
  surjective : Function.Surjective proj
  proj_apply : ∀ r x, τ (proj r x) = X.proj r (τ x)

attribute [instance] Level.field Level.numberField Level.algebra
variable {X} (Y : X.Level) (ℓ : ℕ) [Fact ℓ.Prime]

def Level.H1 : Submodule ℚ_[ℓ] (Y.proj.ker → ℚ_[ℓ]) where
  carrier := {f | Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧
    ∀ x : Y.proj.ker, ((x : Y.R) : X.E) ∈ X.cuspidal → f x = 0}
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x y => by simp [hf.2.1, hg.2.1, add_add_add_comm],
    fun x h => by simp [hf.2.2 x h, hg.2.2 x h]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x y => by simp [hf.2.1, mul_add],
    fun x h => by simp [hf.2.2 x h]⟩

structure Level.Layer where
  N : ℕ
  basis : Module.Basis (Fin N) ℚ_[ℓ] (Y.H1 ℓ)
  ρ : GaloisGroup Y.L →ₜ* GL (Fin N) ℚ_[ℓ]
  conj : ∀ (r : Y.R) (x : Y.proj.ker), (fun i => (basis i).1 (MulAut.conjNormal r x)) =
    (ρ (Y.proj r)).val *ᵥ fun i => (basis i).1 x

variable (X) [NumberField K]

def FinitelyRamified : Prop :=
  ∀ (Y : X.Level) (V : Y.Layer ℓ), ∀ᶠ w in cofinite, UnramifiedAt V.ρ w

def WeightsAt (v : Place K) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Y : X.Level) (V : Y.Layer ℓ) (ι : AlgebraicClosure Y.L →+* ℂ_[ℓ]),
    (∀ x ∈ v.asIdeal, ‖ι (algebraMap K _ (x : K))‖ < 1) → V.N ≠ 0 → HodgeTateZeroOne V.ρ ι

def Compatible : Prop :=
  ∀ Y : X.Level, ∀ᶠ w : Place Y.L in cofinite, ∃ P, IsWeilPolynomial w.asIdeal.absNorm P ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V : Y.Layer ℓ), (ℓ : 𝓞 Y.L) ∉ w.asIdeal →
      UnramifiedAt V.ρ w ∧ FrobeniusPolynomial V.ρ w P

end Extension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
