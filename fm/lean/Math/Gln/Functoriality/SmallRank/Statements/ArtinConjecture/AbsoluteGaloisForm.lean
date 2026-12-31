import Mathlib
import Gln.Functoriality.SmallRank.Statements.MaassForms.Classical
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinStatement

section
variable (F : Type) [Field F] [NumberField F]
abbrev Gal := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
abbrev AlgebraicIntegersClosure := 𝓞 (AlgebraicClosure F)
variable {F} {N : ℕ}

def rep (ρ : Gal F →* GL (Fin N) ℂ) : Representation ℂ (Gal F) (Fin N → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin N)).toMonoidHom.comp ((Units.coeHom _).comp ρ)

def inv (ρ : Gal F →* GL (Fin N) ℂ) (Q : Ideal (AlgebraicIntegersClosure F)) : Submodule ℂ (Fin N → ℂ) :=
  Representation.invariants ((rep ρ).comp (Q.inertia (Gal F)).subtype)

structure IsFrob (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (AlgebraicIntegersClosure F)) (σ : Gal F) : Prop where
  prime : Q.IsPrime
  lies : Q.under (𝓞 F) = v.asIdeal
  frob : ∀ x : AlgebraicIntegersClosure F, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ Q

theorem IsFrob.mapsTo {v Q} {σ : Gal F} (h : IsFrob v Q σ) (ρ : Gal F →* GL (Fin N) ℂ) :
    ∀ x ∈ inv ρ Q, rep ρ σ x ∈ inv ρ Q := by
  intro x hx τ
  have hs : ∀ y, σ • y ∈ Q → y ∈ Q := fun y hy =>
    h.prime.mem_of_pow_mem _ (by simpa using Q.sub_mem hy (h.frob y))
  have hm : σ⁻¹ * τ * σ ∈ Q.inertia (Gal F) := fun y => hs _ (by
    have := τ.2 (σ • y)
    simpa [smul_sub, mul_smul] using this)
  have h2 : rep ρ (σ⁻¹ * τ * σ) x = x := hx ⟨_, hm⟩
  change rep ρ τ (rep ρ σ x) = rep ρ σ x
  conv_rhs => rw [← h2]
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2
  group

def localDet (ρ : Gal F →* GL (Fin N) ℂ) {v : HeightOneSpectrum (𝓞 F)} {Q : Ideal (AlgebraicIntegersClosure F)}
    {σ : Gal F} (h : IsFrob v Q σ) (s : ℂ) : ℂ :=
  LinearMap.det (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) • (rep ρ σ).restrict (h.mapsTo ρ))
end

def Artin : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (N : ℕ)
  (ρ : Gal F →* GL (Fin N) ℂ), Continuous ρ → (rep ρ).IsIrreducible → ρ ≠ 1 →
  (∀ (φ : AlgebraicClosure F →+* ℂ) (c : Gal F), (∀ x, φ (c x) = (starRingEnd ℂ) (φ x)) →
    ∃ a : ℂ, (ρ c : Matrix (Fin N) (Fin N) ℂ) = a • 1) →
  ∀ (Q : HeightOneSpectrum (𝓞 F) → Ideal (AlgebraicIntegersClosure F)) (σ : HeightOneSpectrum (𝓞 F) → Gal F)
    (h : ∀ v, IsFrob v (Q v) (σ v)),
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v => (localDet ρ (h v) s)⁻¹) (L s)

def Dedekind : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K], IsTotallyReal F → (IsTotallyReal K ∨ IsCMField K) →
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    ∀ s : ℂ, 1 < s.re → g s = dedekindZeta K s / dedekindZeta F s

def SatoTate : Prop := ∀ (N : ℕ) (lam : ℂ) (f : UpperHalfPlane → ℂ) (a : ℕ → ℂ), N ≠ 0 →
  MaassForm.IsMaassCuspFormGamma0 N 1 lam f → lam ≠ 1 / 4 →
  (∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ N →
    ∀ z, MaassForm.hecke (1 : DirichletCharacter ℂ N) p hp.pos f z = a p * f z) →
  (∀ (M : ℕ) (ψ : DirichletCharacter ℂ M), M ≠ 0 → ψ ≠ 1 →
    ¬ {p : ℕ | p.Prime ∧ ψ p * a p ≠ a p}.Finite) →
  ∀ α β : ℝ, -2 ≤ α → α ≤ β → β ≤ 2 →
    Tendsto (fun X : ℕ =>
      (({p : ℕ | p ≤ X ∧ p.Prime ∧ ∃ x ∈ Set.Icc α β, a p = (x : ℝ)}.ncard : ℝ) /
        Nat.primeCounting X)) atTop
      (𝓝 (∫ x in α..β, 1 / (2 * Real.pi) * √(4 - x ^ 2)))
end ArtinStatement
