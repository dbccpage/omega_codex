import Mathlib
import Gln.Functoriality.SmallRank.Statements.MaassForms.Classical
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise
noncomputable section
namespace ArtinStatementVariant

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n : ℕ}
  (ρ : Representation ℂ Gal(L/F) (Fin n → ℂ))

instance instSMulCommClassAlgEquivRingOfIntegers : SMulCommClass Gal(L/F) (𝓞 F) (𝓞 L) where
  smul_comm σ r x := by
    apply RingOfIntegers.ext
    change σ (((r • x : 𝓞 L)) : L) = ((r • (σ • x) : 𝓞 L) : L)
    rw [Algebra.smul_def, Algebra.smul_def]
    change σ (algebraMap F L r * (x : L)) = algebraMap F L r * σ (x : L)
    rw [map_mul, AlgEquiv.commutes]

def inv (Q : Ideal (𝓞 L)) : Submodule ℂ (Fin n → ℂ) :=
  Representation.invariants (ρ.comp (Q.inertia Gal(L/F)).subtype)

theorem frob_mem (Q : Ideal (𝓞 L)) [Q.IsPrime] (σ : Gal(L/F)) (h : IsArithFrobAt (𝓞 F) σ Q) :
    ∀ x ∈ inv ρ Q, ρ σ x ∈ inv ρ Q := by
  intro x hx τ
  have hs : σ⁻¹ • Q = Q := (MulAction.stabilizer Gal(L/F) Q).inv_mem h.mem_stabilizer
  have hI : σ⁻¹ * τ * σ ∈ Q.inertia Gal(L/F) := by
    intro y
    have h1 : (τ : Gal(L/F)) • σ • y - σ • y ∈ Q := τ.2 (σ • y)
    have h2 := Ideal.smul_mem_pointwise_smul σ⁻¹ _ Q h1
    rw [hs] at h2
    simpa [smul_sub, mul_smul] using h2
  have h3 : ρ (σ⁻¹ * τ * σ) x = x := hx ⟨_, hI⟩
  have h4 : ρ σ (ρ (σ⁻¹ * τ * σ) x) = ρ τ (ρ σ x) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2; group
  change ρ τ (ρ σ x) = ρ σ x
  rw [← h4, h3]

def eulerDet (Q : Ideal (𝓞 L)) [Q.IsPrime] (σ : Gal(L/F)) (h : IsArithFrobAt (𝓞 F) σ Q) (t : ℂ) : ℂ :=
  LinearMap.det (1 - t • (ρ σ).restrict (frob_mem ρ Q σ h) : Module.End ℂ (inv ρ Q))
end

def Artin : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] (n : ℕ) (ρ : Representation ℂ Gal(L/F) (Fin n → ℂ)),
    ρ.IsIrreducible → (∃ g, ρ g ≠ 1) →
    (∀ (φ : L →+* ℂ) (c : Gal(L/F)), (∀ x, φ (c x) = (starRingEnd ℂ) (φ x)) →
      ∃ z : ℂ, ρ c = z • (1 : Module.End ℂ (Fin n → ℂ))) →
    ∀ (w : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 L)) (σ : HeightOneSpectrum (𝓞 F) → Gal(L/F))
      (_ : ∀ v, (w v).asIdeal.under (𝓞 F) = v.asIdeal)
      (hσ : ∀ v, IsArithFrobAt (𝓞 F) (σ v) (w v).asIdeal),
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : HeightOneSpectrum (𝓞 F) =>
        (eulerDet ρ (w v).asIdeal (σ v) (hσ v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (g s)

def Dedekind : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
    IsTotallyReal F → (IsTotallyReal K ∨ IsCMField K) →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s = dedekindZeta K s / dedekindZeta F s

def SatoTate : Prop :=
  ∀ (N : ℕ) (lam : ℂ) (f : UpperHalfPlane → ℂ) (a : ℕ → ℂ), N ≠ 0 →
    MaassForm.IsMaassCuspFormGamma0 N 1 lam f → lam ≠ 1 / 4 →
    (∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ N → ∀ z,
      MaassForm.hecke (1 : DirichletCharacter ℂ N) p hp.pos f z = a p * f z) →
    (∀ (M : ℕ) (ψ : DirichletCharacter ℂ M), M ≠ 0 → ψ ≠ 1 →
      ¬ {p : ℕ | p.Prime ∧ ψ p * a p ≠ a p}.Finite) →
    ∀ α β : ℝ, -2 ≤ α → α ≤ β → β ≤ 2 →
      Tendsto (fun X : ℕ =>
        (({p : ℕ | p ≤ X ∧ p.Prime ∧ ∃ x ∈ Set.Icc α β, a p = (x : ℝ)}.ncard : ℝ) /
          (Nat.primeCounting X : ℝ))) atTop
        (𝓝 (∫ x in α..β, (1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2)))
end ArtinStatementVariant
