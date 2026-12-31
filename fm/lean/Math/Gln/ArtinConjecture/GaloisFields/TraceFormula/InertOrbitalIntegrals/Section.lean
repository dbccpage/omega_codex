import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
abbrev TA (n r : ℕ) : Type := {p : Fin (n - r) × Fin (n - r) // p.1 < p.2 ∧ p.2.val < n - 2 * r}
abbrev UpperTriangularTailIndex (n r : ℕ) : Type := {p : Fin (n - r) × Fin (n - r) // p.1 < p.2 ∧ n - 2 * r ≤ p.2.val}
def uR (n r : ℕ) (bA : TA n r → Q.y.K) (bB : UpperTriangularTailIndex n r → Q.x.K) (z : Fin r × Fin (n - r - 1) → Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else
  if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then
    (if h2 : j.val - r < n - 2 * r then
      Q.δv * Q.e.f (bA ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩)
    else bB ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩)
  else if h : i.val < r ∧ r + 1 ≤ j.val then z (⟨i.val, h.1⟩, ⟨j.val - r - 1, by omega⟩) else 0
def eR (n r : ℕ) : Fin (n - r) → Fin r → Q.y.K := fun i c => if i.val = n - 2 * r + c.val then 1 else 0
def OrbitalIntegral₂ (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ p : (TA n r → Q.y.K) × ((UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)),
    Φ (Q.act (Q.sX n r (Q.eR n r)) (Q.uR n r p.1 p.2.1 p.2.2 * Q.ul n a)) * conj (Q.inertSuperdiagonalCharacter (Q.uR n r p.1 p.2.1 p.2.2))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))
def OrbitalZetaIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dx fun a : Q.x.G r => Q.OrbitalIntegral₂ n r Φ a.val * W' a * Q.absDetPow a (s - ((n : ℂ) - r - 1) / 2)
def TwistedColumnLatticeAverage (n r' L : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s' =>
  ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
    (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) * Φ (Q.act s' (Q.nUp n (r' + 1) (r' + 1) z)) ∂Measure.pi fun _ => Q.Dx.dx
end QL

def InertOrbitalIteration : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : kˣ) (j : ℤ) (L₀ : ℕ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (lev : ℕ), Q.Test ω Φ →
    (∀ (s g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖g i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤
        (Q.x.q : ℝ) ^ (-(lev : ℤ))) → Φ (Q.act s g) = Φ s) →
    ∀ lv : ℕ → ℕ, lev + L₀ ≤ lv 0 → (∀ i, lv i + lev + L₀ ≤ lv (i + 1)) → ∀ g : Q.x.G (r' + 1),
      Q.OrbitalIntegral₂ (m + 1) (r' + 1) Φ g.val = ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j *
        Q.absDetPow g (((m + 1 : ℂ) - (r' + 1) - 1) / 2) * ∫ b : Tri (r' + 1) → Q.y.K,
          Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) lv Φ) (Q.unipotentQuotientRepresentative b * g.val) (Q.eLast (r' + 1)) * conj (Q.inertBaseUnipotentCharacter b)
          ∂Measure.pi fun _ => Q.Dy.dx

def InertZetaUnfolding : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, ∀ s : ℂ, M₀ ≤ s.re →
      ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W' s) J ∧
        Integrable (fun z : Fin (r' + 1) → Q.x.K => Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.trS (Q.nUp (m + 1) (r' + 1) (r' + 1) z) Φ) W' s *
          (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ)) (Measure.pi fun _ => Q.Dx.dx) ∧
        J = Q.inertProportionalityFactor c j lam ωP s * ∫ z, Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.trS (Q.nUp (m + 1) (r' + 1) (r' + 1) z) Φ) W' s *
          (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx

def InertLatticeAverageFubini : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G), IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy →
  ∃ M₀ : ℝ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), σ'.Generic → HasExponentsBelowHalf σ' → ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, ∀ (L : ℕ) (s : ℂ), M₀ ≤ s.re →
      Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.TwistedColumnLatticeAverage (m + 1) r' L Φ) W' s =
        ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
          Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.trS (Q.nUp (m + 1) (r' + 1) (r' + 1) z) Φ) W' s * (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ)
          ∂Measure.pi fun _ => Q.Dx.dx

def InertOrbitalUnfoldingLatticeGrowth : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁) →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, SpecialD Q.Dx V W' →
      ∃ L₀ : ℕ, ∀ lv : ℕ → ℕ → ℕ, (∀ L, 2 * L + L₀ ≤ lv L 0 ∧ ∀ i, lv L i + 2 * L + L₀ ≤ lv L (i + 1)) →
        ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W' s) J ∧
        Tendsto (fun L : ℕ => Q.InertUnfoldedZetaIntegral (m + 1) (r' + 1) (Q.natPhi (m + 1) (r' + 1) (lv L) (Q.TwistedColumnLatticeAverage (m + 1) r' L Φ)) W' s)
          atTop (𝓝 (J / Q.inertProportionalityFactor c j lam ωP s))

def InertOrbitalIterationAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertOrbitalIteration (F := F) (k := k)
def InertZetaUnfoldingOfGauge : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  WGaugeUSt → InertZetaUnfolding (F := F) (k := k)
def InertLatticeFubiniOfGauge : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  WGaugeUSt → InertLatticeAverageFubini (F := F) (k := k)
def InertOrbitalUnfoldingOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIteration (F := F) (k := k) → InertZetaUnfolding (F := F) (k := k) → InertLatticeAverageFubini (F := F) (k := k) → InertOrbitalUnfoldingLatticeGrowth (F := F) (k := k)

end ArtinGalois.EllipticWhittakerLocal
