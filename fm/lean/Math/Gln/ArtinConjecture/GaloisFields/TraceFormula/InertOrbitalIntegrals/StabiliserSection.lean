import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Iteration
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
def nZ (n r j : ℕ) (z : Fin r × Fin (n - j - 1) → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if i = c then 1 else if h : i.val < r ∧ j + 1 ≤ c.val then z (⟨i.val, h.1⟩, ⟨c.val - j - 1, by omega⟩) else 0
def stabiliserQuotientSection (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Q.uJ n r j X yd yk (fun _ => 0) * Q.nZ n r j z
def IteratedOrbitalIntegralOnSection (n r j : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ U : Tri (j + r - n + 1) → Q.y.K,
    (∫ p : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))),
      Φ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2 * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * a))) *
        conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2))
      ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))) * conj (Q.inertBaseUnipotentCharacter U)
    ∂Measure.pi fun _ => Q.Dy.dx
end QL

def InertFactoredStepOn (P : ℕ → ℕ → ℕ → Prop) : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j : ℕ, r' + 1 < j → j < m + 1 → P (m + 1) (r' + 1) j →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g : Q.x.G (r' + 1),
      Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (j - 1) (fun s => ∫ x, η x * Φ (Q.act s (Q.nRow (m + 1) (r' + 1) j x)) ∂Measure.pi fun _ => Q.Dx.dx)
          g.val =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖g.val.det‖ : ℝ) : ℂ) *
        Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) j (fun s => ∫ z, (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
          Φ (Q.act s (Q.nCol (m + 1) (r' + 1) j z)) ∂Measure.pi fun _ => Q.Dx.dx) g.val
def InertFactoredStepZero : Prop := InertFactoredStepOn (F := F) (k := k) fun n r j => j + r ≤ n
def InertFactoredStepPos : Prop := InertFactoredStepOn (F := F) (k := k) fun n r j => n < j + r

def InertOrbitalIntegrable : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ j : ℕ, r' + 1 ≤ j → j < m + 1 →
  ∀ g : Q.x.G (r' + 1),
    (∀ U : Tri (j + (r' + 1) - (m + 1) + 1) → Q.y.K, Integrable (fun p : (Fin (j - (r' + 1)) × Fin (r' + 1) → Q.y.K) ×
        ((TYd (m + 1) (r' + 1) j → Q.y.K) × ((TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K))) =>
      Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j)) (Q.stabiliserQuotientSection (m + 1) (r' + 1) j p.1 p.2.1 p.2.2.1 p.2.2.2 *
        Q.ul (m + 1) (Q.upperLeftEmbed (j + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.unipotentQuotientRepresentative U) * g.val))) *
        conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection (m + 1) (r' + 1) j p.1 p.2.1 p.2.2.1 p.2.2.2)))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))) ∧
    Integrable (fun U : Tri (j + (r' + 1) - (m + 1) + 1) → Q.y.K =>
      (∫ p : (Fin (j - (r' + 1)) × Fin (r' + 1) → Q.y.K) ×
        ((TYd (m + 1) (r' + 1) j → Q.y.K) × ((TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K))),
        Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j)) (Q.stabiliserQuotientSection (m + 1) (r' + 1) j p.1 p.2.1 p.2.2.1 p.2.2.2 *
          Q.ul (m + 1) (Q.upperLeftEmbed (j + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.unipotentQuotientRepresentative U) * g.val))) *
          conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection (m + 1) (r' + 1) j p.1 p.2.1 p.2.2.1 p.2.2.2))
        ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
          ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))) * conj (Q.inertBaseUnipotentCharacter U))
      (Measure.pi fun _ => Q.Dy.dx)

def InertStepZeroOfIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertFactoredStepZero (F := F) (k := k)
def InertStepPosOfIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertFactoredStepPos (F := F) (k := k)
def InertOrbitalIntegrableAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertOrbitalIntegrable (F := F) (k := k)
def InertIterationOfFactoredSteps : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertFactoredStepZero (F := F) (k := k) → InertFactoredStepPos (F := F) (k := k) → InertLastOrbitUnfolding (F := F) (k := k) → InertOrbitalIteration (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
