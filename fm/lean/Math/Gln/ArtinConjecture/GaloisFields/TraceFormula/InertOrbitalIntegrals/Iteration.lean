import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Section
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
abbrev TYd (n r j : ℕ) : Type :=
  {p : Fin (n - r) × Fin (n - r) // p.1 < p.2 ∧ ¬ (j - r ≤ p.1.val ∧ n - 2 * r + (j + r - n) ≤ p.2.val)}
abbrev TYk (n r j : ℕ) : Type :=
  {p : Fin (n - r) × Fin (n - r) // p.1 < p.2 ∧ j - r ≤ p.1.val ∧ n - 2 * r + (j + r - n) ≤ p.2.val}
def uJ (n r j : ℕ) (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i c =>
  if i = c then 1 else
  if h : r ≤ i.val ∧ r ≤ c.val ∧ i.val < c.val then
    (if h2 : j - r ≤ i.val - r ∧ n - 2 * r + (j + r - n) ≤ c.val - r then
      yk ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2.1, h2.2⟩
    else Q.δv * Q.e.f (yd ⟨(⟨i.val - r, by omega⟩, ⟨c.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, h2⟩))
  else if h : r ≤ i.val ∧ i.val < j ∧ c.val < r then Q.δv * Q.e.f (X (⟨i.val - r, by omega⟩, ⟨c.val, h.2.2⟩))
  else if h : i.val < r ∧ j + 1 ≤ c.val then z (⟨i.val, h.1⟩, ⟨c.val - j - 1, by omega⟩) else 0
def eJ (n r j : ℕ) : Fin (n - r) → Fin r → Q.y.K := fun i c =>
  if i.val = n - 2 * r + c.val ∧ j + r - n ≤ c.val then 1 else 0
def upperLeftEmbed (l r : ℕ) (M : Matrix (Fin l) (Fin l) Q.x.K) : Matrix (Fin r) (Fin r) Q.x.K := of fun i c =>
  if h : i.val < l ∧ c.val < l then M ⟨i.val, h.1⟩ ⟨c.val, h.2⟩ else if i = c then 1 else 0
def IteratedOrbitalIntegral (n r j : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ U : Tri (j + r - n + 1) → Q.y.K,
    (∫ p : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))),
      Φ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.uJ n r j p.1 p.2.1 p.2.2.1 p.2.2.2 * Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * a))) *
        conj (Q.inertSuperdiagonalCharacter (Q.uJ n r j p.1 p.2.1 p.2.2.1 p.2.2.2))
      ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))) * conj (Q.inertBaseUnipotentCharacter U)
    ∂Measure.pi fun _ => Q.Dy.dx
end QL

def InertOrbitalStepOn (P : ℕ → ℕ → ℕ → Prop) : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j : ℕ, r' + 1 < j → j < m + 1 → P (m + 1) (r' + 1) j →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ g : Q.x.G (r' + 1),
      Q.IteratedOrbitalIntegral (m + 1) (r' + 1) (j - 1) (fun s => ∫ x, η x * Φ (Q.act s (Q.nRow (m + 1) (r' + 1) j x)) ∂Measure.pi fun _ => Q.Dx.dx)
          g.val =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖g.val.det‖ : ℝ) : ℂ) *
        Q.IteratedOrbitalIntegral (m + 1) (r' + 1) j (fun s => ∫ z, (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
          Φ (Q.act s (Q.nCol (m + 1) (r' + 1) j z)) ∂Measure.pi fun _ => Q.Dx.dx) g.val
def InertOrbitalStepZero : Prop := InertOrbitalStepOn (F := F) (k := k) fun n r j => j + r ≤ n
def InertOrbitalStepPos : Prop := InertOrbitalStepOn (F := F) (k := k) fun n r j => n < j + r

def InertLastOrbitUnfolding : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : kˣ) (j' : ℤ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ g : Q.x.G (r' + 1),
      Q.absDetPow g (((m + 1 : ℂ) - (r' + 1) - 1) / 2) * Q.IteratedOrbitalIntegral (m + 1) (r' + 1) m Φ g.val =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ∫ b : Tri (r' + 1) → Q.y.K,
          Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (Q.unipotentQuotientRepresentative b * g.val) (Q.eLast (r' + 1)) * conj (Q.inertBaseUnipotentCharacter b) ∂Measure.pi fun _ => Q.Dy.dx

def InertOrbitalStepZeroAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertOrbitalStepZero (F := F) (k := k)
def InertOrbitalStepPosAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertOrbitalStepPos (F := F) (k := k)
def InertLastOrbitUnfoldingAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertLastOrbitUnfolding (F := F) (k := k)
def InertIterationOfSteps : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalStepZero (F := F) (k := k) → InertOrbitalStepPos (F := F) (k := k) → InertLastOrbitUnfolding (F := F) (k := k) → InertOrbitalIteration (F := F) (k := k)

end ArtinGalois.EllipticWhittakerLocal
