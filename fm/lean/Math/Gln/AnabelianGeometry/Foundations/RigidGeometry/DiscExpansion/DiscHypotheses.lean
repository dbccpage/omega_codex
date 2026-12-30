import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.ExistenceStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section SingleDiscExpansion
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
structure IsDiscParameter (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (wj : M.SpecialFibrePlace) (tj : F) : Prop where
  ra : M.IsRationalAction k τ
  gd : M.Gd wj
  po : M.red wj.1 M.t ∉ wj.2.1
  it : tj ∈ IntegralOverChart b M.t⁻¹
  un : IsUnif wj.2 (M.red _ tj)
  fx : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ tj = tj ∧ ∀ a, (M.red wj.1 ((τ σ).σ a) ∈ wj.2.1 ↔ M.red wj.1 a ∈ wj.2.1)
def IsRegularOverDisc (M : GaussModel b F) (wj : M.SpecialFibrePlace) (a : F) : Prop := ∀ P, M.PlaceReducesTo₂ P wj → a ∈ P.1
structure D1LocP (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (wj : M.SpecialFibrePlace) (tj : F) (c : F → ℕ → Ω) : Prop where
  it : ∀ a, IsRegularOverDisc M wj a → ∀ N : ℕ, ∃ a', IsRegularOverDisc M wj a' ∧ a - ∑ n ∈ Finset.range N, algebraMap Ω F (c a n) * tj ^ n = tj ^ N * a'
  un : ∀ a (c' : ℕ → Ω), IsRegularOverDisc M wj a → (∀ N : ℕ, ∃ a', IsRegularOverDisc M wj a' ∧ a - ∑ n ∈ Finset.range N, algebraMap Ω F (c' n) * tj ^ n = tj ^ N * a') →
    c' = c a
  ad : ∀ a a', IsRegularOverDisc M wj a → IsRegularOverDisc M wj a' → ∀ n, c (a + a') n = c a n + c a' n
  mu : ∀ a a', IsRegularOverDisc M wj a → IsRegularOverDisc M wj a' → ∀ n, c (a * a') n = ∑ i ∈ Finset.range (n + 1), c a i * c a' (n - i)
  cs : ∀ z n, c (algebraMap Ω F z) n = if n = 0 then z else 0
  ct : ∀ n, c tj n = if n = 1 then 1 else 0
  lw : IsRegularOverDisc M wj tj ∧ (∀ z, IsRegularOverDisc M wj (algebraMap Ω F z)) ∧ (∀ a a', IsRegularOverDisc M wj a → IsRegularOverDisc M wj a' → IsRegularOverDisc M wj (a + a') ∧ IsRegularOverDisc M wj (a * a'))
  bd : ∀ a, IsRegularOverDisc M wj a → ∃ B : ℝ, ∀ n, ‖b.j (c a n)‖ ≤ B
  ob : ∀ a, IsRegularOverDisc M wj a → (a ∈ M.V wj.1 ↔ ∀ n, c a n ∈ b.O)
  rs : ∀ a, IsRegularOverDisc M wj a → a ∈ M.V wj.1 → ∀ c0 : b.O, c0.1 = c a 0 → Val wj.2 (M.red _ a) (b.r c0)
  vl : ∀ P a, M.PlaceReducesTo₂ P wj → a ∈ P.1 → ∃ v, Val P a v
  pt : ∀ P, M.PlaceReducesTo₂ P wj → ∃ z, ‖b.j z‖ < 1 ∧ Val P tj z ∧ IsUnif P (tj - algebraMap Ω F z) ∧ ∀ P', M.PlaceReducesTo₂ P' wj → Val P' tj z → P' = P
  ev : ∀ P z, M.PlaceReducesTo₂ P wj → Val P tj z → ∀ a v, IsRegularOverDisc M wj a → Val P a v → HasSum (fun n : ℕ => b.j (c a n) * b.j z ^ n) (b.j v)
  dn : ∀ a, ∃ (m : ℕ) (z : Fin m → Ω), (∀ s, ‖b.j (z s)‖ < 1) ∧ IsRegularOverDisc M wj ((∏ s, (tj - algebraMap Ω F (z s))) * a)
  ga : ∀ a σ, IsRegularOverDisc M wj a → IsIsometryFixingField k σ → IsRegularOverDisc M wj ((τ σ).σ a) ∧ ∀ n, b.j (c ((τ σ).σ a) n) = σ (b.j (c a n))
  fd : ∀ a, IsRegularOverDisc M wj a → ∃ k' : FinitePadicSubfield l, ∀ n, b.j (c a n) ∈ k'.1
end SingleDiscExpansion
def RegularDiscExpansion : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ
  (wj : M.SpecialFibrePlace) (tj : F), IsDiscParameter M k τ wj tj → ∃ c, D1LocP M k τ wj tj c
end PadicSections.G.LocalCurveModels
