import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Complex
noncomputable section
namespace DiagonalCurves
def projectiveDiagonalCurvePointCount {k : Type} [Field k] (m n : ℕ) (a b : k) : ℕ :=
  Nat.card {p : k × k // a * p.1 ^ m + b * p.2 ^ n = 1} + Nat.card {z : k // a * z ^ Nat.gcd m n + b = 0}
variable {F : Type} [Field F] [NumberField F] (m n : ℕ) (a b : 𝓞 F)
def Roots (v : RamanujanSelberg.Pl F) (α : Multiset ℂ) : Prop := ∀ (k : Type) [Field k] (φ : 𝓞 F →+* k) (r : ℕ), 0 < r →
  RingHom.ker φ = v.asIdeal → Nat.card k = Ideal.absNorm v.asIdeal ^ r →
  (projectiveDiagonalCurvePointCount m n (φ a) (φ b) : ℂ) = RamanujanSelberg.q v ^ r + 1 - (α.map fun z : ℂ => (√(RamanujanSelberg.q v) * z) ^ r).sum
def Main : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (m n g : ℕ) (a b : 𝓞 F),
  0 < m → 0 < n → a ≠ 0 → b ≠ 0 → 2 * g + Nat.gcd m n = (m - 1) * (n - 1) + 1 →
  ∃ (S : RamanujanSelberg.RealIsobaricSum F) (α : RamanujanSelberg.Pl F → Multiset ℂ), S.rank = 2 * g ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ (g • {1 / 2, -1 / 2})) ∧
    (∀ v, m * n * a * b ∉ v.asIdeal → S.HasIsobaricSatakeParameters v (α v) ∧ Roots m n a b v (α v)) ∧
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun v : {v : RamanujanSelberg.Pl F // m * n * a * b ∉ v.asIdeal} =>
        ((α v.1).map fun z : ℂ => (1 - √(RamanujanSelberg.q v.1) * z * (RamanujanSelberg.q v.1 : ℂ) ^ (-s))⁻¹).prod) (L s)
end DiagonalCurves
