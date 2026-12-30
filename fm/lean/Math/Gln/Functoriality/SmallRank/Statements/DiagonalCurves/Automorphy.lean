import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain
noncomputable section
namespace DiagonalCurveAutomorphy
variable {F : Type} [Field F] [NumberField F]

def genus (m n : ℕ) : ℕ := ((m - 1) * (n - 1) + 1 - Nat.gcd m n) / 2

abbrev Res (v : RamanujanSelberg.Pl F) : Type := 𝓞 F ⧸ v.asIdeal

def red (v : RamanujanSelberg.Pl F) (E : Type) [CommRing E] [Algebra (Res v) E] (c : 𝓞 F) : E :=
  algebraMap (Res v) E (Ideal.Quotient.mk v.asIdeal c)

def points (m n : ℕ) (a b : 𝓞 F) (v : RamanujanSelberg.Pl F) (E : Type) [CommRing E] [Algebra (Res v) E] : ℕ :=
  Nat.card {p : E × E // red v E a * p.1 ^ m + red v E b * p.2 ^ n = 1} +
    Nat.card {t : E // red v E a * t ^ Nat.gcd m n + red v E b = 0}

def Good (m n : ℕ) (a b : 𝓞 F) (v : RamanujanSelberg.Pl F) : Prop := (m : 𝓞 F) * n * a * b ∉ v.asIdeal

def IsFrob (m n : ℕ) (a b : 𝓞 F) (v : RamanujanSelberg.Pl F) (A : Multiset ℂ) : Prop :=
  A.card = 2 * genus m n ∧ ∀ (E : Type) [Field E] [Finite E] [Algebra (Res v) E],
    (points m n a b v E : ℂ) = 1 + (Nat.card E : ℂ) - (A.map (· ^ Module.finrank (Res v) E)).sum

def eulerFactor (v : RamanujanSelberg.Pl F) (A : Multiset ℂ) (s : ℂ) : ℂ :=
  (A.map fun α => (1 - α * (RamanujanSelberg.q v : ℂ) ^ (-s))⁻¹).prod

def Main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (m n : ℕ) (a b : 𝓞 F),
    0 < m → 0 < n → a ≠ 0 → b ≠ 0 →
    ∃ (S : RamanujanSelberg.RealIsobaricSum F) (A : RamanujanSelberg.Pl F → Multiset ℂ),
      S.rank = 2 * genus m n ∧ S.Unitary ∧
      (∀ τ : F →+* ℂ, S.HasIsobaricInfinitesimalCharacter τ
        (Multiset.replicate (genus m n) (1 / 2) + Multiset.replicate (genus m n) (-1 / 2))) ∧
      (∀ v, Good m n a b v →
        IsFrob m n a b v (A v) ∧ S.HasIsobaricSatakeParameters v ((A v).map fun α => α / (√(RamanujanSelberg.q v) : ℝ))) ∧
      ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ∀ s : ℂ, 3 / 2 < s.re →
        HasProd (fun v : {v : RamanujanSelberg.Pl F // Good m n a b v} => eulerFactor v.1 (A v.1) s) (Λ s)
end DiagonalCurveAutomorphy
