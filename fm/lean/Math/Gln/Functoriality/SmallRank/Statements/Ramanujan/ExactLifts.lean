import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
open NumberField Filter
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def gl3SchurFunctorWeights (a b : ℕ) (x y z : ℂ) : Multiset ℂ := (Finset.Icc b (a + b)).val.bind fun i => (Finset.Icc 0 b).val.bind fun j =>
  (Finset.Icc j i).val.map fun k : ℕ => k * x + (i + j - k : ℕ) * y + (a + 2 * b - (i + j) : ℕ) * z
def SymExact : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 2 → SymCusp f → ∀ k : ℕ, ∃ g : Form F, g.n = k + 1 ∧
  (∀ v α β, Sat v f.φ {α, β} → Sat v g.φ ((Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j)) ∧
  ∀ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} → HasInfinitesimalCharacter τ g.φ ((Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t)
def LiftExact : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 3 → ∀ l, (∀ a b, a + b ≤ l → Lift f a b) →
  ∀ a b, a + b ≤ l → ∃ S : RealIsobaricSum F, S.Unitary ∧ (∀ v x y z, Sat v f.φ {x, y, z} → S.HasIsobaricSatakeParameters v (schur a b x y z)) ∧
    ∀ τ x y z, HasInfinitesimalCharacter τ f.φ {x, y, z} → S.HasIsobaricInfinitesimalCharacter τ (gl3SchurFunctorWeights a b x y z)
def Exclusive : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 2 → SymCusp f → ¬ Dihedral f ∧ ¬ Bounded f
end CyclicBaseChange
