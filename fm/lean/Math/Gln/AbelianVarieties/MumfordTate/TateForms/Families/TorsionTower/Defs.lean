import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw

section
variable {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] {n g : ℕ}
def hm (f h : (Fin g →₀ ℕ) → A) (α : Fin g →₀ ℕ) : A :=
  ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α, ((∏ k, (α k).choose (x.1 k) : ℕ) : A) * (f x.1 * h x.2)
def sh (k : Fin g) (f : (Fin g →₀ ℕ) → A) (α : Fin g →₀ ℕ) : A := f (α + Finsupp.single k 1)
structure TowerCoefficients (ι : Type) (g : ℕ) (A : Type) where
  t : ι → A
  r : ι → A
  nu : ι → ι → A
  ad : ι → ι → ι × ι × ι × ι → A
  wr : Fin g → ι → ι → ι × ι → A
  hs : Fin g → Fin g → ι → ι × ι → A
def TowerCoefficients.map (φ : A → B) (c : TowerCoefficients ι g A) : TowerCoefficients ι g B :=
  ⟨fun i => φ (c.t i), fun i => φ (c.r i), fun i p => φ (c.nu i p), fun i j p => φ (c.ad i j p), fun k i j p => φ (c.wr k i j p),
    fun k k' i p => φ (c.hs k k' i p)⟩
def TowerCoefficients.All (c : TowerCoefficients ι g A) (P : A → Prop) : Prop := (∀ i, P (c.t i)) ∧ (∀ i, P (c.r i)) ∧ (∀ i p, P (c.nu i p)) ∧
  (∀ i j p, P (c.ad i j p)) ∧ (∀ k i j p, P (c.wr k i j p)) ∧ ∀ k k' i p, P (c.hs k k' i p)
abbrev Tab (n : ℕ) (ι : Type) (g : ℕ) (A : Type) := (Fin n → ℤ) → ι → (Fin g →₀ ℕ) → A
structure Rel (c : TowerCoefficients ι g A) (N : ℕ) (Z : Tab n ι g A) : Prop where
  zero : (∀ i, Z 0 i 0 = c.t i) ∧ ∑ i, c.r i * c.t i = 1
  null : ∀ m i, Z m i 0 ^ 4 = ∑ p, c.nu i p * Z (m + m) p 0
  add : ∀ m m' i j, Z (m + m') i 0 * Z (m - m') j 0 =
    ∑ p, c.ad i j p * (Z m p.1 0 * Z m p.2.1 0 * (Z m' p.2.2.1 0 * Z m' p.2.2.2 0))
  add1 : ∀ k m m' i j, 2 * sh k (Z (m + m') i) 0 * Z (m - m') j 0 = ∑ p, c.ad i j p *
    ((sh k (Z m p.1) 0 * Z m p.2.1 0 + Z m p.1 0 * sh k (Z m p.2.1) 0) * (Z m' p.2.2.1 0 * Z m' p.2.2.2 0) +
      Z m p.1 0 * Z m p.2.1 0 * (sh k (Z m' p.2.2.1) 0 * Z m' p.2.2.2 0 + Z m' p.2.2.1 0 * sh k (Z m' p.2.2.2) 0))
  wr : ∀ m k i j α, hm (sh k (Z m i)) (Z m j) α - hm (Z m i) (sh k (Z m j)) α = ∑ p, c.wr k i j p * hm (Z m p.1) (Z m p.2) α
  hs : ∀ m k k' i α, hm (Z m i) (sh k (sh k' (Z m i))) α - hm (sh k (Z m i)) (sh k' (Z m i)) α =
    ∑ p, c.hs k k' i p * hm (Z m p.1) (Z m p.2) α
  top : ∀ m, Z ((N : ℤ) • m) = Z 0
def Per (N : ℕ) (ζ : A) (Z : Tab n ι g A) : Prop :=
  ζ ^ N = 1 ∧ ∀ m m' : Fin n → ℤ, (∀ s, (m s : ZMod N) = m' s) → ∃ e : ℕ, ∀ i α, Z m' i α = ζ ^ e * Z m i α
def Uni (S : Subring A) (Z : Tab n ι g A) : Prop := ∀ m, ∃ r : ι → A, (∀ i, r i ∈ S) ∧ ∑ i, r i * Z m i 0 = 1
def Apt (S : Subring A) (l N : ℕ) (Z : Tab n ι g A) : Prop := ∀ u : Fin n → ℤ, (∀ s, (N : ℤ) ∣ l * u s) → (¬∀ s, (N : ℤ) ∣ u s) →
  ∃ r : ι × ι → A, (∀ s, r s ∈ S) ∧ ∑ s, r s * (Z u s.1 0 * Z 0 s.2 0 - Z u s.2 0 * Z 0 s.1 0) = 1
end

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ)
def ze (N : ℕ) : BaseFunction Φ := fun _ => ee (1 / N)
def LevelRing (N : ℕ) : Subring (BaseFunction Φ) := Subring.closure (RegK Φ K ∪ insert (ze Φ N) {f | ∃ m i, f = dz Φ N m i 0})
theorem regularRing_le_levelRing (N : ℕ) : RegK Φ K ≤ LevelRing Φ K N := fun _ h => Subring.subset_closure (.inl h)
theorem rootOfUnity_mem_levelRing (N : ℕ) : ze Φ N ∈ LevelRing Φ K N := Subring.subset_closure (.inr (.inl rfl))
theorem thetaJet_zero_mem_levelRing (N : ℕ) (m i) : dz Φ N m i 0 ∈ LevelRing Φ K N := Subring.subset_closure (.inr (.inr ⟨m, i, rfl⟩))
def Over {S : Subring (BaseFunction Φ)} (s : S ≃+* S) : Prop := ∀ f : S, f.1 ∈ RegK Φ K → s f = f
def TableHeatEquation (N : ℕ) (c₀ : Fin n → Φ.ι → BaseFunction Φ) (c₁ : Fin n → Φ.ι → Fin g × Fin g → BaseFunction Φ) (c₂ c₃ : Fin n → Fin g × Fin g → BaseFunction Φ) : Prop :=
  ∀ ν m i α, dy Φ (Finsupp.single ν 1) (dz Φ N m i α) = c₀ ν i * dz Φ N m i α + ∑ s, (c₁ ν i s * sh s.1 (sh s.2 (dz Φ N m i)) α +
    c₂ ν s * (α s.2 : ℕ) * dz Φ N m i (α - Finsupp.single s.2 1 + Finsupp.single s.1 1) +
    c₃ ν s * (α s.1 * (α - Finsupp.single s.1 1 : Fin g →₀ ℕ) s.2 : ℕ) * dz Φ N m i (α - Finsupp.single s.1 1 - Finsupp.single s.2 1))

def GenericTorsionTowerProperty : Prop := AllF fun {_ _ _} Φ K l _ => ∀ ν, ∃ X : Tow Φ K (l ^ ν), X.S = LevelRing Φ K (l ^ ν)
def TorsionTowerSizeStatement : Prop := AllF fun {_ _ _} Φ K l _ => ∃ C, ∀ ν ≠ 0, ∀ (X : Tow Φ K (l ^ ν)) m i α,
  X.Nice (C * ν) (C * ν * (α.degree + 1) * Nat.log 2 (α.degree + 2)) ⟨_, X.fibreDerivative_mem m i α⟩
def TorsionTowerFrameStatement : Prop := AllF fun {_ _ _} Φ K l _ => ∀ (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime] (A : Finset (RegK Φ K →+* ℂ))
  (B : Finset (RegK Φ K →+* ℂ_[p])) (B' : Finset (RegK Φ K →+* ℂ_[p'])), (∀ φ ∈ B, ∀ f, ‖φ f‖ ≤ 1) → (∀ φ ∈ B', ∀ f, ‖φ f‖ ≤ 1) →
  ∃ C, ∀ ν ≠ 0, ∀ X : Tow Φ K (l ^ ν), X.S = LevelRing Φ K (l ^ ν) → ∃ b : X.Frame (C * ν) (C * ν ^ 2), Fintype.card X.G ≤ l ^ (C * ν) ∧
    (∀ φ : X.S →+* ℂ, φ.comp (Subring.inclusion X.le) ∈ A → b.Tame X φ) ∧
    (∀ φ : X.S →+* ℂ_[p], φ.comp (Subring.inclusion X.le) ∈ B → b.Tame X φ) ∧
    ∀ φ : X.S →+* ℂ_[p'], φ.comp (Subring.inclusion X.le) ∈ B' → b.Tame X φ

end MumfordTateTateForms.LG
