import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
open NumberField IsDedekindDomain Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def PrimeIdeal : Prop := ∀ (F : Type) [Field F] [NumberField F],
  Tendsto (fun X : ℝ => ({v : Pl F | q v ≤ X}.ncard : ℝ) / (X / Real.log X)) atTop (𝓝 1)
section
variable {F : Type} [Field F] [NumberField F]
def HasNaturalDensityOfPlaces (P : Pl F → Prop) (d : ℝ) : Prop :=
  Tendsto (fun X : ℝ => ({v | q v ≤ X ∧ P v}.ncard : ℝ) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 d)
def Unr (f : Form F) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a
def Dihedral (f : Form F) : Prop := ∃ η : Form F, η.n = 1 ∧ (¬ ∀ᶠ v in cofinite, Sat v η.φ {1}) ∧
  ∀ᶠ v in cofinite, ∃ a c, Sat v f.φ a ∧ Sat v η.φ {c} ∧ a.map (c * ·) = a
def Bounded (f : Form F) : Prop := ∃ N : ℕ, 0 < N ∧ ∀ᶠ v in cofinite, ∃ α β, Sat v f.φ {α, β} ∧ α ^ N = β ^ N
def SymCusp (f : Form F) : Prop := ∀ k : ℕ, ∃ g : Form F, g.n = k + 1 ∧ ∀ᶠ v in cofinite, ∃ α β, Sat v f.φ {α, β} ∧
  Sat v g.φ ((Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j)
def SatoTateAbsoluteTraceLaw (f : Form F) : Prop := ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 2 →
  HasNaturalDensityOfPlaces (fun v => ∃ α β, Sat v f.φ {α, β} ∧ ‖α + β‖ ∈ Icc x y) (∫ t in x..y, 1 / Real.pi * √(4 - t ^ 2))
def CenOrd (f : Form F) (r : ℕ) : Prop := 0 < r ∧ ∀ j : ℕ,
  (∀ᶠ v in cofinite, ∃ α β, Sat v f.φ {α, β} ∧ (α * β) ^ j = 1) ↔ r ∣ j
def SatoTateAllComponents (f : Form F) : Prop := ∀ r, CenOrd f r → ∀ e : ℂ, (e ^ 2) ^ r = 1 → ∀ x y : ℝ, -2 ≤ x → x ≤ y → y ≤ 2 →
  HasNaturalDensityOfPlaces (fun v => ∃ α β, Sat v f.φ {α, β} ∧ α * β = e ^ 2 ∧ ∃ t ∈ Icc x y, α + β = e * (t : ℝ))
    ((r : ℝ)⁻¹ * ∫ t in x..y, 1 / (2 * Real.pi) * √(4 - t ^ 2))
def schur (a b : ℕ) (x y z : ℂ) : Multiset ℂ := (Finset.Icc b (a + b)).val.bind fun i => (Finset.Icc 0 b).val.bind fun j =>
  (Finset.Icc j i).val.map fun k => x ^ k * y ^ (i + j - k) * z ^ (a + 2 * b - (i + j))
def Lift (f : Form F) (a b : ℕ) : Prop := ∃ S : RealIsobaricSum F, S.Unitary ∧
  ∀ᶠ v in cofinite, ∃ x y z, Sat v f.φ {x, y, z} ∧ S.HasIsobaricSatakeParameters v (schur a b x y z)
def CuspLift (f : Form F) (a b : ℕ) : Prop := ∃ g : Form F,
  ∀ᶠ v in cofinite, ∃ x y z, Sat v f.φ {x, y, z} ∧ Sat v g.φ (schur a b x y z)
def Level (f : Form F) (l : ℕ) : Prop := (∀ a b, a + b ≤ l → CuspLift f a b) ∧
  ∀ a b a' b' m : ℕ, a + b ≤ l → a' + b' ≤ l → a + 2 * b = a' + 2 * b' + 3 * m →
    (∀ᶠ v in cofinite, ∃ x y z, Sat v f.φ {x, y, z} ∧ schur a b x y z = (schur a' b' x y z).map ((x * y * z) ^ m * ·)) →
    a = a' ∧ b = b'
def SatoTateGL3 (f : Form F) : Prop := ∀ Φ : Circle → Circle → Circle → ℂ, Continuous (fun p : Circle × Circle × Circle => Φ p.1 p.2.1 p.2.2) →
  (∀ x y z, Φ x y z = Φ y x z ∧ Φ x y z = Φ x z y) → (∀ c x y z, Φ (c * x) (c * y) (c * z) = Φ x y z) →
  ∀ x y z : Pl F → Circle, (∀ᶠ v in cofinite, Sat v f.φ {(x v : ℂ), (y v : ℂ), (z v : ℂ)}) →
    Tendsto (fun X : ℝ => (∑ᶠ v ∈ {v | q v ≤ X}, Φ (x v) (y v) (z v)) / {v : Pl F | q v ≤ X}.ncard) atTop
      (𝓝 ((6 * (2 * Real.pi) ^ 3 : ℂ)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi,
        Φ (.exp s) (.exp t) (.exp u) * (‖((Circle.exp s : ℂ) - Circle.exp t) * ((Circle.exp s : ℂ) - Circle.exp u) *
          ((Circle.exp t : ℂ) - Circle.exp u)‖ ^ 2 : ℝ)))
end
def Trichotomy : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 2 → Unr f → Dihedral f ∨
  (Bounded f ∧ ∀ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} → s = t) ∨ (SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f)
def SatoTateGL2 : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 2 → Unr f → ¬ Dihedral f →
  (∃ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} ∧ s ≠ t) → SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f
def LevelStep : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 3 → Unr f → Level f 1 ∧
  ∀ l, 1 ≤ l → Level f l → ∀ a b, a + b ≤ l + 1 → Lift f a b
def SymmetricCubeLiftGL3 : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 3 → Unr f → CuspLift f 1 1 → ∀ a b, a + b ≤ 3 → Lift f a b
def SatoTateDichotomyGL3 : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 3 → Unr f →
  ((∀ l, Level f l) ∧ SatoTateGL3 f) ∨ ∃ l, 2 ≤ l ∧ ¬ Level f l ∧ Level f (l - 1) ∧ ∀ a b, a + b ≤ l → Lift f a b
end CyclicBaseChange
