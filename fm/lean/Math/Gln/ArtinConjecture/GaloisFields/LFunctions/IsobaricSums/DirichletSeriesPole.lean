import Gln.ArtinConjecture.GaloisFields.LFunctions.IsobaricSums.RamakrishnanLemma
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.VirtualIsobaricSum
open Filter IsDedekindDomain NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {k : ℕ}

def RankinSelbergDirichletTwists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m m' : ℕ) (φ : RamanujanSelberg.G F m → ℂ) (φ' : RamanujanSelberg.G F m' → ℂ)
    (a b : RamanujanSelberg.Pl F → Multiset ℂ) (S : Finset (RamanujanSelberg.Pl F)),
    0 < m → 0 < m' → RamanujanSelberg.IsCuspForm φ → RamanujanSelberg.IsCuspForm φ' → (∀ w ∉ S, RamanujanSelberg.Sat w φ (a w)) → (∀ w ∉ S, RamanujanSelberg.Sat w φ' (b w)) →
    let Z : (ℕ → ℂ) → ℝ → ℂ := fun χ t => ∑' x : RamanujanSelberg.Pl F × ℕ, if x.1 ∈ S then 0 else RankinSelbergLogTerm a b χ t x
    (∀ χ : ℕ → ℂ, (∀ k, ‖χ k‖ ≤ 1) → ∀ t : ℝ, 1 < t →
      Summable fun x : RamanujanSelberg.Pl F × ℕ => ‖if x.1 ∈ S then 0 else RankinSelbergLogTerm a b χ t x‖) ∧
    (∃ C : ℝ, ∀ t ∈ Set.Ioc (1 : ℝ) 2,
      ‖Z (fun _ => 1) t - (if ∀ᶠ w in cofinite, a w = b w then (Real.log (1 / (t - 1)) : ℂ) else 0)‖ ≤ C) ∧
    ∀ (M : ℕ) (ε : DirichletCharacter ℂ M), (∃ q : ℕ, q.Prime ∧ q ∣ ε.conductor ∧ ¬ (q : ℤ) ∣ NumberField.discr F ∧
      ∀ w : RamanujanSelberg.Pl F, ((q : ℤ) : 𝓞 F) ∈ w.asIdeal → w ∉ S) →
      ∃ C : ℝ, ∀ t ∈ Set.Ioc (1 : ℝ) 2, |(Z (fun k => ε k) t).re| ≤ C

def RamTw2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (φ : RamanujanSelberg.G F N → ℂ) (χ : RamanujanSelberg.G F 1 → ℂ) (u : RamanujanSelberg.Pl F) (k : ℕ) (a : Multiset ℂ),
    0 < N → RamanujanSelberg.IsCuspForm φ → RamanujanSelberg.IsCuspForm χ → RamanujanSelberg.Sat u φ a →
    (∀ᶠ w in cofinite, ∃ b, RamanujanSelberg.Sat w φ b) → (∀ᶠ w in cofinite, ∃ t, RamanujanSelberg.Sat w χ {t}) →
    (¬ ∀ z ∈ RamanujanSelberg.KO u 1, ∀ g, χ (g * RamanujanSelberg.finitePlaceEmbedding u z) ^ k = χ g ^ k) →
    ¬ ∀ᶠ w in cofinite, ∀ b t, RamanujanSelberg.Sat w φ b → RamanujanSelberg.Sat w χ {t} → b = b.map (· * t ^ k)

def VirtualSumLemmaOfRankinSelbergTwists : Prop := RankinSelbergDirichletTwists → SparseVirtualIsobaricSumZero
def TwistLemmaOfVirtualSumVariant : Prop := SparseVirtualIsobaricSumZero → RamTw2 → CuspFormRamifiedTwistLemma

def VirtualIsobaricSum₂.Z (D : VirtualIsobaricSum₂ F k) (S : Finset (RamanujanSelberg.Pl F)) (χ : ℕ → ℂ) (s : ℝ) : ℂ :=
  ∑' x : RamanujanSelberg.Pl F × ℕ, if x.1 ∈ S then 0 else
    ((‖D.a x.1 (x.2 + 1)‖ ^ 2 : ℝ) : ℂ) * χ (Ideal.absNorm x.1.asIdeal ^ (x.2 + 1)) /
      (((x.2 + 1 : ℕ) : ℂ) * (((Ideal.absNorm x.1.asIdeal : ℝ) ^ (((x.2 + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ))

def VirtualIsobaricSum₂.Top (D : VirtualIsobaricSum₂ F k) (y : ℝ) (d : ℕ) : Prop :=
  (∃ i, D.y i = y) ∧ (∀ i, D.y i ≤ y) ∧ (d : ℤ) = ∑ i with D.y i = y, D.n i ^ 2

def VirtualSumSeriesEstimates : Prop :=
  RankinSelbergDirichletTwists → ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (D : VirtualIsobaricSum₂ F k) (y : ℝ) (d : ℕ), D.Valid → D.Top y d →
    ∃ S₀ : Finset (RamanujanSelberg.Pl F), (∀ i, ∀ w ∉ S₀, RamanujanSelberg.Sat w (D.φ i) (D.sat i w)) ∧
      ∀ S : Finset (RamanujanSelberg.Pl F), S₀ ⊆ S →
        (∀ χ : ℕ → ℂ, (∀ m, ‖χ m‖ ≤ 1) → ∀ s : ℝ, 1 + 2 * y < s → Summable fun x : RamanujanSelberg.Pl F × ℕ =>
          ‖if x.1 ∈ S then 0 else ((‖D.a x.1 (x.2 + 1)‖ ^ 2 : ℝ) : ℂ) * χ (Ideal.absNorm x.1.asIdeal ^ (x.2 + 1)) /
            (((x.2 + 1 : ℕ) : ℂ) * (((Ideal.absNorm x.1.asIdeal : ℝ) ^ (((x.2 + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ))‖) ∧
        (∃ C : ℝ, ∀ s ∈ Set.Ioc (1 + 2 * y) (2 + 2 * y),
          ‖D.Z S (fun _ => 1) s - (d : ℂ) * (Real.log (1 / (s - 1 - 2 * y)) : ℂ)‖ ≤ C) ∧
        ∀ (M : ℕ) (ε : DirichletCharacter ℂ M), (∃ q : ℕ, q.Prime ∧ q ∣ ε.conductor ∧
          ¬ (q : ℤ) ∣ NumberField.discr F ∧ ∀ w : RamanujanSelberg.Pl F, ((q : ℤ) : 𝓞 F) ∈ w.asIdeal → w ∉ S) →
          ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 + 2 * y) (2 + 2 * y), |(D.Z S (fun m => ε m) s).re| ≤ C

def VirtualSumAveraging : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (D : VirtualIsobaricSum₂ F k) (y : ℝ) (d : ℕ), D.Valid → D.Top y d →
    ∃ S₀ : Finset (RamanujanSelberg.Pl F), (∀ i, ∀ w ∉ S₀, RamanujanSelberg.Sat w (D.φ i) (D.sat i w)) ∧
      ∀ S : Finset (RamanujanSelberg.Pl F), S₀ ⊆ S →
        (∀ χ : ℕ → ℂ, (∀ m, ‖χ m‖ ≤ 1) → ∀ s : ℝ, 1 + 2 * y < s → Summable fun x : RamanujanSelberg.Pl F × ℕ =>
          ‖if x.1 ∈ S then 0 else ((‖D.a x.1 (x.2 + 1)‖ ^ 2 : ℝ) : ℂ) * χ (Ideal.absNorm x.1.asIdeal ^ (x.2 + 1)) /
            (((x.2 + 1 : ℕ) : ℂ) * (((Ideal.absNorm x.1.asIdeal : ℝ) ^ (((x.2 + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ))‖) ∧
        (∃ C : ℝ, ∀ s ∈ Set.Ioc (1 + 2 * y) (2 + 2 * y),
          ‖D.Z S (fun _ => 1) s - (d : ℂ) * (Real.log (1 / (s - 1 - 2 * y)) : ℂ)‖ ≤ C) ∧
        ∀ (M : ℕ) (ε : DirichletCharacter ℂ M), (∃ q : ℕ, q.Prime ∧ q ∣ ε.conductor ∧
          ¬ (q : ℤ) ∣ NumberField.discr F ∧ ∀ w : RamanujanSelberg.Pl F, ((q : ℤ) : 𝓞 F) ∈ w.asIdeal → w ∉ S) →
          ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 + 2 * y) (2 + 2 * y), |(D.Z S (fun m => ε m) s).re| ≤ C) → SparseVirtualIsobaricSumZero


end ArtinGalois.VirtualIsobaricSum
