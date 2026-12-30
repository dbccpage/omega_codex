import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l)
abbrev NodeMatrixFamily (l r : ℕ) [Fact l.Prime] := PruferNode l r → Matrix (Fin 2) (Fin 2) ℂ_[l]
def OnTripodLines (x : PruferNode l 2) : Prop := x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 0
structure WallSenOperatorDatum (u : Fam l 2) (Θ : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l) : Prop where
  isR : ∀ σ, IsIsometryFixingField k σ → (∀ i j, IsIwasawaFunction₂ E fun x => u σ x i j) ∧ u σ 0 = 1 ∧ ∀ x, u σ x 1 0 = 0
  senOperatorCocycle : ∀ x, Coc k fun σ => u σ x
  jd : JD E k (fun σ x => u σ x 1 1 / u σ x 0 0) A B
  sen : ∀ x, IsSen (fun σ => u σ x) (Θ x) ∧ Θ x 0 0 = 0 ∧ Θ x 1 0 = 0 ∧ Θ x 1 1 = if sm x < 1 then 0 else -1
  od : ∀ i j, HasGrowthOrder E 1 fun x => Θ x i j
def bd (u : Fam l 2) (d : ℕ) (Y : NodeMatrixFamily l 2) : Fam l 2 := fun σ x => chi σ ^ d • (u σ x * (Y x).map σ * (u σ x)⁻¹) - Y x
def IsBoundedVanishingOnLines (Y : NodeMatrixFamily l 2) : Prop := (∀ i j, HasGrowthOrder E 0 fun x => Y x i j) ∧ ∀ x, OnTripodLines x → Y x = 0
structure SenOperatorExtensionData (u : Fam l 2) (Θ : NodeMatrixFamily l 2) (d : ℕ) (c : Fam l 2) (F : NodeMatrixFamily l 2) : Prop where
  bdd : ∃ K, ∀ σ, IsIsometryFixingField k σ → (∀ i j, Bd E K fun x => c σ x i j) ∧ ∀ x, OnTripodLines x → c σ x = 0
  fromBlocksCocycle : ∀ x, Coc k fun σ => fromBlocks (chi σ ^ d • u σ x) (c σ x * u σ x) 0 (u σ x)
  sen : ∀ x, IsSen (fun σ => fromBlocks (chi σ ^ d • u σ x) (c σ x * u σ x) 0 (u σ x))
    (fromBlocks (Θ x + (d : ℂ_[l]) • 1) (F x) 0 (Θ x))
  od : ∀ i j, HasGrowthOrder E 1 (fun x => F x i j) ∧ HasGrowthOrder E 1 fun x => if sm x < 1 then F x i j else 0
structure TowerFamiliesCongruent (d : ℕ) (U U' c : Fam l 3) : Prop where
  isR : ∀ σ, IsIsometryFixingField k σ → (∀ i j, IsIwasawaFunction₂ E fun x => c σ x i j) ∧ (∀ x, U' σ x = U σ x + S E (x 2) ^ d • c σ x) ∧
    (∀ x, Wall x → U' σ x = U σ x) ∧ (d = 1 → ∀ x, c σ (w3 x) 1 0 = 0)
  congruentFamilyCocycle : ∀ x, Coc k fun σ => U' σ x
  sen : ∀ x, ¬ Wall x → sm x < 1 ∨ 2 < sm x →
    ∃ a : ℂ_[l], IsSen (fun σ => U σ x) (a • 1) ∧ IsSen (fun σ => U' σ x) (a • 1)
end D
def PruferNodeFunctionProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (φ : Au l → PruferNode l 2 → ℂ_[l]),
  (∀ σ, IsIsometryFixingField k σ → Bd E 1 (φ σ)) → NoV E k φ → HasL E k φ
def ScalarSignDichotomy : Prop := ∀ (l : ℕ) [Fact l.Prime] (A B : PruferGroup l →+ PruferGroup l), (A = B → A = 0) → Good A B 1 ∨ Good A B (-1)
def ExistsWallSenOperator : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (U : Fam l 3) (A B : PruferGroup l →+ PruferGroup l), RankTwoModuleDatum E k U A B → H0 U →
  ∃ Θ, WallSenOperatorDatum E k (fun σ x => U σ (w3 x)) Θ A B ∧ (∀ x, x 0 = 0 ∨ x 1 = 0 → Θ x = 0) ∧
    HasGrowthOrder E 1 fun x => if sm x < 1 then S E (-(x 0 + x 1)) * Θ x 0 1 else 0
def WallSenOperatorRigidity : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (u : Fam l 2) (Θ : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l),
  WallSenOperatorDatum E k u Θ A B → (A = B → A = 0) → (∀ x, x 0 = 0 ∨ x 1 = 0 → Θ x = 0) →
  (HasGrowthOrder E 1 fun x => if sm x < 1 then S E (-(x 0 + x 1)) * Θ x 0 1 else 0) → ∀ x, sm x < 1 → Θ x = 0
def WallCocycleReduction : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (u c : Fam l 2) (Θ F : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l) (d : ℕ),
  WallSenOperatorDatum E k u Θ A B → SenOperatorExtensionData E k u Θ d c F →
  (∀ σ, IsIsometryFixingField k σ → ∀ x, bd u d F σ x = (d : ℂ_[l]) • c σ x + Θ x * c σ x - c σ x * Θ x) ∧ (∀ x, OnTripodLines x → F x = 0) ∧
  (∀ x, (∀ σ, IsIsometryFixingField k σ → c σ x 1 0 = 0) → F x 1 0 = 0) ∧
  ((∀ x, sm x < 1 → Θ x = 0) → ∀ Y, IsBoundedVanishingOnLines E Y →
    SenOperatorExtensionData E k u Θ d (c - bd u d Y) fun x => F x - ((d : ℂ_[l]) • Y x + Θ x * Y x - Y x * Θ x))
def WallCocycleLowerEntry : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (u c : Fam l 2) (Θ F : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l) (d : ℕ),
  WallSenOperatorDatum E k u Θ A B → SenOperatorExtensionData E k u Θ d c F → (A = B → A = 0) → 2 ≤ d →
  ∃ Y, IsBoundedVanishingOnLines E Y ∧ ∀ σ, IsIsometryFixingField k σ → ∀ x, c σ x 1 0 = bd u d Y σ x 1 0
def Xdg : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (u c : Fam l 2) (Θ F : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l) (d : ℕ),
  WallSenOperatorDatum E k u Θ A B → SenOperatorExtensionData E k u Θ d c F → 1 ≤ d → (∀ σ, IsIsometryFixingField k σ → ∀ x, c σ x 1 0 = 0) →
  ∃ Y, IsBoundedVanishingOnLines E Y ∧ ∀ σ, IsIsometryFixingField k σ → ∀ x, bd u d Y σ x 1 0 = 0 ∧ ∀ i, c σ x i i = bd u d Y σ x i i
def WallCocycleUpperEntry : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (u c : Fam l 2) (Θ F : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l) (d : ℕ),
  WallSenOperatorDatum E k u Θ A B → SenOperatorExtensionData E k u Θ d c F → (A = B → A = 0) → 1 ≤ d →
  (∀ σ, IsIsometryFixingField k σ → ∀ x, c σ x 1 0 = 0 ∧ ∀ i, c σ x i i = 0) → ∃ Y, IsBoundedVanishingOnLines E Y ∧ ∀ σ, IsIsometryFixingField k σ → c σ = bd u d Y σ
def PowerSeriesNodeSupBound : Prop := ∀ (l r : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (K K' : ℝ) (a : (Fin r → ℕ) → ℂ_[l]), (∀ d, ‖a d‖ ≤ K') →
  (∀ x : PruferNode l r, ‖∑' d, a d * ∏ j, S E (x j) ^ d j‖ ≤ K) → ∀ d, ‖a d‖ ≤ K
def Frb : Prop := ∀ (l r : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (Y : PruferNode l r → ℂ_[l]),
  (Bd E 1 Y → ∃ Y', Bd E 1 Y' ∧ Y' 0 = Y 0 ^ l ∧ (∀ x, ‖Y' (l • x) - Y x ^ l‖ ≤ (l : ℝ)⁻¹) ∧
    ((∀ x, ‖Y' x - Y x‖ ≤ (l : ℝ)⁻¹) → ∃ Y₀, IsIwasawaFunction₂ E Y₀ ∧ ∀ x, ‖Y x - Y₀ x‖ ≤ (l : ℝ)⁻¹)) ∧
  (IsIwasawaFunction₂ E Y → (∀ x, ‖Y (l • x) - Y x ^ l‖ ≤ (l : ℝ)⁻¹) ∧ ((∀ x, ‖Y x‖ ≤ (l : ℝ)⁻¹) → IsIwasawaFunction₂ E fun x => Y x / l))
def R9 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (u : Fam l 2) (Θ Y : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l) (d : ℕ),
  WallSenOperatorDatum E k u Θ A B → (∀ i j, HasGrowthOrder E 0 fun x => Y x i j) → Y 0 = 0 →
  (∀ K, (∀ σ, IsIsometryFixingField k σ → ∀ x, EntriesNormLe₁₆ (bd u d Y σ x) K) → ∀ x, EntriesNormLe₁₆ (Y x) K) ∧
  ((∀ σ, IsIsometryFixingField k σ → ∀ i j, IsIwasawaFunction₂ E fun x => bd u d Y σ x i j) → ∀ i j, IsIwasawaFunction₂ E fun x => Y x i j)
def X1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (U U' : Fam l 3) (A B : PruferGroup l →+ PruferGroup l),
  RankTwoModuleDatum E k U A B → RankTwoModuleDatum E k U' A B → H0 U → H0 U' → Rel E k U U' → ∃ c, TowerFamiliesCongruent E k 1 U U' c
def RankTwoModuleCocycleExtension : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (U U' c : Fam l 3) (Θ : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l) (d : ℕ),
  RankTwoModuleDatum E k U A B → WallSenOperatorDatum E k (fun σ x => U σ (w3 x)) Θ A B → 1 ≤ d → TowerFamiliesCongruent E k d U U' c →
  ∃ F, SenOperatorExtensionData E k (fun σ x => U σ (w3 x)) Θ d (fun σ x => c σ (w3 x) * (U σ (w3 x))⁻¹) F
def TowerFamilyExtensionProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (U U' c : Fam l 3) (Y : NodeMatrixFamily l 2) (A B : PruferGroup l →+ PruferGroup l) (d : ℕ),
  RankTwoModuleDatum E k U A B → 1 ≤ d → TowerFamiliesCongruent E k d U U' c → (∀ i j, IsIwasawaFunction₂ E fun x => Y x i j) → (∀ x, OnTripodLines x → Y x = 0) →
  (∀ σ, IsIsometryFixingField k σ → ∀ x, c σ (w3 x) * (U σ (w3 x))⁻¹ = bd (fun σ x => U σ (w3 x)) d Y σ x) →
  ∃ (X : NodeMatrixFamily l 3) (U'' c' : Fam l 3), (∀ i j, IsIwasawaFunction₂ E fun x => X x i j) ∧ (∀ x, EntriesNormLe₁₆ (X x - 1) (‖S E (x 2)‖ ^ d)) ∧
    (∀ x, Wall x → X x = 1) ∧ TowerFamiliesCongruent E k (d + 1) U U'' c' ∧ ∀ σ, IsIsometryFixingField k σ → ∀ x, X x * U'' σ x = U' σ x * (X x).map σ
def WallVanishingAtNodes : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (g : PruferNode l 3 → ℂ_[l]), HasGrowthOrder E 0 g →
  (∀ x, x 2 = 0 → g x = 0) → (∀ σ, IsIsometryFixingField k σ → ∀ x, σ (g x) = g x) → g = 0
end PadicSections.G.SectionDatumSenTheory
