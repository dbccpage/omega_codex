import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

section
variable {G : Type} [Group G]

def SatisfiesBraidRelations (n : ℕ) (σ : ℕ → G) : Prop :=
  (∀ i, i + 1 < n → σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1)) ∧
    ∀ i j, i + 1 < j → j < n → Commute (σ i) (σ j)

def yy (σ : ℕ → G) : ℕ → G
  | 0 => 1
  | i + 1 => σ i * yy σ i * σ i

def om (σ : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => om σ k * yy σ k

structure IsAssociatorOperation (φ : G → G → G) (μ : G → G) : Prop where
  cf : ∀ g a b, φ (g * a * g⁻¹) (g * b * g⁻¹) = g * φ a b * g⁻¹
  cm : ∀ g a, μ (g * a * g⁻¹) = g * μ a * g⁻¹
  one : φ 1 1 = 1
  drop : ∀ a b c d, Commute c a → Commute c b → Commute d a → Commute d b → Commute c d →
    φ (a * c) (b * d) = φ a b
  mul : ∀ a b, Commute a b → μ (a * b) = μ a * μ b
  two : ∀ a b, φ a b * φ b a = 1
  three : ∀ a b, φ (a * b)⁻¹ a * μ (a * b)⁻¹ * φ b (a * b)⁻¹ * μ b * φ a b * μ a = 1

def lm (μ : G → G) (a : G) : G := μ a * μ a * a
def tA (φ : G → G → G) (μ : G → G) (v s : G) : G := (φ v (s ^ 2))⁻¹ * lm μ s * φ v (s ^ 2)
def sa (φ : G → G → G) (μ : G → G) (σ : ℕ → G) (i : ℕ) : G := tA φ μ (yy σ i) (σ i)

def B3 (v s t : G) : Prop := v * s * v * s = s * v * s * v ∧ Commute v t ∧ s * t * s = t * s * t

def PentagonRelation (φ : G → G → G) (v s t : G) : Prop :=
  φ v (s * t ^ 2 * s) * φ (s * v * s) (t ^ 2) =
    φ (s ^ 2) (t ^ 2) * φ (v * s * v * s * (s ^ 2)⁻¹) (t * s ^ 2 * t) * φ v (s ^ 2)
end

def W1 : Prop := ∀ (G : Type) [Group G] (n : ℕ) (σ : ℕ → G), SatisfiesBraidRelations n σ →
  (∀ i j, i + 1 < j → j ≤ n → Commute (σ i) (yy σ j)) ∧
  (∀ i j, j < i → i < n → Commute (σ i) (yy σ j)) ∧
  (∀ i j, i ≤ n → j ≤ n → Commute (yy σ i) (yy σ j)) ∧
  (∀ i k, i + 1 < k → k ≤ n + 1 → Commute (σ i) (om σ k)) ∧
  ∀ i k, k ≤ i → i < n → Commute (σ i) (om σ k)
def D1 : Prop := ∀ (G : Type) [Group G] (φ : G → G → G) (μ : G → G), IsAssociatorOperation φ μ → ∀ s t : G,
  s * t * s = t * s * t →
  lm μ s * tA φ μ (s ^ 2) t * lm μ s = tA φ μ (s ^ 2) t * lm μ s * tA φ μ (s ^ 2) t
def BraidActionFact1 : Prop := ∀ (G : Type) [Group G] (φ : G → G → G) (μ : G → G), IsAssociatorOperation φ μ → ∀ v s : G,
  v * s * v * s = s * v * s * v → tA φ μ v s * lm μ v * tA φ μ v s = lm μ (s * v * s)
def D2 : Prop := ∀ (G : Type) [Group G] (φ : G → G → G) (μ : G → G), IsAssociatorOperation φ μ → ∀ v s t : G,
  B3 v s t → PentagonRelation φ v s t →
  tA φ μ v s * tA φ μ (s * v * s) t * tA φ μ v s =
    tA φ μ (s * v * s) t * tA φ μ v s * tA φ μ (s * v * s) t
def D3 : Prop := ∀ (G : Type) [Group G] (φ : G → G → G) (μ : G → G), IsAssociatorOperation φ μ →
  (∀ v s t, B3 v s t → PentagonRelation φ v s t) → ∀ (n : ℕ) (σ : ℕ → G), SatisfiesBraidRelations n σ →
  SatisfiesBraidRelations n (sa φ μ σ) ∧ (∀ i ≤ n, yy (sa φ μ σ) i = lm μ (yy σ i)) ∧
    ∀ k ≤ n + 1, om (sa φ μ σ) k = lm μ (om σ k)
def BraidActionImplication1 : Prop := D1 → D2
def BraidActionImplication2 : Prop := W1 → BraidActionFact1 → D2 → D3

section
variable (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]
def ph (f : F2) : P → P → P := fun a b => ev a b f
def mu (m : ProfiniteInt₃) : P → P := fun a => zp a m
end

structure HexagonConditions (m : ProfiniteInt₃) (f : F2) : Prop where
  der : f ∈ (commutator F2).topologicalClosure
  two : f * ev fy fx f = 1
  three : ev (fx * fy)⁻¹ fx f * zp (fx * fy)⁻¹ m * ev fy (fx * fy)⁻¹ f * zp fy m * f * zp fx m = 1
  bij : Function.Bijective (act m f)

def OpP : Prop := ∀ m f, HexagonConditions m f → ∀ (P : Type) [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P], IsAssociatorOperation (ph P f) (mu P m)
def Cab : Prop := ∀ m f, IsGrothendieckTeichmullerPair m f → ∀ (P : Type) [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (v s t : P),
  B3 v s t → PentagonRelation (ph P f) v s t
def IsLambdaUnit (m : ProfiniteInt₃) : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (g : P),
  g ∈ Set.range (zp (lp g m))
def BraidActionImplication3 : Prop := ∀ m f, HexagonConditions m f → IsLambdaUnit m

def sd (n i : ℕ) : Br n := if h : i < n then PresentedGroup.of ⟨i, h⟩ else 1
abbrev BraidModFullTwist (n : ℕ) : Type := Br n ⧸ Subgroup.normalClosure {om (sd n) (n + 1)}
abbrev ProfiniteBraidModFullTwist (n : ℕ) : Type := Hat (BraidModFullTwist n)
def qq (n : ℕ) : Hat (Br n) →ₜ* ProfiniteBraidModFullTwist n := Hat.lift (Hat.of.comp (QuotientGroup.mk' _))
def sb (n i : ℕ) : Hat (Br n) := Hat.of (sd n i)
def sq (n i : ℕ) : ProfiniteBraidModFullTwist n := qq n (sb n i)

section
variable {P R : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
def PureBraidSubgroup (σ : ℕ → P) : Subgroup P :=
  (Subgroup.normalClosure (Set.range fun i => σ i ^ 2)).topologicalClosure
def EraseStrandGraph (n : ℕ) (σ : ℕ → P) (τ : ℕ → R) : Subgroup (P × R) :=
  (Subgroup.closure ({x | ∃ i < n, x = (σ i, τ i)} ∪ {(σ n ^ 2, 1)})).topologicalClosure
end
abbrev AuxiliaryBraidTypeOfRank (n : ℕ) := PureBraidSubgroup (sq n)
abbrev EraseStrandGraphQuotient (n : ℕ) := EraseStrandGraph n (sq (n + 1)) (sq n)
abbrev BraidAuxiliaryType : Type := ∀ n, AuxiliaryBraidTypeOfRank n →ₜ* ProfiniteBraidModFullTwist n

structure IsBraidAutomorphismSystem (m : ProfiniteInt₃) (β : BraidAuxiliaryType) : Prop where
  inj : ∀ n, Function.Injective (β n)
  rng : ∀ n, Set.range (β n) = AuxiliaryBraidTypeOfRank n
  cj : ∀ n (b : ProfiniteBraidModFullTwist n), ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g g' : AuxiliaryBraidTypeOfRank n, g'.1 = b * g.1 * b⁻¹ →
    β n g' = u * b * β n g * (u * b)⁻¹
  forgetAux : ∀ n, ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ (g : AuxiliaryBraidTypeOfRank (n + 1)) (h : AuxiliaryBraidTypeOfRank n), (g.1, h.1) ∈ EraseStrandGraphQuotient n →
    (β _ g, u * β n h * u⁻¹) ∈ EraseStrandGraphQuotient n
  tw : ∀ n, ∀ k ≤ n + 1, ∃ u ∈ AuxiliaryBraidTypeOfRank n, ∀ g : AuxiliaryBraidTypeOfRank n, g.1 = om (sq n) k →
    β n g = u * lp g.1 m * u⁻¹

def e3 : F2 →ₜ* ProfiniteBraidModFullTwist 2 := ev (sq 2 0 ^ 2) (sq 2 1 ^ 2)
def ATri (β : BraidAuxiliaryType) (e : F2 → F2) : Prop :=
  ∃ u ∈ AuxiliaryBraidTypeOfRank 2, ∀ (w : F2) (g : AuxiliaryBraidTypeOfRank 2), g.1 = e3 w → β 2 g = u * e3 (e w) * u⁻¹

def Hopf : Prop := ∀ (G : Type) [Group G] [Group.FG G] (s : Hat G →ₜ* Hat G),
  Function.Surjective s → Function.Injective s
def Cen : Prop := (∀ g : F2, Commute g fx → g ∈ Set.range (zp fx)) ∧
  ∀ j k : ProfiniteInt₃, ∀ n : ℕ, 0 < n → j ^ n = k ^ n → j = k
def Act : Prop := ∀ m f, IsGrothendieckTeichmullerPair m f → ∀ n, ∃ s : ProfiniteBraidModFullTwist n →ₜ* ProfiniteBraidModFullTwist n, Function.Bijective s ∧
  (∀ i < n, s (sq n i) = sa (ph _ f) (mu _ m) (sq n) i) ∧
  ∀ k ≤ n + 1, s (om (sq n) k) = lp (om (sq n) k) m
def ActOf : Prop := OpP → Cab → D3 → Hopf → Act
def GrothendieckTeichmullerLemma : Prop := ∀ m f, IsGrothendieckTeichmullerPair m f → ∃ β, IsBraidAutomorphismSystem m β ∧ ATri β (act m f)
def GrothendieckTeichmullerLemmaImplication : Prop := OpP → Act → GrothendieckTeichmullerLemma

def Ker : Prop := ∀ n, Function.Surjective (qq n) ∧
  (∀ g, qq n g = 1 ↔ g ∈ Set.range (zp (om (sb n) (n + 1)))) ∧
  (∀ g, qq n g ∈ AuxiliaryBraidTypeOfRank n ↔ g ∈ PureBraidSubgroup (sb n)) ∧ ∀ k, om (sb n) k ∈ PureBraidSubgroup (sb n)
def KerOf : Prop := W1 → Ker
def ThreeStrandFact : Prop := Set.BijOn e3 Set.univ (AuxiliaryBraidTypeOfRank 2)
def Fr3Of : Prop := Cen → ThreeStrandFact
def Hex : Prop := ∀ (m : ProfiniteInt₃) (e : F2 →ₜ* F2), Function.Bijective e →
  IsConj (lp fx m) (e fx) →
  (∃ u, ∀ w, ev fy fx (e w) = u * e (ev fy fx w) * u⁻¹) →
  (∃ u, ∀ w, ev fy (fx * fy)⁻¹ (e w) = u * e (ev fy (fx * fy)⁻¹ w) * u⁻¹) →
  ∃ f u, HexagonConditions m f ∧ ∀ w, e w = u * act m f w * u⁻¹
def HexagonOf : Prop := Cen → Hex
def Cyc : Prop := ∀ m f, HexagonConditions m f → ∀ (P : Type) [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (β : P →ₜ* P)
  (ρ : ZMod 5 → P) (d : ZMod 5 → P →ₜ* F2) (χ : ZMod 5 → P →ₜ* ProfiniteInt₃),
  (∀ k, Commute (ρ k) (ρ (k + 1))) → (∀ k, IsConj (lp (ρ k) m) (β (ρ k))) →
  (∀ k, d k (ρ (k - 1)) = fx ∧ d k (ρ (k + 1)) = fy) →
  (∀ k, ∃ u, ∀ g, d k (β g) = u * act m f (d k g) * u⁻¹) →
  (∀ k g, d k g = 1 → Commute g (ρ k) → g ∈ Set.range (zp (ρ k))) →
  (∀ k l, χ k (ρ l) = if k = l then Hat.of (Multiplicative.ofAdd 1) else 1) →
  ev (ρ 4) (ρ 1) f * ev (ρ 3) (ρ 0) f * ev (ρ 2) (ρ 4) f * ev (ρ 1) (ρ 3) f * ev (ρ 0) (ρ 2) f = 1
def CycOf : Prop := Cen → BraidActionImplication3 → Cyc
def ErE : Prop := ∀ n, ∀ g ∈ AuxiliaryBraidTypeOfRank (n + 1), ∃ h ∈ AuxiliaryBraidTypeOfRank n, (g, h) ∈ EraseStrandGraphQuotient n
def ErU : Prop := ∀ n h, (1, h) ∈ EraseStrandGraphQuotient n → h = 1
def CuspLoopCentralisers : Prop := ∀ g x : ProfiniteBraidModFullTwist 3, (x = sq 3 2 ^ 2 ∨ x = om (sq 3) 3) → (g, 1) ∈ EraseStrandGraphQuotient 2 →
  g ∈ AuxiliaryBraidTypeOfRank 3 → Commute g x → g ∈ Set.range (zp x)
def IharaCondition (f : F2) : Prop :=
  let a := sq 3 0 ^ 2; let b := sq 3 1 ^ 2; let c := sq 3 2 ^ 2
  let v := om (sq 3) 3; let w := om (fun i => sq 3 (i + 1)) 3
  ev c v f * ev w a f * ev b c f * ev v w f * ev a b f = 1
def A3 : Prop := ∀ m β, IsBraidAutomorphismSystem m β → ∃ f, HexagonConditions m f ∧ ATri β (act m f)
def BraidActionImplication4 : Prop := ThreeStrandFact → Hex → A3
def A4 : Prop := ∀ m β f, IsBraidAutomorphismSystem m β → HexagonConditions m f → ATri β (act m f) → IharaCondition f
def BraidActionImplication5 : Prop := W1 → Ker → ThreeStrandFact → ErE → ErU → CuspLoopCentralisers → Cyc → A4
def Five : Prop := ∀ m f, HexagonConditions m f → IharaCondition f → IsGrothendieckTeichmullerPair m f
def FiveOf : Prop := W1 → Cen → Ker → OpP → Five

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
