import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

namespace PadicSections
namespace G

def IsProfiniteDegree {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger) : Prop :=
  ∀ n : ℕ+, (∀ g h : G, (deg (g * h)).1 n = (deg g).1 n + (deg h).1 n) ∧
    IsOpen {g : G | (deg g).1 n = 0}

def SameCyclicClassMod {G : Type} [Group G] (N : Subgroup G) [N.Normal] (x x' : G) : Prop :=
  ∃ c : G ⧸ N, Subgroup.zpowers (QuotientGroup.mk x' : G ⧸ N) =
    (Subgroup.zpowers (QuotientGroup.mk x : G ⧸ N)).map (MulAut.conj c).toMonoidHom

structure ProfiniteCorrespondenceDatum (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G]
    [TopologicalSpace G] where
  deg' : G' → ProfiniteInteger
  deg : G → ProfiniteInteger
  CC : Set (G' × G)

variable {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]

structure IsGoodCorrespondenceDatum (D : ProfiniteCorrespondenceDatum G' G) : Prop where
  prof' : IsTopologicalGroup G' ∧ CompactSpace G' ∧ TotallyDisconnectedSpace G'
  isProfinite₂ : IsTopologicalGroup G ∧ CompactSpace G ∧ TotallyDisconnectedSpace G
  deg'_deg : IsProfiniteDegree D.deg'
  deg_deg : IsProfiniteDegree D.deg
  deg_onto : ∀ a : ProfiniteInteger, ∃ g : G, D.deg g = a
  deg'_d0 : ∃ d0 : ℕ, 0 < d0 ∧ (∃ g : G', D.deg' g = ProfiniteInteger.ofNat d0) ∧
    (∀ a : ProfiniteInteger, ∃ g : G', D.deg' g = ProfiniteInteger.mul (ProfiniteInteger.ofNat d0) a) ∧
    ∀ g : G', ∃ a : ProfiniteInteger, D.deg' g = ProfiniteInteger.mul (ProfiniteInteger.ofNat d0) a
  deg'_dense : Dense {g : G' | ∃ m : ℕ, 0 < m ∧ D.deg' g = ProfiniteInteger.ofNat m}
  noTors : ∀ x : G, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1
  closed : IsClosed D.CC
  onto : ∀ g : G', ∃ x : G, (g, x) ∈ D.CC
  conj' : ∀ g x (c : G'), (g, x) ∈ D.CC → (c * g * c⁻¹, x) ∈ D.CC
  conj : ∀ g x (c : G), (g, x) ∈ D.CC → (g, c * x * c⁻¹) ∈ D.CC
  pow : ∀ g x g₁ x₁ (a : ProfiniteInteger), (g, x) ∈ D.CC → IsProfinitePow g a g₁ → IsProfinitePow x a x₁ →
    (g₁, x₁) ∈ D.CC
  deg_eq : ∀ g x, (g, x) ∈ D.CC → D.deg x = D.deg' g
  one : ∀ x, ((1 : G'), x) ∈ D.CC → x = 1
  C1 : ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) →
    ∃ N'' : Subgroup G', IsOpenNormalSubgroup N'' ∧ ∀ g g' x x', g⁻¹ * g' ∈ N'' → (g, x) ∈ D.CC →
      (g', x') ∈ D.CC → SameCyclicClassMod N x x'

def HasProfinitePowInCorrespondence (D : ProfiniteCorrespondenceDatum G' G) (th : G' →* G) : Prop :=
  ∀ g : G', ∃ (i : ProfiniteInteger) (x : G), IsProfinitePow (th g) i x ∧ (g, x) ∈ D.CC

def ExistsContinuousHomPowInCorr (D : ProfiniteCorrespondenceDatum G' G) : Prop :=
  ∃ th : G' →* G, Continuous th ∧ HasProfinitePowInCorrespondence D th

def IsDegreeScaledSection (D : ProfiniteCorrespondenceDatum G' G) (th : G' →* G) (a : ProfiniteInteger) : Prop :=
  (∀ g : G', ∃ x : G, IsProfinitePow (th g) a x ∧ (g, x) ∈ D.CC) ∧
    (∀ g : G', D.deg' g = ProfiniteInteger.mul a (D.deg (th g))) ∧
    ∀ g : G', D.deg' g = ProfiniteInteger.zero ↔ D.deg (th g) = ProfiniteInteger.zero

def FiniteLevelHoms (D : ProfiniteCorrespondenceDatum G' G) (N : Subgroup G) [N.Normal] : Set (G' →* G ⧸ N) :=
  {th | ∀ g : G', ∃ x : G, (g, x) ∈ D.CC ∧
    (QuotientGroup.mk x : G ⧸ N) ∈ Subgroup.zpowers (th g)}

def HasFiniteLevelHoms (D : ProfiniteCorrespondenceDatum G' G) : Prop :=
  ∃ U : Subgroup G → Subgroup G', (∀ N, IsOpenNormalSubgroup N → IsOpenNormalSubgroup (U N)) ∧
    ∀ (N₁ : Subgroup G) [N₁.Normal], IsOpen (N₁ : Set G) → ∃ th ∈ FiniteLevelHoms D N₁,
      ∀ N : Subgroup G, IsOpenNormalSubgroup N → N₁ ≤ N → ∀ g ∈ U N,
        ∃ y ∈ N, th g = (QuotientGroup.mk y : G ⧸ N₁)

def ContinuousHomOfFiniteLevels : Prop :=
  ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    (D : ProfiniteCorrespondenceDatum G' G), IsGoodCorrespondenceDatum D → HasFiniteLevelHoms D → ExistsContinuousHomPowInCorr D

def DegreeScaledSectionOfHom : Prop :=
  ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    (D : ProfiniteCorrespondenceDatum G' G), IsGoodCorrespondenceDatum D → ∀ th : G' →* G, Continuous th → HasProfinitePowInCorrespondence D th →
      ∃ a : ProfiniteInteger, IsDegreeScaledSection D th a

def DegreeCompCongrModuli (ab : ℕ → ℕ+) (D : ProfiniteCorrespondenceDatum G' G) (th : G' →* G) : Prop :=
  ∀ (b : ℕ) (g : G'), (D.deg (th g)).1 (ab b) = (D.deg' g).1 (ab b)

def ExponentOneAtPrimePowers : Prop :=
  ∀ (l : ℕ) (hl : l.Prime) (ab : ℕ → ℕ+), (∀ k : ℕ, ∃ b : ℕ, l ^ k ∣ (ab b : ℕ)) →
    ∀ (G' G : Type) [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
      (D : ProfiniteCorrespondenceDatum G' G), IsGoodCorrespondenceDatum D → ∀ (th : G' →* G) (a : ProfiniteInteger),
        IsDegreeScaledSection D th a → DegreeCompCongrModuli ab D th → ∀ k : ℕ, a.1 ⟨l ^ k, pow_pos hl.pos k⟩ = 1

def ExistsDegreeCompatibleHom (l : ℕ) (hl : l.Prime) (ab : ℕ → ℕ+) (D : ProfiniteCorrespondenceDatum G' G) : Prop :=
  ∃ th : G' →* G, Continuous th ∧ DegreeCompCongrModuli ab D th ∧ ∃ a : ProfiniteInteger, IsDegreeScaledSection D th a ∧
    ∀ k : ℕ, a.1 ⟨l ^ k, pow_pos hl.pos k⟩ = 1

theorem existsDegreeCompatibleHom_of_finiteLevels (l : ℕ) (hl : l.Prime) (ab : ℕ → ℕ+) (hab : ∀ k : ℕ, ∃ b : ℕ, l ^ k ∣ (ab b : ℕ))
    (hLim : ContinuousHomOfFiniteLevels) (hT8 : DegreeScaledSectionOfHom) (hAl : ExponentOneAtPrimePowers) (D : ProfiniteCorrespondenceDatum G' G) (h01 : IsGoodCorrespondenceDatum D)
    (h5 : HasFiniteLevelHoms D) (h6 : ∀ th : G' →* G, Continuous th → HasProfinitePowInCorrespondence D th → DegreeCompCongrModuli ab D th) :
    ExistsDegreeCompatibleHom l hl ab D := by
  obtain ⟨th, hc, h7⟩ := hLim G' G D h01 h5
  obtain ⟨a, ha⟩ := hT8 G' G D h01 th hc h7
  exact ⟨th, hc, h6 th hc h7, a, ha, hAl l hl ab hab G' G D h01 th a ha (h6 th hc h7)⟩

end G
end PadicSections

namespace PadicSections
namespace G

variable {G : Type} [Group G] [TopologicalSpace G]

def InfinitelyManyDecompositionGroupsLe (W S : Type) (Dw : W → Subgroup G) (psi : S → W) : Prop :=
  ∀ N : Subgroup G, IsOpenNormalSubgroup N → {w : W | w ∈ Set.range psi ∧ Dw w ≤ N}.Infinite

end G
end PadicSections
