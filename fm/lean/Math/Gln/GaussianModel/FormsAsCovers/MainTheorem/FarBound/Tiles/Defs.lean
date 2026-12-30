import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.FlagLayers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.GenericRanks

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Filter
open scoped ENNReal

variable {K F : Type} [OpField K] [OpField F] [Consts K F]

variable (K F) in
structure Grid where
  sec (t s : ℕ) : Submodule Kᵐᵒᵖ F
  one (t s) : 1 ∈ sec t s
  mul {t s t' s' a b} : a ∈ sec t s → b ∈ sec t' s' → a * b ∈ sec (t + t') (s + s')
  (x ξ : F)
  central (a) : Commute x a ∧ Commute ξ a
  mem : x ∈ sec 1 0 ∧ ξ ∈ sec 0 1

variable (F) in
structure Space : Type 1 where
  (R N : Type)
  [ring : Ring R]
  [group : AddCommGroup N]
  [module : Module R N]
  G : Gauge R
  φ : F →+* Module.End R N

attribute [instance] Space.ring Space.group Space.module

abbrev Space.Sub (𝔸 : Space F) := Submodule 𝔸.R 𝔸.N

abbrev Space.mul (𝔸 : Space F) (L : Set F) (Z : 𝔸.Sub) : 𝔸.Sub := times 𝔸.φ L Z

structure Free (Γ : Grid K F) : Type 1 extends Space F where
  row (t s : ℕ) : toSpace.Sub
  u : ℝ
  pos : 0 < u
  keeps {t s t' s' a v} : a ∈ Γ.sec t' s' → v ∈ row t s → φ a v ∈ row (t + t') (s + s')
  vol (t s) : G (row t s) ⊥ = .ofReal (t * s * u)
  div (t s) : G (row (t + 1) s ⊓ (row (t + 1) s).comap (φ Γ.x)) (row t s) = 0
  step (t s) : G (row t (s + 2)) ((row t (s + 1)).map (φ Γ.ξ) ⊔ row t (s + 1)) = 0

variable {Γ : Grid K F}

structure Free.HasModels (E : Free Γ) (𝓜 : Filter (E.N → F)) : Prop where
  add (v w) : ∀ᶠ σ : E.N → F in 𝓜, σ (v + w) = σ v + σ w
  smul (a v) : ∀ᶠ σ : E.N → F in 𝓜, σ (E.φ a v) = a * σ v
  mem {t s v} : v ∈ E.row t s → ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ Γ.sec (t + 1) (s + 1)
  null {t s v a} : v ∈ E.row t s → (∀ᶠ σ : E.N → F in 𝓜, a * σ v = 0) → E.G (E.R ∙ E.φ a v) ⊥ = 0

def Grid.CokernelLengthLECost (Γ : Grid K F) (T n : ℕ) (c : F) (κ : ℝ) : Prop :=
  ∀ (E : Free Γ) (s : ℕ), E.G (E.row T (s + n)) ((E.row T s).map (E.φ c)) ≤ .ofReal ((κ * s + T * n) * E.u)

structure Free.Monic (E : Free Γ) (γ : Module.End E.R E.N) (m : ℕ) : Prop where
  comm (a) : Commute γ (E.φ a)
  le (t n) : (E.row t n).map γ ≤ E.row t (n + m)
  lead (t n) : E.G (E.row t (n + m + 1)) ((E.row t (n + 1)).map γ ⊔ E.row t (n + m)) = 0

variable (K F) in
structure Band extends Grid K F where
  ring : Subring F
  sec_le {t s a} : a ∈ sec t s → a ∈ ring
  y : F
  y_mem : y ∈ ring
  y_central (a) : Commute y a
  y_unit : IsUnit y
  reach : ℕ

variable {𝔹 : Band K F}

def Free.hi (E : Free 𝔹.toGrid) : E.Sub := E.mul 𝔹.ring (⨆ t, ⨆ s, E.row t s)

def Free.Grows (E : Free 𝔹.toGrid) (A : Set F) (k : ℕ) (r : ℝ) : Prop := ∀ S ≤ E.mul A E.hi, E.G S ⊥ ≠ ∞ → ∀ r' > r,
  ∀ᶠ n in atTop, E.G ((Finset.range n).sup fun j => S.map (E.φ (𝔹.ξ ^ j))) ((E.mul A E.hi).map (E.φ (𝔹.y ^ k))) ≤ .ofReal (r' * n * E.u)

variable (𝔹) in
structure Box : Type 1 extends Free 𝔹.toGrid where
  finite (k : ℕ) : G toFree.hi ((⨆ n, row (𝔹.reach * k) n) ⊔ toFree.hi.map (φ (𝔹.y ^ k))) = 0
  γ : Module.End R N
  m : ℕ
  monic : toFree.Monic γ m

namespace Box

variable (B : Box 𝔹) (A : Set F)

def lo (b : ℕ) (e : ℕ := 1) : B.Sub := B.hi.map (B.γ ^ e) ⊔ B.hi.map (B.φ (𝔹.y ^ b))

structure Lat (Z : B.Sub) : Prop where
  stable : B.mul 𝔹.ring Z ≤ Z
  le : Z ≤ B.hi
  lo : ∃ b e, B.lo b e ≤ Z

structure Tiled (δ : ℝ) (k T n : ℕ) (u : ℝ) {ι : Type} [Fintype ι] (Z Z' : ι → B.Sub) : Prop where
  pos : 0 < u
  lat (i) : B.Lat (Z i) ∧ B.Lat (Z' i) ∧ Z' i ≤ Z i
  depth (i) : (Z i).map (B.φ (𝔹.y ^ k)) ≤ Z' i
  cones : ∀ c ∈ 𝔹.ring, ∀ κ ≥ 0, 𝔹.CokernelLengthLECost T n c κ → ∑ i, cone B.G (B.φ c) (Z i) (Z' i) ≤ .ofReal ((κ + 1) * u)
  size : ∑ i, B.G (Z i) (Z' i) ≤ .ofReal (𝔹.reach * k * u)
  fills : ∑ i, B.G (B.mul A (Z i)) (Z i ⊔ B.mul A (Z' i)) ≤ .ofReal (δ * k * u)
  grows : B.Grows A k ((∑ i, B.G (B.mul A (Z i)) (B.mul A (Z' i))).toReal / u + 1)

end Box

def Grid.IsTame (Γ : Grid K F) (A : Set F) : Prop :=
  1 ∈ A ∧ ∀ e > (1 : ℝ≥0∞), ∃ c, ∀ (𝔸 : Space F) (Z), 𝔸.G (𝔸.mul A Z) ⊥ ≤ e * 𝔸.G (𝔸.mul (Γ.sec c c) Z) ⊥

structure IsGauge {I : Type*} (B : I → Box 𝔹) (A : Set F) (η : ℝ) (q : ∀ i, (B i).Sub → (B i).Sub → ℝ) : Prop where
  self {i Z} : (B i).Lat Z → q i Z Z = 0
  sub {i Z Z' Z''} : (B i).Lat Z → (B i).Lat Z' → (B i).Lat Z'' → Z' ≤ Z → Z'' ≤ Z' → q i Z Z'' ≤ q i Z Z' + q i Z' Z''
  onto : ∃ C : NNReal, ∀ ⦃i Y Y' Z Z' c⦄, (B i).Lat Y → (B i).Lat Y' → (B i).Lat Z → (B i).Lat Z' → (∀ a, Commute c ((B i).φ a)) →
    Y.map c ≤ Z → Y'.map c ≤ Z' → Z ≤ Y.map c ⊔ Z' →
      q i Y Y' - q i Z Z' ∈ Set.Icc 0 (C * ((B i).G.real ((B i).mul A Y) ((B i).mul A Y') - (B i).G.real ((B i).mul A Z) ((B i).mul A Z')))
  steady (s : ℕ) : ∃ δ > 0, ∃ C, ∀ᶠ k : ℕ in atTop, ∀ T ≥ 𝔹.reach * k, ∃ n, ∃ r ∈ Set.Icc 0 C, ∀ ⦃i u e⦄ ⦃ι : Type⦄ [Fintype ι] ⦃Z Z' : ι → _⦄,
    (B i).Tiled A δ k T n u Z Z' → n ≤ e * (B i).m → (∀ j, (B i).lo k e ≤ Z' j) → Fintype.card ι * (e * (B i).m * (B i).u) ≤ s * u →
      |∑ j, q i (Z j) (Z' j) - r * (k * u)| ≤ η * (k * u)

end FormsAsCovers.Summit.Far.Tiles
