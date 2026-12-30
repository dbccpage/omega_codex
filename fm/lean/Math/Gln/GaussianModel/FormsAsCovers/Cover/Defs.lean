import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Units

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter MeasureTheory Grand FormsAsCovers.Powers FormsAsCovers.Powers.Bands
open GaussianFoundations.Motives.GaloisCurveConstruction (Divisible)

section
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {ι κ : Type} [Finite ι] [Finite κ]

variable (L Z) in
abbrev Triple := (Z → ℝ) × (L.Place → ℝ) × (L.Place → ℝ)

def Triple.slice (D : Triple L Z) (y : c.Point) : L.Place → ℝ := y.graph D.1 + D.2.1

def Triple.flip (D : Triple L Z) : Triple L Z := (Z.adj D.1, D.2.2, D.2.1)

def Above (D : L.Place → ℝ) (A : L.Sub (ι ⊕ κ)) (ε : ℝ) : Prop :=
  Bdl A ∧ Integrable D ∧ ∃ J J', Divisible J ∧ Divisible J' ∧ (∫ v, max (D v - (J v - J' v)) 0) + twist J J' A ≤ ε

variable (c) in
inductive Formula : (ι : Type) → [Finite ι] → Type 1
  | left {ι : Type} [Finite ι] (X : L.Sub ι) : c.Alg X → Bdl X → Formula ι
  | right {ι : Type} [Finite ι] (X : L.Sub ι) : c.Alg X → Bdl X → Formula ι
  | inf {ι : Type} [Finite ι] : Formula ι → Formula ι → Formula ι
  | sup {ι : Type} [Finite ι] : Formula ι → Formula ι → Formula ι
  | map {ι κ : Type} [Finite ι] [Finite κ] : Mat ι κ → Formula ι → Formula κ
  | comap {ι κ : Type} [Finite ι] [Finite κ] : Mat ι κ → Formula κ → Formula ι
  | perm {ι : Type} [Finite ι] : Equiv.Perm Site → Formula ι → Formula ι
  | relComp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] : Formula (κ ⊕ μ) → Formula (ι ⊕ κ) → Formula (ι ⊕ μ)

namespace Formula

@[simp] def eval {Ω : Lin} [Tensor Ω] (a b : ∀ {ι : Type} [Finite ι], L.Sub ι → Ω.Sub ι) : ∀ {ι : Type} [Finite ι], Formula c ι → Ω.Sub ι
  | _, _, left X _ _ => a X
  | _, _, right X _ _ => b X
  | _, _, inf f g => eval a b f ⊓ eval a b g
  | _, _, sup f g => eval a b f ⊔ eval a b g
  | _, _, @map _ _ _ _ _ _ _ _ _ _ m f => (eval a b f).map m
  | _, _, @comap _ _ _ _ _ _ _ _ _ _ m f => (eval a b f).comap m
  | _, _, perm g f => GaussianFoundations.perm g (eval a b f)
  | _, _, @relComp _ _ _ _ _ _ _ _ _ _ _ _ f g => (eval a b f).relComp (eval a b g)

variable (f : Formula c ι)

abbrev first (y : c.Point) : L.Sub ι := f.eval id (y ·)

abbrev second (y : c.Point) : L.Sub ι := f.eval (y ·) id

def Has (f : Formula c (Unit ⊕ Unit)) (D : Triple L Z) (ε : ℝ) : Prop :=
  ∀ᶠ y in c.generic, NearIso (f.first y) ε ∧ HasDiv (D.slice y) (f.first y) ε ∧ HasDiv (D.flip.slice y) (f.second y) ε

def Over (f : Formula c (Unit ⊕ Unit)) (D : Triple L Z) (ε : ℝ) : Prop := ∀ᶠ y in c.generic,
  (1 - ε ≤ rk (f.first y) ∧ rk ((f.first y).comap .inr) ≤ ε) ∧ Above (D.slice y) (f.first y) ε ∧ Above (D.flip.slice y) (f.second y) ε

end Formula

def relAdd {Ω : Lin} (A B : Ω.Sub (ι ⊕ κ)) : Ω.Sub (ι ⊕ κ) :=
  (A.comap (.pull (Sum.map id .inl)) ⊓ B.comap (.pull (Sum.map id .inr)) : Ω.Sub (ι ⊕ κ ⊕ κ)).map
    (.pair .fst (.pull (.inr ∘ .inl) + .pull (.inr ∘ .inr)))

variable (c) in
def Member (X : L.Place → ℝ) (D D₁ D₂ : Triple L Z) (δ : ℝ) : Prop := ∃ a : ℕ, ∀ ε > 0, ∃ f f₁ f₂ : Formula c (Unit ⊕ Unit),
  f.Has D δ ∧ f₁.Over (D₁ + a • (0, X ⊓ 0, X ⊓ 0)) ε ∧ f₂.Over (D₂ + a • (0, X ⊓ 0, X ⊓ 0)) ε ∧
    ∀ᶠ y in c.generic, exc (f.first y) (relAdd (f₁.first y) (f₂.first y)) ≤ δ

variable (c) in
structure Orders {P : Type*} (l : Filter P) (𝔼 : Submodule ℝ (Triple L Z)) (o : Triple L Z →ₗ[ℝ] P → ℝ) : Prop where
  nonneg {D X Y} : D ∈ 𝔼 → (0, X, 0) ∈ 𝔼 → (0, 0, Y) ∈ 𝔼 → 0 ≤ D.1 → X ⊓ 0 ≤ᵐ[volume] D.2.1 → Y ⊓ 0 ≤ᵐ[volume] D.2.2 →
    ∀ᶠ p in l, min (o (0, X, 0) p) 0 + min (o (0, 0, Y) p) 0 ≤ o D p
  member {X} {D D₁ D₂ : ℕ → Triple L Z} : (0, X, 0) ∈ 𝔼 → (0, 0, X) ∈ 𝔼 → (∀ k, D k ∈ 𝔼 ∧ D₁ k ∈ 𝔼 ∧ D₂ k ∈ 𝔼) →
    (∀ δ > 0, ∃ k, Member c X (D k) (D₁ k) (D₂ k) δ) →
      ∀ᶠ p in l, 0 ≤ o (0, X, 0) p → 0 ≤ o (0, 0, X) p → ∀ ε > 0, ∃ k, min (o (D₁ k) p) (o (D₂ k) p) ≤ o (D k) p + ε

end

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {ι : Type} [Finite ι]

local notation "𝔽" => CoverField.of N

abbrev Formula.copy (f : Formula R.curve ι) (p : Copy L' L) : (𝔽).Sq.Sub ι := f.eval (fun X => (𝔽).leg₁ (back N p X)) fun X => (𝔽).leg₂ (back N p X)

theorem Formula.tied (f : Formula R.curve ι) : ∃ s, Tied R f.first f.copy s ∧ Tied R f.second (fun p => (𝔽).swap (f.copy p)) s := by
  suffices ∃ s, Tied R f.first f.copy s ∧ Tied R f.second (fun p => f.eval (fun X => (𝔽).leg₂ (back N p X)) fun X => (𝔽).leg₁ (back N p X)) s by
    refine this.imp fun s h => ⟨h.1, h.2.congr (.of_forall fun _ => rfl) (.of_forall fun p => ?_) le_rfl⟩
    clear * -
    induction f <;> simp_all [copy]
  induction f with
  | left X a b => exact ⟨_, .left a b, (Tied.right a).mono (ht_nonneg b)⟩
  | right X a b => exact ⟨_, (Tied.right a).mono (ht_nonneg b), .left a b⟩
  | inf _ _ h k => exact let ⟨_, h⟩ := h; let ⟨_, k⟩ := k; ⟨_, h.1.inf k.1, h.2.inf k.2⟩
  | sup _ _ h k => exact let ⟨_, h⟩ := h; let ⟨_, k⟩ := k; ⟨_, h.1.sup k.1, h.2.sup k.2⟩
  | map m _ h => exact h.imp fun _ h => ⟨h.1.map m, h.2.map m⟩
  | comap m _ h => exact h.imp fun _ h => ⟨h.1.comap m, h.2.comap m⟩
  | perm g _ h => exact h.imp fun _ h => ⟨h.1.perm g, h.2.perm g⟩
  | relComp _ _ h k => exact let ⟨_, h⟩ := h; let ⟨_, k⟩ := k; ⟨_, h.1.relComp k.1, h.2.relComp k.2⟩

variable (R) in
def AreEquations (D : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z) (u : Copy L' L → (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass (𝔽).Sq) : Prop :=
  ∃ e : ℕ → Formula R.curve (Unit ⊕ Unit), ∀ χ (i : ℕ), ∃ j, (e j).Has (D χ) (1 / (i + 1)) ∧ ∀ p, Completes (u p χ i) ((e j).copy p)

end FormsAsCovers.Cover
