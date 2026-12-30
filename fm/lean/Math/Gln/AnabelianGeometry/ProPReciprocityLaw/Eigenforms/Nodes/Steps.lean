import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Filter Topology AnabelianReciprocityLaw

variable {p : ℕ} [Fact p.Prime]

section groups
variable {P : Type} [Group P] [TopologicalSpace P]

def IsCocycle (t : Character p P) (c : P → ℂ_[p]) : Prop :=
  Continuous c ∧ ∀ x y, c (x * y) = c x + algebraMap (PadicAlgCl p) ℂ_[p] (t x) * c y

def AreFoxDerivatives {n : ℕ} (x : Fin n → P) (t : Character p P) (c : Fin n → P → ℂ_[p]) : Prop :=
  ∀ k, IsCocycle t (c k) ∧ c k ∘ x = Pi.single k 1

def magnusMatrix {k : Type} {r : ℕ} (x : Fin (r + 1) → P) (c : Fin (r + 1) → P → k) (κ : MulAut P) :
    Matrix (Fin r) (Fin r) k :=
  .of fun i j => c j.succ (κ (x 0 * x i.succ * (x 0)⁻¹ * (x i.succ)⁻¹))

variable (p) in
structure CommutatorsSpan {r : ℕ} (x : Fin (r + 1) → P) (T : Subgroup (MulAut P)) : Prop where
  dense : Dense (Subgroup.closure (Set.range x) : Set P)
  derivatives : ∀ t : Character p P, IsOpen (t.ker : Set P) → ∃ c, AreFoxDerivatives x t c
  torelli : ∀ κ ∈ T, ∀ t : Character p P, IsOpen (t.ker : Set P) → ∀ y, t (κ y) = t y
  span : ∃ (t : Character p P) (c : Fin (r + 1) → P → ℂ_[p]), IsOpen (t.ker : Set P) ∧ t (x 0) ≠ 1 ∧
    AreFoxDerivatives x t c ∧ Submodule.span ℂ_[p] (magnusMatrix x c '' (⁅T, T⁆ : Subgroup (MulAut P))) = ⊤

variable (p) in
structure IsDecomposition (V : Subgroup P) {n : ℕ} (A : Fin n → Subgroup P) : Prop where
  le : ∀ i, A i ≤ V
  extend : ∀ i (s : Character p (A i)), IsOpen (s.ker : Set (A i)) →
    ∃ t : Character p V, IsOpen (t.ker : Set V) ∧ t.comp (Subgroup.inclusion (le i)) = s
  mayerVietoris : ∀ᶠ t in generic p V, ∀ h : ∀ i, cohomology (t.comp (Subgroup.inclusion (le i))),
    ∃! f : cohomology t, ∀ i, f.1 ∘ Subgroup.inclusion (le i) = (h i).1

def CycleHasWeight (t : Character p P) {n : ℕ} (a : Fin n → ℂ_[p]) (y : Fin n → P) (w : ℕ)
    (σ : Gal(PadicAlgCl p/ℚ_[p])) (κ : MulAut P) : Prop :=
  ∀ s : ℂ_[p] →+* ℂ_[p], Continuous s → (∀ z : PadicAlgCl p, s z = σ z) → ∀ c, IsCocycle t c →
    ∑ i, s (a i) * c (κ (y i)) =
      algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) ^ w *
        ∑ i, a i * c (y i)

end groups

section extensions
variable {K : Type} [Field K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p) (A : Subgroup X.Δ)

def ActsBy (e : X.E) (σ : Gal(PadicAlgCl p/ℚ_[p])) (κ : MulAut A) : Prop :=
  (∀ z, ι (X.proj e z) = σ (ι z)) ∧ ∀ y, (κ y).1.1 = e * y.1.1 * e⁻¹

def HasLifts (R : Gal(PadicAlgCl p/ℚ_[p]) → MulAut A → Prop) : Prop :=
  ∀ U ∈ 𝓝 (1 : X.E), ∀ᶠ σ in 𝓝 1, ∃ e ∈ U, ∃ κ, ActsBy X ι A e σ κ ∧ R σ κ

structure IsPiece : Prop where
  isClosed : IsClosed (A : Set X.Δ)
  lifts : HasLifts X ι A fun _ _ => True
  irreducible : ∃ (r : ℕ) (x : Fin (r + 1) → A) (T : Subgroup (MulAut A)), 2 ≤ r ∧ CommutatorsSpan p x T ∧
    ∀ κ ∈ T, ∃ e σ, ActsBy X ι A e σ κ
  weights : ∀ t : Character p A, IsOpen (t.ker : Set A) → t ≠ 1 → ∀ w ≤ 1,
    ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (y : Fin n → A), (∀ i, t (y i) = 1) ∧
      (∃ c, IsCocycle t c ∧ ∑ i, a i * c (y i) ≠ 0) ∧ HasLifts X ι A (CycleHasWeight t a y w)

end extensions

variable (p) in
def NodeGivesPieces : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p),
    IsWeil p g X → HasNode X ι → ∃ᶠ V : OpenNormalSubgroup X.Δ in atBot,
      ∃ (n : ℕ) (A : Fin (n + 2) → Subgroup X.Δ), IsDecomposition p V.toSubgroup A ∧ ∀ i, IsPiece X ι (A i)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
