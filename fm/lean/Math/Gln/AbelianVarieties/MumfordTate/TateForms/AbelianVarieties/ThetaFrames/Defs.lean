import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g n : ℕ}

def top (O : Mat ℂ (g + g)) : Matrix (Fin g) (Fin (g + g)) ℂ := O.submatrix (Fin.castAdd g) id
def bot (O : Mat ℂ (g + g)) : Matrix (Fin g) (Fin (g + g)) ℂ := O.submatrix (Fin.natAdd g) id
def blk {S : Type} (A B C D : Mat S g) : Mat S (g + g) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D)
def Leg (O : Mat ℂ (g + g)) : Prop := Oᵀ * StandardAlternatingMatrix₂ ℂ g * O = (2 * Real.pi * I : ℂ) • StandardAlternatingMatrix₂ ℂ g
def Frame (Z : Mat ℂ g) (O : Mat ℂ (g + g)) : Prop := Leg O ∧ ∃ A : Mat ℂ g, top O = A * NormalizedPeriodMatrix Z
noncomputable def O₀ (Z : Mat ℂ g) : Mat ℂ (g + g) := blk Z 1 ((-(2 * Real.pi * I) : ℂ) • 1) 0
noncomputable def tx (O : Mat ℂ (g + g)) (x : Fin (g + g) → ℝ) (f : (Fin g → ℂ) → ℂ)
    (b : Fin g → ℂ) : ℂ :=
  exp (-((bot O *ᵥ rc x) ⬝ᵥ ((1 / 2 : ℂ) • top O *ᵥ rc x + b))) * f (top O *ᵥ rc x + b)
noncomputable def hth (Z : Mat ℂ g) (y : Fin (g + g) → ℝ) (v : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, exp (Real.pi * I * ((zc l + rc (fs y)) ⬝ᵥ Z *ᵥ (zc l + rc (fs y))
    + ((2 : ℂ) • zc l + rc (fs y)) ⬝ᵥ rc (sn y) + 2 * ((zc l + rc (fs y)) ⬝ᵥ v)))
def Jet2 (f : (Fin g → ℂ) → ℂ) : Prop := IsAlgebraic ℚ (f 0) ∧
  ∀ i, IsAlgebraic ℚ (pd i f 0) ∧ ∀ j, IsAlgebraic ℚ (pd j (pd i f) 0)
def GoodFn (Z : Mat ℂ g) (O : Mat ℂ (g + g)) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Frame Z O ∧ Differentiable ℂ f ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ x, tx O x f 0 = c * thetaConstantWithChar Z x) ∧
    ∀ (N : ℕ) m, N ≠ 0 → Jet2 (tx O (rr N m) f)
def Good (Z : Mat ℂ g) (O : Mat ℂ (g + g)) : Prop := ∃ f, GoodFn Z O f
def HasAlgebraicEntries {a b : Type} (M : Matrix a b ℂ) : Prop := ∀ i j, IsAlgebraic ℚ (M i j)
def FixQ (σ : ℂ ≃+* ℂ) : Prop := ∀ x, IsAlgebraic ℚ x → σ x = x
noncomputable def gs (O : Mat ℂ n) (σ : ℂ ≃+* ℂ) : Mat ℂ n := O⁻¹ * O.map σ
def qc (T : Matrix (Fin g) (Fin n) ℚ) : Matrix (Fin g) (Fin n) ℂ := T.map (↑)

section
variable {J : Type} [Fintype J] [DecidableEq J]
noncomputable def frameCoordinates₂ (O : Mat ℂ n) (j : ℕ) (w : Ten ℚ J n) (I : J → Fin n) : ℂ :=
  (Real.pi : ℂ) ^ j * ev (fun i => (w i : ℂ)) O⁻¹ I
def IsRationalInFrame (O : Mat ℂ n) (j : ℕ) (w : Ten ℚ J n) : Prop := ∀ I, IsAlgebraic ℚ (frameCoordinates₂ O j w I)
def Kill (ξ : Mat ℝ n) (w : Ten ℚ J n) : Prop := der ξ (fun i => (w i : ℝ)) = 0
end

noncomputable def ThetaFrameMatrixD (f : Option (Fin g) → (Fin g → ℂ) → ℂ) : Mat ℂ g :=
  of fun j i => (f none 0 * pd i (f (some j)) 0 - f (some j) 0 * pd i (f none) 0) / f none 0 ^ 2
noncomputable def ThetaFrameMatrixQ (f : (Fin g → ℂ) → ℂ) : Mat ℂ g :=
  of fun j i => (f 0 * pd j (pd i f) 0 - pd j f 0 * pd i f 0) / f 0 ^ 2
noncomputable def nf (O : Mat ℂ (g + g)) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) : Mat ℂ (g + g) :=
  blk (ThetaFrameMatrixD f) 0 (-((ThetaFrameMatrixD f)⁻¹ᵀ * ThetaFrameMatrixQ (f none))) (ThetaFrameMatrixD f)⁻¹ᵀ * O
def Serve (f : Option (Fin g) → (Fin g → ℂ) → ℂ) : Prop :=
  (∀ j, Differentiable ℂ (f j)) ∧ f none 0 ≠ 0 ∧ (ThetaFrameMatrixD f).det ≠ 0

def IsThetaOfSquareDegree (O : Mat ℂ (g + g)) (r M : ℕ) (G : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ (l : Fin (g + g) → ℤ) v, G (v + top O *ᵥ zc (M • l)) = exp ((r : ℂ) ^ 2 *
    ((bot O *ᵥ zc (M • l)) ⬝ᵥ (v + (1 / 2 : ℂ) • top O *ᵥ zc (M • l)))) * G v
def Quot (O : Mat ℂ (g + g)) (U : Set (Fin g → ℂ)) (φ : (Fin g → ℂ) → ℂ) : Prop :=
  (∃ r M G s, r ≠ 0 ∧ M ≠ 0 ∧ IsThetaOfSquareDegree O r M G ∧ IsThetaOfSquareDegree O r M s ∧ s ≠ 0 ∧ ∀ v ∈ U, s v * φ v = G v) ∧
    ∀ (N : ℕ) m, N ≠ 0 → top O *ᵥ rq N m ∈ U → IsAlgebraic ℚ (φ (top O *ᵥ rq N m))

structure Facts2 (g : ℕ) : Prop extends Facts g where
  serve : ∀ Z : Mat ℂ g, Sieg Z → ∃ y : Option (Fin g) → CharacteristicVector₂ (g + g), Serve fun j => hth Z (ch (y j))
  span : ∀ (Z : Mat ℂ g) F (M : ℕ), Sieg Z → Even M → M ≠ 0 → IsSec Z F →
    (∀ l, tr (zr (M • l)) F = F) → ∃ (s : Finset (Fin (g + g) → ℤ)) (c : (Fin (g + g) → ℤ) → ℂ),
      F = ∑ m ∈ s, c m • tr (rr M m) (thetaConstantWithChar Z)

def Transport : Prop := ∀ (g j : ℕ) (W : Submodule ℚ (Ten ℚ (Fin (2 * j)) (g + g)))
  (k k' : Mat ℝ (g + g)) (O O' : Mat ℂ (g + g)), 0 < g → IsSymplecticMatrix k → IsSymplecticMatrix k' →
  Good (per (cx k)) O → Good (per (cx k')) O' → (∀ w ∈ W, Kill (FrameComplexStructure₅ k) w ∧ Kill (FrameComplexStructure₅ k') w) →
  (∀ w ∈ W, IsRationalInFrame O j w) → ∀ w ∈ W, IsRationalInFrame O' j w

end MumfordTateTateForms.AH
