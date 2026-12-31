import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds
import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.RegularObjects
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits Set RamanujanBound RamanujanBound.Descent FormsAsCovers.Shear.Good
open FormsAsCovers.Labels (Twists)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {M M' : Type*} [Category M] [Abelian M] [SemiLength M] [Category M'] [Abelian M'] [SemiLength M'] {ι : Type*}

structure IsWild (t : M → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  super {X Y Z : M} : Short X Y Z → t X + t Z ≤ t Y
  sum (X Y : M) : t (X ⊞ Y) = t X + t Y
  near {X Y : M} (f : X ⟶ Y) : |t X - t Y| ≤ L * isoError f

structure IsScalars {R : Type*} [Ring R] (ξ : R) (S : Set R) : Prop where
  unit : IsUnit ξ
  one : 1 ∈ S
  comm : ∀ f ∈ S, Commute ξ f
  koszul : ∀ f ∈ S, ∀ g ∈ S, ∃ a ∈ S, ∃ b ∈ S, f * g = a + b * ξ

def Separated {R : Type*} [Ring R] (n : ℕ) (Λ : Bool → R) : Prop :=
  ∃ (N : ℤ) (k : ℕ → ℤ), N ≠ 0 ∧ ∀ s, ∑ j ∈ .range (n + 1), k j • Λ s ^ j = cond s (N : R) 0

structure Roof (σ : Stability D) {F : D} (ξ : End F) (S : Set (End F)) (η : ℝ) where
  n : ℕ
  Λ : Bool → End F
  separated : Separated n Λ
  comm (s) : Commute (Λ s) ξ
  (O O' : D)
  u : Bool → (O ⟶ F)
  v : Bool → (O' ⟶ F)
  u_le : σ.mass (cone (u true)) ≤ η
  v_le (s) : σ.mass (cone (v s)) ≤ η
  maps : ∀ f ∈ S, ∀ i ≤ 1, ∀ j ≤ n, ∃ b, ∀ s, b ≫ u s = v s ≫ ((Λ s * ξ) ^ j * f * ξ ^ i : End F)

def IsPart {X G : M} (a : ι → (X ⟶ X)) (b : ι → (G ⟶ G)) : Prop :=
  ∃ (N : M) (q : X ⟶ N) (j : G ⟶ N), Epi q ∧ Mono j ∧ ∀ i, ∃ c, q ≫ c = a i ≫ q ∧ j ≫ c = b i ≫ j

structure Chain {G : M} (b : ι → (G ⟶ G)) (ξ : ι) (S : Set ι) (θ : ℝ) (V : M) where
  n : ℕ
  (Y layer : ℕ → M)
  j (l) : Y l ⟶ G
  (x y : ∀ l, Y (l + 1) ⟶ Y l)
  p (l) : Y l ⟶ layer l
  mono (l) : Mono (j l)
  x_j (l) : x l ≫ j l = j (l + 1)
  y_j (l) : y l ≫ j l = j (l + 1) ≫ b ξ
  exact (l) : ∃ w, (ShortComplex.mk (x l) (p l) w).ShortExact
  iso : V ≅ sumTo layer n
  last : len (Y n) ≤ θ
  spans : ∑ l ∈ .range n, (len (layer l) - RamanujanBound.rank (y l ≫ p l)) ≤ θ
  scalars (T : Finset ι) : ↑T ⊆ S → ∃ (X : ℕ → M) (k : ∀ l, X l ⟶ Y (l + 1)), ∑ l ∈ .range n, (len (Y (l + 1)) - RamanujanBound.rank (k l)) ≤ θ ∧
    ∀ l, ∀ f ∈ T, ∃ g, g ≫ j l = k l ≫ j (l + 1) ≫ b f

variable (K : D ⥤ M) (Φ : M ⥤ M') (F : D)

def IsFibre (ξ : End F) (S : Set (End F)) (θ : ℝ) (V : M) : Prop :=
  ∃ (G : M) (b : End F → (G ⟶ G)), IsPart (fun f : End F => K.map (biprod.map f f)) b ∧ Nonempty (Chain b ξ S θ V)

def HasShare (ρ : M' → ℝ) {Z : M'} (z : Z ⟶ Φ.obj (K.obj F)) (μ : ℝ) : Prop :=
  ∀ ⦃G⦄ (q : K.obj F ⟶ G), Epi q → (∀ f : F ⟶ F, ∃ c, q ≫ c = K.map f ≫ q) → ρ (image (z ≫ Φ.map q)) = μ * ρ (Φ.obj G)

variable {σ : Stability D} {J : Type} [Fintype J] {β : ℝ} {size : ℝ → ℕ} (W : Twists σ J β size) (t : D → ℝ) (r g t' : M' → ℝ)

structure Setting [IsTriangulated D] (L : ℝ) : Prop where
  complete : Shear.IsComplete σ
  len_K (X) : len (K.obj X) = ∑ a, σ.rk 0 ((W.T a).obj X)
  len_Φ (X) : len (Φ.obj X) = len X
  r_add : IsAdditive r
  g_add : IsAdditive g
  r_le (X) : |r X| ≤ len X
  g_le (X) : |g X| ≤ len X
  test : Shear.IsTest σ t L
  wild : IsWild t' L
  regular {X} : W.Regular X →
    r (Φ.obj (K.obj X)) = Shear.rank σ X ∧ g (Φ.obj (K.obj X)) = Shear.rank σ ((W.T W.last).obj X) ∧ t' (Φ.obj (K.obj X)) = t X

def HasPieces (fibre : ℝ → M → Prop) : Prop := ∀ α > 0, ∀ ε₀ > 0, ∃ ε ∈ Ioc (0 : ℝ) ε₀, ∃ θ > 0, ∀ l ∈ Icc (1 / 4 : ℝ) 4, ∀ V, ∀ m > 0,
  W.Regular V → len (K.obj V) ≤ m → (∀ A B, IsExt A V B → Shear.InHeart σ A → Shear.InHeart σ B → 0 ≤ W.tilt l A + ε * t A) →
    W.tilt l V + ε * t V ≤ θ * m → fibre (θ * m) (K.obj V) → Floor (fun X => g X - l * r X + ε * t' X) (α * ε * m) (Φ.obj (K.obj V))

end FormsAsCovers.GenericFibreTheory
