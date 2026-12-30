import Gln.GaussianModel.Ramanujan.Stability.Mass
import Gln.GaussianModel.Ramanujan.Descent.Cone

noncomputable section
namespace FormsAsCovers.Bound.Layers
open CategoryTheory Limits Real Set Filter Topology RamanujanBound
open RamanujanBound.Descent (cone)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (σ : Stability D) {F G : D ⥤ D} {d e : ℝ}

structure Near (F : D ⥤ D) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  tri {A B C : D} {f : A ⟶ B} {g : B ⟶ C} : IsTri f g → IsTri (F.map f) (F.map g)
  turns : σ.Turns σ.toSlicing F.obj d
  le (E) : σ.mass (F.obj E) ≤ exp d * σ.mass E
  ge (E) : σ.mass E ≤ exp d * σ.mass (F.obj E)

theorem Near.id : Near σ (𝟭 D) 0 := ⟨le_rfl, fun t => t, .refl _, by simp, by simp⟩

variable {σ} in
theorem Near.comp (h : Near σ F d) (k : Near σ G e) : Near σ (G ⋙ F) (d + e) where
  nonneg := add_nonneg h.nonneg k.nonneg
  tri t := h.tri (k.tri t)
  turns := (k.turns.comp h.turns).mono
  le E := by rw [exp_add, mul_assoc]; exact (h.le _).trans (by gcongr; exact k.le E)
  ge E := by rw [add_comm, exp_add, mul_assoc]; exact (k.ge _).trans (by gcongr; exact h.ge _)

structure Section where
  (src tgt : D ⥤ D)
  hom : src ⟶ tgt
  deg : ℝ
  near_src : Near σ src 0
  near_tgt : Near σ tgt deg

instance : One (Section σ) := ⟨_, _, 𝟙 _, 0, .id σ, .id σ⟩

instance : Mul (Section σ) := ⟨fun g h => ⟨h.src ⋙ g.src, h.tgt ⋙ g.tgt, h.hom ◫ g.hom, g.deg + h.deg,
  by simpa using g.near_src.comp h.near_src, g.near_tgt.comp h.near_tgt⟩⟩

def Tight (A E B : D) : Prop := IsExt A E B ∧ ∃ θ, σ.below (θ + π / 2) A ∧ σ.above θ B

def Ker (θ : ℝ) {A B : D} (f : A ⟶ B) : D := (σ.lo θ (cone f))⟦(-1 : ℤ)⟧

def Graded (E : D) (k : ℕ) (L : ℕ → D) : Prop := ∃ X : ℕ → D, X 0 = E ∧ IsZero (X k) ∧ ∀ j < k, IsExt (L j) (X j) (X (j + 1))

structure Equation where
  up : ℝ → D ⥤ D
  y (u : ℝ) (E : D) : E ⟶ (up u).obj E
  comm (u) {A B : D} (f : A ⟶ B) : f ≫ y u B = y u A ≫ (up u).map f
  near {u} : u ∈ Icc 0 1 → Near σ (up u) u
  charge {u} : u ∈ Icc 0 1 → ∀ E, ‖σ.Z ((up u).obj E) - σ.Z E‖ ≤ u * σ.mass E
  zero {E} : y 0 E = 0 → IsZero E
  add {u v} : 0 ≤ u → 0 ≤ v → ∀ {E}, y (u + v) E = 0 ↔ y u E ≫ y v _ = 0

structure Band extends Equation σ where
  inj : Set (Section σ)
  one_mem : 1 ∈ inj
  mul_mem {g h} : g ∈ inj → h ∈ inj → g * h ∈ inj
  support : D → Prop
  hereditary {A E B} : Tight σ A E B → support E → support A ∧ support B
  cone_src {g h} : g ∈ inj → h ∈ inj → ∀ E, σ.mass (cone (g.hom.app (h.src.obj E))) = σ.mass (cone (g.hom.app E))
  mass_src {g h} : g ∈ inj → h ∈ inj → ∀ E, σ.mass (g.tgt.obj (h.src.obj E)) = σ.mass (g.tgt.obj E)
  kills_src {g u E} : g ∈ inj → 0 ≤ u → y u E = 0 → y u (g.src.obj E) = 0
  support_src {g E} : g ∈ inj → support E → support (g.src.obj E)

namespace Band
variable {σ} (B : Band σ)

structure IsSheafOfDepth (u : ℝ) (E : D) : Prop where
  nonneg : 0 ≤ u
  kills : B.y u E = 0
  support : B.support E

def Survives (t : D → ℝ) (Δ : ℝ) : Prop := ∀ ⦃E k L⦄ ⦃u θ : ℝ⦄, Graded E k L → B.support E → k * u ≤ 1 →
  (∀ j < k, B.IsSheafOfDepth u (L j) ∧ σ.Between θ (θ + π / 2) (L j)) → |t E - ∑ j ∈ .range k, t (L j)| ≤ Δ * ∑ j ∈ .range k, σ.mass (L j)

end Band
end

variable {ι : Type*} {D : ι → Type*} [∀ i, Category (D i)] [∀ i, Preadditive (D i)] [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)] {σ : ∀ i, Stability (D i)} (B : ∀ i, Band (σ i))
  (l : Filter ι) (ρ : ι → ℝ) (T : (∀ i, D i) → Prop) (t : ∀ i, D i → ℝ) (A : ℝ)

structure IsClass : Prop where
  sub {X Y Z : ∀ i, D i} : (∀ i, IsExt (X i) (Y i) (Z i)) → T Y → T Z → T X
  quot {X Y Z : ∀ i, D i} : (∀ i, IsExt (X i) (Y i) (Z i)) → T X → T Y → T Z
  cut (θ : ι → ℝ) {X} : T X → T fun i => (σ i).lo (θ i) (X i)
  up {u X} : u ∈ Icc 0 1 → T X → T fun i => ((B i).up u).obj (X i)
  twist {g : ∀ i, Section (σ i)} {X} : (∀ i, g i ∈ (B i).inj ∧ (g i).deg ≤ 1) → T X →
    T (fun i => (g i).src.obj (X i)) ∧ T fun i => (g i).tgt.obj (X i)
  thick {X} : T X → Tendsto (fun i => (σ i).mass (cone ((B i).y (ρ i) (X i)))) l (𝓝 0)

def BoundsShort : Prop := ∀ ⦃E : ∀ i, D i⦄ ⦃g : ∀ i, Section (σ i)⦄ (θ : ι → ℝ), (∀ i, g i ∈ (B i).inj ∧ (g i).deg ≤ 1) →
  let K := fun i => Ker (σ i) (θ i) ((g i).hom.app (E i))
  T E → T K → (∀ i, (B i).IsSheafOfDepth 1 (E i) ∧ (B i).IsSheafOfDepth 1 (K i)) → ∀ ε > 0, ∀ᶠ i in l, |t i (K i)| ≤ A * (σ i).mass (K i) + ε

def BoundsGeneric : Prop := ∃ δ > (0 : ℝ), ∃ᶠ c : ℕ in atTop, ∃ η > (0 : ℝ), ∃ d : ℕ, ∀ᶠ i in l, ∀ ⦃L θ⦄, (B i).IsSheafOfDepth (c * ρ i) L →
  (σ i).Between θ (θ + π / 2) L → (σ i).mass (cone ((B i).y (ρ i) L)) ≤ δ * (σ i).mass L →
  (∀ g ∈ (B i).inj, g.deg ≤ d * ρ i → (σ i).mass (cone (g.hom.app L)) ≤ η * (σ i).mass L) → |t i L| ≤ A * (σ i).mass L

end FormsAsCovers.Bound.Layers
