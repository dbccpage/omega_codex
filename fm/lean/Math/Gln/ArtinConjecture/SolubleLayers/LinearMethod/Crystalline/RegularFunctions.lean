import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Algebra.ErrorRegularity
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Crys
open Chars
variable {X J G C V W R M : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedAddCommGroup V] [NormedSpace C V]
  [NormedAddCommGroup W] [NormedSpace C W] [NormedCommRing R] [AddCommGroup M] [Module R M] {χ₀ : Chars G C}

inductive IsForm (O : (X → R) → Prop) (x : J → M →ₗ[R] R) : (X → M →ₗ[R] R) → Prop
  | zero : IsForm O x fun _ => 0
  | coord {a} (h : O a) (j : J) : IsForm O x fun χ => a χ • x j
  | add {α β} : IsForm O x α → IsForm O x β → IsForm O x fun χ => α χ + β χ

theorem IsForm.sum {O : (X → R) → Prop} {x : J → M →ₗ[R] R} {ι : Type} (s : Finset ι) {α : ι → X → M →ₗ[R] R}
    (h : ∀ i ∈ s, IsForm O x (α i)) : IsForm O x fun χ => ∑ i ∈ s, α i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction α _ (fun _ _ => .add) .zero h

variable [NormedAlgebra C R]

variable (χ₀) in
structure BallNeighbourhood where
  r : ℝ
  pos : 0 < r
  lt : r < 1
  mem : χ₀ ∈ ball C .univ r
  aff : Affinoid (ball C (.univ : Set G) r)
  rat : ∃ ϖ : C, ‖ϖ‖ = r

namespace BallNeighbourhood
variable (P : BallNeighbourhood χ₀)

abbrev U : Set (Chars G C) := ball C .univ P.r

def ballZariskiNhds : Filter (Chars G C) where
  sets := {s | ∃ h : Chars G C → C, Approx P.U h ∧ h χ₀ ≠ 0 ∧ ∀ χ ∈ P.U, h χ ≠ 0 → χ ∈ s}
  univ_sets := ⟨_, .const 1, by simp⟩
  sets_of_superset := fun ⟨h, a, b, c⟩ k => ⟨h, a, b, fun χ x y => k (c χ x y)⟩
  inter_sets := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul P.aff a', mul_ne_zero b b', fun χ x y =>
    ⟨c χ x (left_ne_zero_of_mul y), c' χ x (right_ne_zero_of_mul y)⟩⟩

def Reg (f : Chars G C → V) : Prop :=
  ∃ h : Chars G C → C, Approx P.U h ∧ h χ₀ ≠ 0 ∧ Approx P.U fun χ => h χ • f χ

def RegOn (Y : Set (Chars G C)) (f : Chars G C → V) : Prop := ∃ g, P.Reg g ∧ ∀ᶠ χ in P.ballZariskiNhds, χ ∈ Y → f χ = g χ

structure Sec (Z : Chars G C → Submodule R (J → R)) (w : Chars G C → J → R) : Prop where
  reg : ∀ j, P.Reg (w · j)
  mem : ∀ᶠ χ in P.ballZariskiNhds, w χ ∈ Z χ

abbrev Form (α : Chars G C → (J → R) →ₗ[R] R) : Prop := IsForm P.Reg (fun j : J => LinearMap.proj j) α

variable {P} {f g : Chars G C → V}

theorem self {Q : Chars G C → Prop} (h : ∀ᶠ χ in P.ballZariskiNhds, Q χ) : Q χ₀ := let ⟨_, _, b, c⟩ := h; c _ P.mem b

namespace Reg
theorem of_approx (h : Approx P.U f) : P.Reg f := ⟨_, .const 1, one_ne_zero, by simpa⟩
theorem of_hol (h : Hol f) : P.Reg f := of_approx (h _ P.aff)
theorem const (v : V) : P.Reg fun _ => v := of_approx (.const v)
theorem congr (h : P.Reg f) (e : ∀ᶠ χ in P.ballZariskiNhds, f χ = g χ) : P.Reg g := by
  obtain ⟨⟨h, a, b, c⟩, h', a', b', c'⟩ := And.intro h e
  refine ⟨_, a'.mul P.aff a, mul_ne_zero b' b, (a'.smul P.aff c).congr fun χ k => ?_⟩
  by_cases z : h' χ = 0
  · simp [z]
  · rw [mul_smul, show f χ = g χ from c' χ k z]
theorem add (h : P.Reg f) (k : P.Reg g) : P.Reg fun χ => f χ + g χ := by
  obtain ⟨⟨h, a, b, c⟩, h', a', b', c'⟩ := And.intro h k
  exact ⟨_, a'.mul P.aff a, mul_ne_zero b' b, ((a'.smul P.aff c).add (a.smul P.aff c')).congr fun χ _ => by module⟩
theorem bilin {V' : Type} [NormedAddCommGroup V'] [NormedSpace C V'] (β : V' →ₗ[C] V →ₗ[C] W)
    (hβ : ∀ a b, ‖β a b‖ ≤ ‖a‖ * ‖b‖) {f : Chars G C → V'} (h : P.Reg f) (k : P.Reg g) : P.Reg fun χ => β (f χ) (g χ) := by
  obtain ⟨⟨h, a, b, c⟩, h', a', b', c'⟩ := And.intro h k
  exact ⟨_, a'.mul P.aff a, mul_ne_zero b' b, (c.unif.bilin P.aff.unif β hβ c'.unif).approx.congr fun χ _ => by simp [mul_smul]⟩
theorem smul {f : Chars G C → C} (h : P.Reg f) (k : P.Reg g) : P.Reg fun χ => f χ • g χ := bilin (.lsmul C V) norm_smul_le h k
theorem mul {f g : Chars G C → R} (h : P.Reg f) (k : P.Reg g) : P.Reg fun χ => f χ * g χ := bilin (.mul C R) norm_mul_le h k
theorem map (L : V →L[C] W) (h : P.Reg f) : P.Reg fun χ => L (f χ) :=
  let ⟨h, a, b, c⟩ := h; ⟨h, a, b, by simpa using (c.unif.map L).approx⟩
theorem neg (h : P.Reg f) : P.Reg fun χ => -f χ := h.map (-.id C V)
theorem sub (h : P.Reg f) (k : P.Reg g) : P.Reg fun χ => f χ - g χ := by simpa only [sub_eq_add_neg] using h.add k.neg
theorem sum (s : Finset J) {f : J → Chars G C → V} (h : ∀ i ∈ s, P.Reg (f i)) : P.Reg fun χ => ∑ i ∈ s, f i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add) (const 0) h
theorem ne {f : Chars G C → C} (h : P.Reg f) (k : f χ₀ ≠ 0) : ∀ᶠ χ in P.ballZariskiNhds, f χ ≠ 0 :=
  let ⟨_, _, b, c⟩ := h; ⟨_, c, mul_ne_zero b k, fun _ _ => right_ne_zero_of_mul⟩
theorem inv {f : Chars G C → C} (h : P.Reg f) (k : f χ₀ ≠ 0) : P.Reg fun χ => (f χ)⁻¹ := by
  obtain ⟨h, a, b, c⟩ := h
  refine ⟨_, c.mul P.aff c, by simp [b, k], (c.mul P.aff a).congr fun χ _ => ?_⟩
  by_cases z : f χ = 0 <;> simp [z]; field_simp
end Reg

variable (P R) in
def regularFunctions₂ : Subring (Chars G C → R) where
  carrier := {f | P.Reg f}
  mul_mem' := Reg.mul
  one_mem' := Reg.const (1 : R)
  add_mem' := Reg.add
  zero_mem' := Reg.const (0 : R)
  neg_mem' := Reg.neg

namespace Sec
variable {Z Z' : Chars G C → Submodule R (J → R)} {w w' : Chars G C → J → R}
theorem zero : P.Sec Z fun _ => 0 := ⟨fun _ => .const 0, by simp⟩
theorem add (h : P.Sec Z w) (k : P.Sec Z w') : P.Sec Z fun χ => w χ + w' χ :=
  ⟨fun j => (h.1 j).add (k.1 j), (h.2.and k.2).mono fun _ h => add_mem h.1 h.2⟩
theorem sub (h : P.Sec Z w) (k : P.Sec Z w') : P.Sec Z fun χ => w χ - w' χ :=
  ⟨fun j => (h.1 j).sub (k.1 j), (h.2.and k.2).mono fun _ h => sub_mem h.1 h.2⟩
theorem smul {f : Chars G C → C} (k : P.Sec Z w) (h : P.Reg f) : P.Sec Z fun χ => f χ • w χ :=
  ⟨fun j => h.smul (k.1 j), k.2.mono fun _ h => Submodule.smul_of_tower_mem _ _ h⟩
theorem sum (s : Finset X) {w : X → Chars G C → J → R} (h : ∀ i ∈ s, P.Sec Z (w i)) : P.Sec Z fun χ => ∑ i ∈ s, w i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction w _ (fun _ _ => add) zero h
theorem mono (h : P.Sec Z w) (k : ∀ᶠ χ in P.ballZariskiNhds, Z χ ≤ Z' χ) : P.Sec Z' w := ⟨h.1, (h.2.and k).mono fun _ h => h.2 h.1⟩
end Sec

namespace Form
variable {α β : Chars G C → (J → R) →ₗ[R] R}
theorem proj (j : J) : P.Form (R := R) fun _ => LinearMap.proj j := by
  simpa using IsForm.coord (O := P.Reg) (M := J → R) (x := fun j : J => LinearMap.proj j) (.const (1 : R)) j
theorem smul {f : Chars G C → R} (k : P.Form α) (h : P.Reg f) : P.Form fun χ => f χ • α χ := by
  induction k with
  | zero => simp only [smul_zero]; exact .zero
  | coord a j => simp only [smul_smul]; exact .coord (h.mul a) j
  | add _ _ a b => simp only [smul_add]; exact a.add b
theorem sub (h : P.Form α) (k : P.Form β) : P.Form fun χ => α χ - β χ := by
  convert IsForm.add h (k.smul (.const (-1))) using 2; module
theorem reg (k : P.Form α) {w : Chars G C → J → R} (h : ∀ j, P.Reg (w · j)) : P.Reg fun χ => α χ (w χ) := by
  induction k with
  | zero => exact .const 0
  | coord a j => exact a.mul (h j)
  | add _ _ a b => exact a.add b
end Form

end BallNeighbourhood
end ArtinSoluble.L.Crys
