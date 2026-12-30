import Gln.GaussianModel.FormsAsCovers.Boundary.Defs
import Mathlib.Order.Filter.Germ.OrderedMonoid
import Mathlib.Order.Filter.CountableInter

noncomputable section
namespace FormsAsCovers.Boundary
open Filter
variable {ι : Type*}

structure Sizes (F : Filter ι) where
  set : Set (ι → ℕ)
  nonempty : set.Nonempty
  directed (r : ℕ → ι → ℕ) : (∀ j, r j ∈ set) → ∃ s ∈ set, ∀ j, ∃ c : ℕ, ∀ᶠ i in F, r j i ≤ c * s i

namespace Sizes
variable {F : Filter ι} (Z : Sizes F)

def Bounds (x : ι → ℝ) : Prop := ∃ r ∈ Z.set, ∃ g : ℕ → ℝ, ∀ᶠ i in F, |x i| ≤ g (r i)

variable {Z} in
theorem exists_bound {x : ℕ → ι → ℝ} (h : ∀ j, Z.Bounds (x j)) : ∃ s ∈ Z.set, ∃ g : ℕ → ℝ, ∀ j, ∃ c : ℝ, ∀ᶠ i in F, |x j i| ≤ c * |g (s i)| := by
  choose r m g b using h
  obtain ⟨s, m, le⟩ := Z.directed r m
  choose c le using le
  let G (j k) := ∑ l ∈ .Iic (c j * k), |g j l|
  have p (j k) : 0 ≤ G j k := by positivity
  refine ⟨s, m, fun k => 1 + ∑ j ∈ .Iic k, G j k, fun j => ⟨1 + ∑ k ∈ .Iic j, G j k, ?_⟩⟩
  filter_upwards [b j, le j] with i b le
  have a : |x j i| ≤ G j (s i) := (b.trans (le_abs_self _)).trans (Finset.single_le_sum (fun l _ => abs_nonneg (g j l)) (Finset.mem_Iic.2 le))
  have u : 0 ≤ ∑ k ∈ .Iic j, G j k := by positivity
  have v : 0 ≤ ∑ l ∈ .Iic (s i), G l (s i) := by positivity
  grw [← le_abs_self (1 + _)]
  obtain l | l := le_total j (s i)
  · nlinarith [Finset.single_le_sum (fun l _ => p l (s i)) (Finset.mem_Iic.2 l)]
  · nlinarith [Finset.single_le_sum (fun k _ => p j k) (Finset.mem_Iic.2 l)]

variable {Z} in
theorem Bounds.of_le {x y z : ι → ℝ} (a : Z.Bounds x) (b : Z.Bounds y) (le : ∀ i, |z i| ≤ |x i| + |y i|) : Z.Bounds z := by
  obtain ⟨s, m, g, h⟩ := exists_bound (Z := Z) (x := fun j => j.casesOn x fun _ => y) fun j => j.casesOn a fun _ => b
  obtain ⟨⟨c, a⟩, d, b⟩ := And.intro (h 0) (h 1)
  exact ⟨s, m, fun k => c * |g k| + d * |g k|, (a.and b).mono fun i h => (le i).trans (add_le_add h.1 h.2)⟩

def germs : Submodule ℝ (Germ F ℝ) where
  carrier := {X | ∃ x : ι → ℝ, Z.Bounds x ∧ X = x}
  zero_mem' := ⟨0, ⟨_, Z.nonempty.some_mem, 0, by simp⟩, rfl⟩
  add_mem' := by rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; exact ⟨x + y, a.of_le b fun _ => abs_add_le .., rfl⟩
  smul_mem' := by
    rintro c _ ⟨x, ⟨r, m, g, b⟩, rfl⟩
    exact ⟨c • x, ⟨r, m, (|c| * g ·), b.mono fun i b => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left b (abs_nonneg c))⟩, rfl⟩

instance : Lattice Z.germs := Subtype.lattice
  (by rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; exact ⟨x ⊔ y, a.of_le b fun _ => by simp only [Pi.sup_apply]; grind, rfl⟩)
  (by rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; exact ⟨x ⊓ y, a.of_le b fun _ => by simp only [Pi.inf_apply]; grind, rfl⟩)

instance [CountableInterFilter F] : Values Z.germs where
  add_le_add_left a b l c := add_le_add_left (α := Germ F ℝ) l c.1
  smul_le_smul_of_nonneg_left := by
    rintro c p ⟨_, x, _, rfl⟩ ⟨_, y, _, rfl⟩ l
    exact Eventually.mono l fun _ l => mul_le_mul_of_nonneg_left l p
  smul_le_smul_of_nonneg_right := by
    rintro ⟨_, x, _, rfl⟩ p a b l
    exact Eventually.mono p fun _ p => mul_le_mul_of_nonneg_right l p
  archimedean := by
    rintro ⟨_, x, _, rfl⟩ ⟨_, y, _, rfl⟩ h
    refine (eventually_countable_forall (p := fun i (k : ℕ) => x i ≤ 1 / (k + 1) * y i)).2 (fun k => h _ Nat.one_div_pos_of_nat) |>.mono fun i l => ?_
    simpa using ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (y i)) l
  exists_unit X := by
    choose x b e using fun j => (X j).2
    obtain ⟨s, m, g, h⟩ := exists_bound b
    refine ⟨⟨_, g ∘ s, ⟨s, m, (|g ·|), .of_forall fun _ => le_rfl⟩, rfl⟩, fun j => (h j).imp fun c l => ?_⟩
    rw [show X j = ⟨_, x j, b j, rfl⟩ from Subtype.ext (e j)]
    exact l

open Classical in
def germ (x : ι → ℝ) : Z.germs := if h : Z.Bounds x then ⟨x, x, h, rfl⟩ else 0

variable {Z} in
theorem Bounds.coe_germ {x : ι → ℝ} (h : Z.Bounds x) : (Z.germ x).1 = x := by simp [germ, h]

end Sizes
end FormsAsCovers.Boundary
