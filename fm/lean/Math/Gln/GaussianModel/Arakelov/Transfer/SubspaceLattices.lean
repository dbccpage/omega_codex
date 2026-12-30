import Mathlib

noncomputable section
namespace Arakelov.Transfer
open Filter Topology Module

section
variable {α : Type} [Lattice α] {d : α → ℝ} {x y z x' y' : α}

structure Dimension (d : α → ℝ) : Prop where
  mono : Monotone d
  add (x y : α) : d (x ⊔ y) + d (x ⊓ y) = d x + d y

def gap (d : α → ℝ) (x y : α) : ℝ := 2 * d (x ⊔ y) - d x - d y

theorem gap_comm : gap d x y = gap d y x := by simp only [gap, sup_comm x]; ring
theorem gap_of_le (l : x ≤ y) : gap d x y = d y - d x := by rw [gap, sup_eq_right.2 l]; ring
@[simp] theorem gap_self : gap d x x = 0 := by rw [gap_of_le le_rfl, sub_self]

namespace Dimension
variable (h : Dimension d)
include h

theorem le (a : x' ≤ x ⊔ y) (b : y' ≤ x ⊓ y) : d x' + d y' ≤ d x + d y := h.add x y ▸ add_le_add (h.mono a) (h.mono b)
theorem abs_le (x y) : |d x - d y| ≤ gap d x y := by
  unfold gap; rw [_root_.abs_le]; constructor <;> linarith [h.mono (le_sup_left (a := x) (b := y)), h.mono (le_sup_right (a := x) (b := y))]
theorem nonneg : 0 ≤ gap d x y := (abs_nonneg _).trans (h.abs_le x y)
theorem gap_le (a : x ≤ z) (b : y ≤ z) : gap d x y ≤ 2 * d z - d x - d y := by unfold gap; linarith [h.mono (sup_le a b)]
theorem triangle (x y z) : gap d x z ≤ gap d x y + gap d y z := by
  unfold gap; linarith [h.le (x := x ⊔ y) (y := y ⊔ z) (x' := x ⊔ z) (y' := y) (by order) (by order)]
theorem sup (x y x' y') : gap d (x ⊔ y) (x' ⊔ y') ≤ gap d x x' + gap d y y' := by
  have k (x y x') : gap d (x ⊔ y) (x' ⊔ y) ≤ gap d x x' := by
    unfold gap
    linarith [h.le (x := x ⊔ x') (y := x ⊔ y) (x' := x ⊔ y ⊔ (x' ⊔ y)) (y' := x) (by order) (by order),
      h.le (x := x ⊔ x') (y := x' ⊔ y) (x' := x ⊔ y ⊔ (x' ⊔ y)) (y' := x') (by order) (by order)]
  exact (h.triangle ..).trans (add_le_add (k x y x') (by simpa only [sup_comm x'] using k y x' y'))
theorem inf (x y x' y') : gap d (x ⊓ y) (x' ⊓ y') ≤ gap d x x' + gap d y y' := by
  have : 2 * -d (x ⊓ y ⊓ (x' ⊓ y')) - -d (x ⊓ y) - -d (x' ⊓ y') ≤ 2 * -d (x ⊓ x') - -d x - -d x' + (2 * -d (y ⊓ y') - -d y - -d y') :=
    sup (α := αᵒᵈ) (d := fun x => -d x) ⟨fun _ _ l => neg_le_neg (h.mono l), fun (x y : α) =>
      show -d (x ⊓ y) + -d (x ⊔ y) = -d x + -d y by linarith [h.add x y]⟩ x y x' y'
  unfold gap; linarith [h.add x x', h.add y y', h.add (x ⊓ y) (x' ⊓ y')]
end Dimension
end

section
variable {k E E' : Type} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] {Y Z B : Submodule k E}

def dim (Y : Submodule k E) : ℝ := finrank k Y

theorem dim_nonneg : 0 ≤ dim Y := Nat.cast_nonneg _
theorem dim_mono [Module.Finite k Z] (l : Y ≤ Z) : dim Y ≤ dim Z := Nat.cast_le.2 (Submodule.finrank_mono l)
theorem dimension [Module.Finite k E] : Dimension (dim (k := k) (E := E)) :=
  ⟨fun _ _ => dim_mono, fun x y => by unfold dim; exact mod_cast x.finrank_sup_add_finrank_inf_eq y⟩
theorem gap_le [Module.Finite k B] (a : Y ≤ B) (b : Z ≤ B) : gap dim Y Z ≤ 2 * dim B - dim Y - dim Z := by unfold gap; linarith [dim_mono (sup_le a b)]
theorem dim_map_add (Y : Submodule k E) [Module.Finite k Y] (f : E →ₗ[k] E') : dim (Y.map f) + dim (Y ⊓ f.ker) = dim Y := by
  unfold dim
  rw [← (f.domRestrict Y).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Y.finrank_map_subtype_eq (.comap ..),
    Submodule.map_comap_subtype, Nat.cast_add]
theorem dim_map (f : E →ₗ[k] E') (h : ∀ y ∈ Y, f y = 0 → y = 0) : dim (Y.map f) = dim Y := by
  rw [dim, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun y e => Subtype.ext (h y y.2 e))]; rfl
theorem dim_pi {ι : Type} [Fintype ι] (Y : ι → Submodule k E) [∀ j, Module.Finite k (Y j)] : dim (.pi .univ Y) = ∑ j, dim (Y j) := by
  unfold dim
  rw [← Nat.cast_sum, ← finrank_pi_fintype]
  exact congrArg _ (LinearEquiv.finrank_eq
    { toFun x j := ⟨x.1 j, x.2 j trivial⟩, invFun x := ⟨(x ·), fun j _ => (x j).2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl })
end

variable {k I : Type} [Field k] {l : Filter I} {E E' : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
  [∀ i, AddCommGroup (E' i)] [∀ i, Module k (E' i)] {B : ∀ i, Submodule k (E i)}

structure Closed (l : Filter I) (B : ∀ i, Submodule k (E i)) where
  Mem : (∀ i, Submodule k (E i)) → Prop
  finite (i) : Module.Finite k (B i)
  le {Y} : Mem Y → ∀ i, Y i ≤ B i
  top : Mem B
  bot : Mem fun _ => ⊥
  sup {Y Z} : Mem Y → Mem Z → Mem fun i => Y i ⊔ Z i
  inf {Y Z} : Mem Y → Mem Z → Mem fun i => Y i ⊓ Z i
  limit {Y : ∀ i, Submodule k (E i)} : (∀ i, Y i ≤ B i) → (∀ ε > 0, ∃ T, Mem T ∧ ∀ᶠ i in l, gap dim (Y i) (T i) ≤ ε * dim (B i)) → Mem Y

namespace Closed
variable (𝒟 : Closed l B) {α : Type} [Finite α] {Y Z : ∀ i, Submodule k (E i)}

theorem iSup {Y : α → ∀ i, Submodule k (E i)} (h : ∀ a, 𝒟.Mem (Y a)) : 𝒟.Mem fun i => ⨆ a, Y a i := by
  simpa [← iSup_apply] using SupClosed.iSup_mem (s := {Y | 𝒟.Mem Y}) (fun _ a _ b => 𝒟.sup a b) 𝒟.bot h
theorem iInf [Nonempty α] {Y : α → ∀ i, Submodule k (E i)} (h : ∀ a, 𝒟.Mem (Y a)) : 𝒟.Mem fun i => ⨅ a, Y a i := by
  simpa [← iInf_apply] using InfClosed.iInf_mem_of_nonempty (s := {Y | 𝒟.Mem Y}) (fun _ a _ b => 𝒟.inf a b) h
theorem congr (h : 𝒟.Mem Z) (le : ∀ i, Y i ≤ B i) (e : ∀ᶠ i in l, Y i = Z i) : 𝒟.Mem Y :=
  𝒟.limit le fun _ p => ⟨_, h, e.mono fun _ e => by rw [e, gap_self]; exact mul_nonneg p.le dim_nonneg⟩
variable {𝒟} in
theorem Mem.of_eq (h : 𝒟.Mem Z) (e : ∀ i, Z i = Y i) : 𝒟.Mem Y := funext e ▸ h

variable {ι : I → Type} [∀ i, Fintype (ι i)] (f : ∀ i, E i →ₗ[k] ι i → E' i) (B' : ∀ i, Submodule k (E' i)) [∀ i, Module.Finite k (B' i)]

def comap (onto : ∀ i, (B i).map (f i) = .pi .univ fun _ => B' i) (ker : 𝒟.Mem fun i => B i ⊓ (f i).ker) : Closed l B' :=
  let pull i (Y : Submodule k (E' i)) := B i ⊓ (Submodule.pi .univ fun _ => Y).comap (f i)
  have map {i Y} (le : Y ≤ B' i) : (pull i Y).map (f i) = .pi .univ fun _ => Y := by
    rw [← Submodule.map_inf_eq_map_inf_comap, onto]; exact inf_eq_right.2 (Submodule.pi_mono fun _ _ => le)
  have join {i Y Z} (a : Y ≤ B' i) : pull i Y ⊔ pull i Z = pull i (Y ⊔ Z) := by
    refine le_antisymm (sup_le (fun _ h => ⟨h.1, fun j m => Submodule.mem_sup_left (h.2 j m)⟩) fun _ h => ⟨h.1, fun j m => Submodule.mem_sup_right (h.2 j m)⟩) fun x h => ?_
    choose y hy z hz e using fun j => Submodule.mem_sup.1 (h.2 j trivial)
    obtain ⟨v, m, rfl⟩ := (map a).ge (show y ∈ _ from fun j _ => hy j)
    exact Submodule.mem_sup.2 ⟨v, m, x - v, ⟨sub_mem h.1 m.1, fun j _ => by simpa [← e] using hz j⟩, by simp⟩
  { Mem Y := (∀ i, Y i ≤ B' i) ∧ 𝒟.Mem fun i => pull i (Y i)
    finite _ := inferInstance
    le h := h.1
    top := ⟨fun _ => le_rfl, 𝒟.top.of_eq fun i => left_eq_inf.2 (Submodule.map_le_iff_le_comap.1 (onto i).le)⟩
    bot := ⟨fun _ => bot_le, ker.of_eq fun i => by simp [pull]⟩
    sup a b := ⟨fun i => sup_le (a.1 i) (b.1 i), (𝒟.sup a.2 b.2).of_eq fun i => join (a.1 i)⟩
    inf a b := ⟨fun i => inf_le_left.trans (a.1 i), (𝒟.inf a.2 b.2).of_eq fun i => by ext; simp [pull, forall_and]; tauto⟩
    limit {Y} le h := ⟨le, 𝒟.limit (fun _ => inf_le_left) fun ε p => by
      obtain ⟨T, m, h⟩ := h ε p
      refine ⟨_, m.2, h.mono fun i h => ?_⟩
      have := 𝒟.finite i
      have eq {Y} (le : Y ≤ B' i) : dim (pull i Y) = Fintype.card (ι i) * dim Y + dim (B i ⊓ (f i).ker) := by
        have := Submodule.finiteDimensional_of_le le
        rw [← dim_map_add (B i ⊓ _) (f i), map le, dim_pi, inf_assoc, inf_eq_right.2 (LinearMap.ker_le_comap _)]; simp
      rw [gap, join (le i), eq (le i), eq (m.1 i), eq (sup_le (le i) (m.1 i)), ← dim_map_add (B i) (f i), onto, dim_pi]
      have := mul_le_mul_of_nonneg_left h (Fintype.card (ι i)).cast_nonneg
      simp only [gap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this ⊢
      linarith [mul_nonneg p.le (dim_nonneg (Y := B i ⊓ (f i).ker))]⟩ }
end Closed

structure Ruler where
  {I : Type}
  l : Filter I
  w : I → ℕ
  tendsto : Tendsto w l atTop
  free : Prop

namespace Ruler
variable (U : Ruler)
instance : CoeSort Ruler Type := ⟨(·.I)⟩

def part (c : ℝ) (i : U) : ℕ := ⌈c * U.w i⌉₊
def Rate (n : U → ℕ) (c : ℝ) : Prop := Tendsto (fun i => (n i / U.w i : ℝ)) U.l (𝓝 c)

theorem big : Tendsto (fun i => (U.w i : ℝ)) U.l atTop := tendsto_natCast_atTop_atTop.comp U.tendsto

namespace Rate
variable {U} {n n' : U → ℕ} {c c' : ℝ}
theorem part (h : 0 ≤ c) : U.Rate (fun i => U.part c i) c := (tendsto_nat_ceil_mul_div_atTop h).comp U.big
theorem self : U.Rate (fun i => U.w i) 1 := by simpa [Ruler.part] using part (U := U) zero_le_one
theorem const (m : ℕ) : U.Rate (fun _ => m) 0 := U.big.const_div_atTop _
theorem add (h : U.Rate n c) (h' : U.Rate n' c') : U.Rate (fun i => n i + n' i) (c + c') := by simpa [Rate, add_div] using Tendsto.add h h'
theorem mul (m : ℕ) (h : U.Rate n c) : U.Rate (fun i => m * n i) (m * c) := by simpa [Rate, mul_div_assoc] using h.const_mul (m : ℝ)
theorem lt (h : U.Rate n c) (h' : U.Rate n' c') (l : c < c') : ∀ᶠ i in U.l, n i < n' i :=
  (Tendsto.eventually_lt h h' l).mono fun _ h => not_le.1 fun k => h.not_ge (by gcongr)
end Rate
end Ruler

macro "find_rate" : tactic => `(tactic| repeat with_reducible first
  | assumption | exact Ruler.Rate.const _ | exact Ruler.Rate.self | apply Ruler.Rate.add | apply Ruler.Rate.mul
  | apply Ruler.Rate.part (by with_unfolding_all first | positivity | linarith))

macro "by_rates" : tactic => `(tactic| (apply Ruler.Rate.lt; (focus find_rate); (focus find_rate)))

end Arakelov.Transfer
