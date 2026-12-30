import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.HeckeRepresentatives
noncomputable section
open scoped Pointwise
namespace ArtinAllFields.EF.An.OrdinaryResolution
open Function Filter Topology
variable (G ι : Type) [Group G] [TopologicalSpace G]

structure Geo where
  (J K B : Subgroup G)
  t : (ι → ℕ) → G
  isOpen : IsOpen (J : Set G)
  le : J ≤ K
  inf : ∀ k ∈ K, k ∈ B → k ∈ J
  t_add : ∀ n m, t (n + m) = t n * t m
  good : ∀ n, IwAux.Good J B (t n)
  small : ∀ O ∈ 𝓝 (1 : G), ∃ n, ∀ j ∈ J, ∃ z ∈ O, z⁻¹ * (t n * j) ∈ B
  iwasawaDecomposition₅ : ∃ C : Set G, IsCompact C ∧ ∀ g, ∃ c ∈ C, c ∈ K ∧ c⁻¹ * g ∈ B
  far : ∀ b ∈ B, ∃ n m, (t m)⁻¹ * b * t n ∈ J
  disj : ∀ n m, ∀ j ∈ J, t n * j * (t m)⁻¹ ∈ K → n = m

namespace Geo
variable {G ι} (Γ : Geo G ι) {H : Subgroup G} {n m : ι → ℕ} {x y j b : G}

variable (H n) in
def cell : Set G := {x | ∃ h ∈ H, ∃ j ∈ Γ.J, h * Γ.t n * j = x}
abbrev D := Γ.cell Γ.J
abbrev X := Γ.cell Γ.K
def SubgroupProductSet : Set G := {x | ∃ j ∈ Γ.J, ∃ b ∈ Γ.B, j * b = x}

@[simp] theorem t_zero : Γ.t 0 = 1 := by simpa using Γ.t_add 0 0
theorem t_mem (n) : Γ.t n ∈ Γ.cell H n := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem zero : x ∈ Γ.D 0 ↔ x ∈ Γ.J := ⟨fun ⟨_, a, _, b, e⟩ => by simpa [← e] using mul_mem a b, fun h => ⟨x, h, 1, one_mem _, by simp⟩⟩
theorem left (h : j ∈ H) : x ∈ Γ.cell H n → j * x ∈ Γ.cell H n | ⟨_, a, _, b, e⟩ => ⟨_, mul_mem h a, _, b, by simp [← e, mul_assoc]⟩
theorem right (h : j ∈ Γ.J) : x * j ∈ Γ.cell H n ↔ x ∈ Γ.cell H n :=
  ⟨fun ⟨_, a, _, b, e⟩ => ⟨_, a, _, mul_mem b (inv_mem h), by simp [e, ← mul_assoc]⟩, fun ⟨_, a, _, b, e⟩ => ⟨_, a, _, mul_mem b h, by simp [e, ← mul_assoc]⟩⟩
theorem D_X : x ∈ Γ.D n → x ∈ Γ.X n | ⟨_, a, e⟩ => ⟨_, Γ.le a, e⟩
theorem mem_subgroupProductSet_of_mem_B (h : b ∈ Γ.B) : b ∈ Γ.SubgroupProductSet := ⟨1, one_mem _, b, h, one_mul _⟩

theorem nf (le : Γ.J ≤ H) (h : x ∈ Γ.cell H n) : ∃ h ∈ H, ∃ j ∈ Γ.J, j ∈ Γ.B ∧ h * Γ.t n * j = x := by
  obtain ⟨h, a, j, b, rfl⟩ := h
  obtain ⟨β, m, k⟩ := (Γ.good n).fac j b
  exact ⟨_, mul_mem a (le k), β, β.2, m, by group⟩

theorem mul (le : Γ.J ≤ H) (h : x ∈ Γ.cell H n) (k : y ∈ Γ.D m) : x * y ∈ Γ.cell H (n + m) := by
  obtain ⟨i, a, j, b, rfl⟩ := k
  obtain ⟨h, c, β, d, u, e⟩ := Γ.nf le ((Γ.right a).2 h)
  exact ⟨h, c, _, mul_mem ((Γ.good m).conj β d u) b, by simp [Γ.t_add, ← mul_assoc, e]⟩

theorem mul_mem_subgroupProductSet (h : x ∈ Γ.D n) (k : y ∈ Γ.SubgroupProductSet) : x * y ∈ Γ.SubgroupProductSet := by
  obtain ⟨i, a, j, b, rfl⟩ := k
  obtain ⟨h, c, β, -, u, e⟩ := Γ.nf le_rfl ((Γ.right a).2 h)
  exact ⟨h, c, _, mul_mem (mul_mem (Γ.good n).mem u) b, by simp [← mul_assoc, e]⟩

theorem mem_subgroupProductSet_of_mem_D (h : x ∈ Γ.D n) : x ∈ Γ.SubgroupProductSet := mul_one x ▸ Γ.mul_mem_subgroupProductSet h (Γ.mem_subgroupProductSet_of_mem_B (one_mem _))

theorem sep (h : x ∈ Γ.X n) (k : y ∈ Γ.X n) {g} (a : x⁻¹ * g ∈ Γ.SubgroupProductSet) (b : y⁻¹ * g ∈ Γ.SubgroupProductSet) : x⁻¹ * y ∈ Γ.J := by
  have key {x} (h : x ∈ Γ.X n) (a : x⁻¹ * g ∈ Γ.SubgroupProductSet) : ∃ k ∈ Γ.K, k⁻¹ * g ∈ Γ.B ∧ x⁻¹ * k * Γ.t n ∈ Γ.J := by
    obtain ⟨j, hj, b, u, e⟩ := a
    obtain ⟨k, c, β, d, v, f⟩ := Γ.nf Γ.le ((Γ.right hj).2 h)
    obtain rfl := mul_eq_of_eq_inv_mul e
    obtain rfl := mul_inv_eq_of_eq_mul f
    exact ⟨k, c, by simpa [mul_assoc] using mul_mem (mul_mem (Γ.good n).mem v) u, by simpa [mul_assoc] using mul_mem hj (inv_mem d)⟩
  obtain ⟨⟨k, a, b, c⟩, l, d, e, f⟩ := And.intro (key h a) (key k b)
  have u : k⁻¹ * l ∈ Γ.B := by simpa [mul_assoc] using mul_mem b (inv_mem e)
  simpa [mul_assoc] using mul_mem (mul_mem c ((Γ.good n).conj _ (Γ.inf _ (mul_mem (inv_mem a) d) u) u)) (inv_mem f)

theorem of_B (h : x ∈ Γ.X n) (k : j ∈ Γ.K) (u : j⁻¹ * x ∈ Γ.B) : (j * Γ.t n)⁻¹ * x ∈ Γ.J :=
  Γ.sep (Γ.left k (Γ.t_mem n)) h (g := x) (Γ.mem_subgroupProductSet_of_mem_B (by simpa [mul_assoc] using mul_mem (inv_mem (Γ.good n).mem) u)) (Γ.mem_subgroupProductSet_of_mem_B (by simp))

theorem cancel (h : x ∈ Γ.D n) (k : y ∈ Γ.SubgroupProductSet) (l : x * y ∈ Γ.D (n + m)) : y ∈ Γ.D m := by
  obtain ⟨i, a, j, b, e⟩ := l
  have d : (i * Γ.t n)⁻¹ * (x * y) ∈ Γ.D m := ⟨1, one_mem _, j, b, by simp [← e, Γ.t_add, mul_assoc]⟩
  simpa [mul_assoc] using Γ.left (Γ.sep (Γ.D_X h) (Γ.left (Γ.le a) (Γ.t_mem n)) (by simpa) (Γ.mem_subgroupProductSet_of_mem_D d)) d

theorem deg_eq (h : x ∈ Γ.X n) (k : x ∈ Γ.X m) : n = m := by
  obtain ⟨⟨k, a, i, b, rfl⟩, l, c, j, d, e⟩ := And.intro h k
  obtain rfl := eq_inv_mul_of_mul_eq e
  exact Γ.disj n m _ (mul_mem b (inv_mem d)) (by simpa [mul_assoc] using mul_mem (inv_mem a) c)

theorem cpt : ∃ C : Set G, IsCompact C ∧ ∀ n, ∀ x ∈ Γ.X n, ∃ c ∈ C, ∃ j ∈ Γ.J, c * Γ.t n * j = x :=
  Γ.iwasawaDecomposition₅.imp fun _ h => ⟨h.1, fun _ x m => (h.2 x).imp fun _ k => ⟨k.1, _, Γ.of_B m k.2.1 k.2.2, mul_inv_cancel_left ..⟩⟩

theorem exists_far [IsTopologicalGroup G] {C : Set G} (c : IsCompact C) : ∃ n, ∀ g ∈ C, ∀ x ∈ Γ.D n, ∃ m, g * x ∈ Γ.X m := by
  obtain ⟨C', c', k⟩ := Γ.cpt
  have o (m) : IsOpen (Γ.X m) := isOpen_iff_mem_nhds.2 fun x h => map_mul_left_nhds_one x ▸ mem_map.2 (mem_of_superset (Γ.isOpen.mem_nhds Γ.J.one_mem) fun j a => (Γ.right a).2 h)
  refine ((c.mul c').elim_directed_cover (fun n => (· * Γ.t n) ⁻¹' ⋃ m, Γ.X m) (fun n => (isOpen_iUnion o).preimage (by fun_prop)) (fun g _ => ?_)
    (Monotone.directed_le fun n m le g h => ?_)).imp fun n s g m x h => ?_
  · obtain ⟨k, -, a, b⟩ := Γ.iwasawaDecomposition₅.choose_spec.2 g
    obtain ⟨n, m, e⟩ := Γ.far _ b
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨m, k, a, _, e, by group⟩⟩
  · obtain ⟨m, rfl⟩ := exists_add_of_le le
    obtain ⟨l, h⟩ := Set.mem_iUnion.1 h
    exact Set.mem_iUnion.2 ⟨l + m, by simpa only [Γ.t_add, mul_assoc] using Γ.mul Γ.le h (Γ.t_mem m)⟩
  · obtain ⟨c, a, j, b, rfl⟩ := k n x (Γ.D_X h)
    simpa [← mul_assoc, Γ.right b] using s (Set.mul_mem_mul m a)

theorem mem_cell : x ∈ Γ.cell H n ↔ ∃ h ∈ H, (h * Γ.t n)⁻¹ * x ∈ Γ.J := by
  simp only [cell, Set.mem_setOf, ← eq_inv_mul_iff_mul_eq (c := x), exists_eq_right]

theorem pi {κ : Type} [Finite κ] {L : κ → Type} [∀ u, Group (L u)] [∀ u, TopologicalSpace (L u)] (γ : ∀ u, Geo (L u) ι) (f : ∀ u, G →* L u) (cf : ∀ u, Continuous (f u))
    (s : (∀ u, L u) →* G) (cs : Continuous s) (e : ∀ u x, f u (s x) = x u) : ∃ Γ : Geo G (κ × ι), (∀ g, g ∈ Γ.J ↔ ∀ u, f u g ∈ (γ u).J) ∧
    (∀ g, g ∈ Γ.B ↔ ∀ u, f u g ∈ (γ u).B) ∧ (∀ n u, f u (Γ.t n) = (γ u).t (curry n u)) ∧ ∀ n g, g ∈ Γ.D n ↔ ∀ u, f u g ∈ (γ u).D (curry n u) := by
  obtain ⟨P, h⟩ : ∃ P : (∀ u, Subgroup (L u)) → Subgroup G, ∀ {S g}, g ∈ P S ↔ ∀ u, f u g ∈ S u := ⟨fun S => ⨅ u, (S u).comap (f u), Subgroup.mem_iInf⟩
  refine ⟨⟨P fun u => (γ u).J, P fun u => (γ u).K, P fun u => (γ u).B, fun n => s fun u => (γ u).t (curry n u), ?_, fun g m => h.2 fun u => (γ u).le (h.1 m u),
    fun g a b => h.2 fun u => (γ u).inf _ (h.1 a u) (h.1 b u), fun n m => .trans (congrArg s (funext fun u => (γ u).t_add _ _)) (map_mul s _ _),
    fun n => ⟨by simp [h, e, (Geo.good _ _).mem], fun g a b => h.2 fun u => by simpa [e] using ((γ u).good _).conj _ (h.1 a u) (h.1 b u), fun g m => ?_⟩,
    fun O o => ?_, ?_, fun b m => ?_, fun n m j a b => curry_injective (funext fun u => (γ u).disj _ _ _ (h.1 a u) (by simpa [e] using h.1 b u))⟩,
    fun _ => h, fun _ => h, fun _ _ => e .., fun n g => ?_⟩
  · convert isOpen_iInter_of_finite fun u => (γ u).isOpen.preimage (cf u); ext; simp [h]
  · choose β a b using fun u => ((γ u).good (curry n u)).fac _ (h.1 m u)
    exact ⟨⟨s fun u => β u, by simp [h, e]⟩, by simpa [h, e] using a, by simpa [h, e] using b⟩
  · have := cs.tendsto' 1 1 (map_one s) o
    rw [mem_map, nhds_pi, Filter.mem_pi] at this
    obtain ⟨I, -, V, v, sub⟩ := this
    choose n k using fun u => (γ u).small _ (v u)
    refine ⟨uncurry n, fun j m => ?_⟩
    choose z a b using fun u => k u _ (h.1 m u)
    exact ⟨s z, sub fun u _ => a u, by simpa [h, e] using b⟩
  · choose C c k a b using fun u => (γ u).iwasawaDecomposition₅
    exact ⟨_, (isCompact_univ_pi c).image cs, fun g => ⟨_, ⟨fun u => k u (f u g), fun u _ => a .., rfl⟩, by simp [h, e, b]⟩⟩
  · choose n m k using fun u => (γ u).far _ (h.1 m u)
    exact ⟨uncurry n, uncurry m, by simpa [h, e] using k⟩
  · simp only [D, mem_cell, h, map_mul, map_inv, e]
    refine ⟨fun ⟨_, a, b⟩ u => ⟨_, a u, b u⟩, fun k => ?_⟩
    choose j k using k
    exact ⟨s j, by simpa only [e, forall_and] using k⟩

end ArtinAllFields.EF.An.OrdinaryResolution.Geo
