import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.InducedCharacterGenerator
import Gln.ArtinConjecture.SolubleLayers.Algebra.JacquetLemma.ElementaryMatrices
noncomputable section
open Filter Topology Matrix
namespace ArtinSoluble.X.D9.PrincipalCongruenceSubgroup₄
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

structure Rad where
  S : ℝ → Prop
  low : ∀ {a b}, a ≤ b → S b → S a
  pos : ∃ r > 0, S r
  le : ∀ {r}, S r → r ≤ 1

def Rad.of (r : ℝ) (a : 0 < r) (b : r ≤ 1) : Rad := ⟨(· ≤ r), le_trans, ⟨r, a, le_rfl⟩, b.trans'⟩

variable (K n) in
def borel₂ : Subgroup (GL (Fin n) K) where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' {b} s := by have := b.invertible; simpa using blockTriangular_inv_of_blockTriangular s

theorem borel_mul_diag (a b : borel₂ K n) (k) : (a * b).1.1 k k = a.1.1 k k * b.1.1 k k :=
  Fintype.sum_eq_single k fun _ n => n.lt_or_gt.elim (fun l => mul_eq_zero_of_left (a.2 l) _) fun l => mul_eq_zero_of_right _ (b.2 l)

namespace Rad
variable (I : Rad) {x y : Matrix (Fin n) (Fin n) K}

def Mem (x : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, I.S ‖x i j‖

theorem zero : I.S 0 := let ⟨_, a, b⟩ := I.pos; I.low a.le b
theorem add {a b : K} (h : I.S ‖a‖) (k : I.S ‖b‖) : I.S ‖a + b‖ := I.low (IsUltrametricDist.norm_add_le_max a b) (max_rec' _ h k)

theorem entry (x y : Matrix (Fin n) (Fin n) K) (i j) : ∃ k, ‖(x * y) i j‖ ≤ ‖x i k‖ * ‖y k j‖ := by
  simpa [Matrix.mul_apply] using IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨i, Finset.mem_univ i⟩ fun k => x i k * y k j

variable {I}
theorem Mem.right (h : I.Mem x) (k : ∀ i j, ‖y i j‖ ≤ 1) : I.Mem (x * y) := fun i j =>
  let ⟨_, l⟩ := entry x y i j; I.low (l.trans (mul_le_of_le_one_right (norm_nonneg _) (k ..))) (h _ _)
theorem Mem.left (h : I.Mem x) (k : ∀ i j, ‖y i j‖ ≤ 1) : I.Mem (y * x) := fun i j =>
  let ⟨_, l⟩ := entry y x i j; I.low (l.trans (mul_le_of_le_one_left (norm_nonneg _) (k ..))) (h _ _)
theorem one_le (i j) : ‖(1 : Matrix (Fin n) (Fin n) K) i j‖ ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
theorem Mem.int (h : I.Mem (x - 1)) (i j) : ‖x i j‖ ≤ 1 := by simpa [of] using (of 1 one_pos le_rfl).add (I.le (h i j)) (one_le i j)

variable (I K n)
def grp : Subgroup (GL (Fin n) K) := Submonoid.units
  { carrier := {x | I.Mem (x - 1)}
    one_mem' := by simp [Mem, I.zero]
    mul_mem' := fun {x y} h k i j => by
      rw [show x * y - 1 = (x - 1) * y + (y - 1) by noncomm_ring]; exact I.add (Mem.right h (Mem.int k) i j) (k i j) }

theorem isOpen : IsOpen (I.grp K n : Set (GL (Fin n) K)) := by
  obtain ⟨r, r0, h⟩ := I.pos
  have : ∀ᶠ g : GL (Fin n) K in 𝓝 1, I.Mem (g.1 - 1) := eventually_all.2 fun i => eventually_all.2 fun j =>
    ((((Units.continuous_val.sub (continuous_const (y := (1 : Matrix _ _ K)))).matrix_elem i j).norm.tendsto 1).eventually_le_const (u := r) (by simpa)).mono
      fun _ l => I.low l h
  exact Subgroup.isOpen_of_mem_nhds _ (this.and ((continuous_inv.tendsto' 1 1 inv_one).eventually this))

theorem isCompact [ProperSpace K] : IsCompact (I.grp K n : Set (GL (Fin n) K)) :=
  have c := (isCompact_closedBall (0 : K) 1).matrix (m := Fin n) (n := Fin n)
  (Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod (c.image MulOpposite.continuous_op))).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (I.isOpen K n)) fun g h =>
      ⟨fun i j => mem_closedBall_zero_iff.2 (Mem.int h.1 i j), g⁻¹.1, fun i j => mem_closedBall_zero_iff.2 (Mem.int h.2 i j), rfl⟩

variable {I K n}
theorem mem_grp {g} : g ∈ I.grp K n ↔ (∀ i j, ‖g.1 i j‖ ≤ 1) ∧ (∀ i j, ‖g⁻¹.1 i j‖ ≤ 1) ∧ I.Mem (g.1 - 1) :=
  ⟨fun h => ⟨Mem.int h.1, Mem.int h.2, h.1⟩, fun h => ⟨h.2.2, fun i j => by
    have := h.2.2.right h.2.1 i j
    rwa [sub_mul, g.mul_inv, one_mul, Matrix.sub_apply, norm_sub_rev] at this⟩⟩

theorem conj_mem {I' : Rad} {g k} (h : g ∈ I.grp K n) (m : k ∈ I'.grp K n) : k⁻¹ * g * k ∈ I.grp K n := by
  have : ∀ g ∈ I.grp K n, I.Mem ((k⁻¹ * g * k).1 - 1) := fun g h => by
    simpa [mul_sub, sub_mul] using ((mem_grp.1 h).2.2.left (mem_grp.1 m).2.1).right (mem_grp.1 m).1
  exact ⟨this g h, show I.Mem ((k⁻¹ * g * k)⁻¹.1 - 1) by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this _ (inv_mem h)⟩

theorem exists_factor (lt : ¬ I.S 1) (h : I.Mem x) : ∃ e : Matrix (Fin n) (Fin n) K,
    I.Mem e ∧ e.BlockTriangular id ∧ ∀ i j, i ≤ j → (e + e * x + x) i j = 0 := by
  let L : Module.End K (Matrix (Fin n) (Fin n) K) := ⟨⟨fun e => .of fun i j => if i ≤ j then (e * x) i j else 0,
    fun _ _ => by ext; simp [add_mul, ite_add_zero]⟩, fun _ _ => by ext; simp⟩
  have hL : ∀ e i j, L e i j = if i ≤ j then (e * x) i j else 0 := fun _ _ _ => rfl
  have le : ∀ e i j, ‖L e i j‖ ≤ ‖(e * x) i j‖ := fun e i j => by rw [hL]; split_ifs <;> simp
  have max : ∀ e i j, ∃ k, ‖(1 + L) e i k‖ ≥ ‖e i j‖ := fun e i j => by
    have : Nonempty _ := ⟨i⟩
    obtain ⟨k, m⟩ := Finite.exists_max (‖e i ·‖)
    refine ⟨k, (m j).trans ?_⟩
    obtain z | pos := (norm_nonneg (e i k)).eq_or_lt; · exact z ▸ norm_nonneg _
    obtain ⟨l, a⟩ := entry e x i k
    have := ((le ..).trans a).trans_lt ((mul_lt_mul' (m l) (not_le.1 fun o => lt (I.low o (h l k))) (norm_nonneg _) pos).trans_eq (mul_one _))
    exact (le_max_left ..).trans (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne').ge
  obtain ⟨e, eq⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero (1 + L)).2 fun e z => Matrix.ext fun i j => by
    obtain ⟨k, l⟩ := max e i j; rw [z] at l; simpa using l) (-L 1)
  refine ⟨e, fun i j => ?_, fun i j (l : j < i) => by simpa [hL, l.not_ge] using congrFun₂ eq i j,
    fun i j l => by simpa [hL, l, eq_neg_iff_add_eq_zero] using congrFun₂ eq i j⟩
  obtain ⟨k, l⟩ := max e i j
  exact I.low (le_trans l (by rw [eq]; simpa using le 1 i k)) (h i k)

theorem contracts (lt : ¬ I.S 1) (small : ∀ ε > 0, ∃ z : Kˣ, ‖z.1‖ < ε) {ψ : borel₂ K n →* ℂ} (one : ∀ b, I.Mem (b.1.1 - 1) → ψ b = 1) :
    Contracts (I.grp K n) ψ := fun O hO => by
  have emb : IsEmbedding (Units.val : GL (Fin n) K → _) := Units.isEmbedding_val_mk' (f := Inv.inv) (fun x h => (continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((isUnit_iff_isUnit_det x).1 h).ne_zero)).continuousWithinAt) (by simp)
  rw [emb.nhds_eq_comap] at hO
  obtain ⟨V, hV, sub⟩ := hO
  obtain ⟨ε, ε0, ball⟩ := (Metric.mem_nhds_iff (α := Fin n → Fin n → K)).1 hV
  obtain ⟨z, hz⟩ := small _ (lt_min ε0 one_pos); rw [lt_min_iff] at hz
  refine ⟨⟨Jacquet.diag fun i => z ^ i.1, blockTriangular_diagonal _⟩, fun g h => ?_⟩
  rw [mem_grp] at h
  obtain ⟨e, m, tri, eq⟩ := exists_factor lt h.2.2
  have int : I.Mem (e + e * (g.1 - 1) + (g.1 - 1)) := fun i j => I.add (I.add (m i j) (m.right (I.le <| h.2.2 · ·) i j)) (h.2.2 i j)
  rw [show e + e * (g.1 - 1) + (g.1 - 1) = (1 + e) * g.1 - 1 by noncomm_ring] at eq int
  simp only [Matrix.sub_apply, sub_eq_zero] at eq
  obtain ⟨b, eb⟩ := (isUnit_iff_isUnit_det (1 + e)).2 (.of_mul_eq_one g.1.det (by
    rw [← det_mul, det_of_lowerTriangular _ fun i j (l : i < j) => (eq i j l.le).trans (one_apply_ne l.ne)]; simp [eq]))
  refine ⟨⟨b, show b.1.BlockTriangular id from eb ▸ blockTriangular_one.add tri⟩, one _ (by simpa [eb]), sub (ball ((dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun j => ?_))⟩
  simp only [← map_inv, Units.val_mul, Jacquet.coe_diag, mul_diagonal, diagonal_mul, eb]
  obtain l | rfl | l := lt_trichotomy i j
  · simpa [eq i j l.le, l.ne]
  · simpa [eq]
  suffices ‖z.1‖ ^ i.1 * ‖((1 + e) * g.1) i j‖ * (‖z.1‖ ^ j.1)⁻¹ < ε by simpa [l.ne']
  grw [int.int i j, pow_le_pow_of_le_one (norm_nonneg _) hz.2.le (show j.1 + 1 ≤ i.1 from l)]
  simpa [_root_.pow_succ'] using hz.1

end Rad
end ArtinSoluble.X.D9.PrincipalCongruenceSubgroup₄
