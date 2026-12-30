import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Layout.RateAdditivity

open Finset Tensor Real Discrete Gaussian Layout TopologicalSpace
open Fintype (card)

variable {K Ω ι : Type} [CommRing K] [ValuedDomainWithHeight K] (F : GeodesicFunctional K)

namespace Tensor.GeodesicFunctional

theorem two_mul_ghzRateOn_triangle_le (p q r : Plane) :
    2 * F.ghzRateOn {p, q, r} ≤ F.norm (q - p) + F.norm (r - q) + F.norm (p - r) := by
  refine le_of_mul_le_mul_right
    (le_of_forall_nat_mul_le_add (c := F.norm (p - r) * log 2) fun n => exp_le_exp.1 ?_)
    (log_pos one_lt_two)
  let A (n : ℕ) := Fin (2 ^ n)
  let side (p q : Plane) (n : ℕ) := constOn {p, q} (⊥ : Setoid (A n))
  let L := ((side p q n).prod (side q r n)).prod (side r p (n + 1))
  let solve (w : A n × A n) : _ × A (n + 1) := (w, ⟨w.1 + w.2, by omega⟩)
  let f : Fin 3 → (A n × A n) × A (n + 1) → ℤ := ![fun ((x, _), z) => z * (z - 2 * x),
    fun ((x, y), _) => (x + y) ^ 2, fun ((_, y), z) => -2 * y * z]
  have square (x y z) : ∑ i, f i ((x, y), z) = (z - (x + y)) ^ 2 := by
    simp [f, Fin.sum_univ_three]
    ring
  have knows (i) : L.partitionAt (![p, q, r] i) ≤ .ker (f i) := by
    fin_cases i <;> simp +contextual [f, L, side, Setoid.le_def]
  calc exp (n * (2 * F.ghzRateOn {p, q, r} * log 2))
    _ = (constOn {p, q, r} ⊥).size F (1 : A n × A n → K) := by
        simp [A, size_constOn, ← sq]
        ring
    _ = L.size F fun s => if ∑ i, f i s = 0 then 1 else 0 := by
        refine .symm (size_eq_of_injective F (f := solve)
          (fun _ _ => congrArg Prod.fst) ?_ ?_ ?_) <;>
          simp [A, L, side, solve, square, Fin.ext_iff] <;> grind
    _ ≤ L.size F 1 := size_ite_le_of_sum_nonneg F (p := ![p, q, r]) knows
        fun _ _ => square .. ▸ sq_nonneg _
    _ = (side p q n).size F 1 * (side q r n).size F 1 * (side r p (n + 1)).size F 1 := by
        simp only [← size_prod, Pi.one_apply, mul_one]
        rfl
    _ = _ := by
        simp [A, side, size_constOn, F.ghzRateOn_pair, ← exp_add]
        ring

theorem two_mul_ghzRateOn_triangle [F.IsHomogeneous] (a b c : Plane) :
    2 * F.ghzRateOn {a, b, c} = F.norm (b - a) + F.norm (c - b) + F.norm (a - c) := by
  have hexagon : ({a, b, c} + {-a, -b, -c} : NonemptyCompacts Plane) =
      {0, b - a} + {0, c - b} + {0, a - c} := by
    apply SetLike.coe_injective
    simp only [NonemptyCompacts.coe_add, NonemptyCompacts.coe_insert,
      NonemptyCompacts.coe_singleton,
      Set.insert_eq, Set.union_add, Set.add_union, Set.singleton_add_singleton]
    grind
  have total : F.ghzRateOn {a, b, c} + F.ghzRateOn {-a, -b, -c} =
      F.norm (b - a) + F.norm (c - b) + F.norm (a - c) := by
    simpa [F.ghzRateOn_add, F.ghzRateOn_pair] using congrArg F.ghzRateOn hexagon
  have reflected := F.two_mul_ghzRateOn_triangle_le (-a) (-b) (-c)
  simp only [← neg_sub', map_neg_eq_map] at reflected
  linarith [F.two_mul_ghzRateOn_triangle_le a b c]

end Tensor.GeodesicFunctional

namespace Gaussian.Layout

variable [Fintype Ω] [Fintype ι] [DecidableEq ι] {L : Layout Ω} {μ : Ω → K} {b : ℝ}

theorem size_ite_graph {L : Layout (Ω × ι)} {μ : Ω × ι → K} (f : Ω → ι) :
    L.size F (fun s => if s.2 = f s.1 then μ s else 0) =
      (L.comap fun ω => (ω, f ω)).size F fun ω => μ (ω, f ω) :=
  size_eq_of_injective F (fun _ _ => congrArg Prod.fst) (fun s hs => ⟨s.1, by grind⟩) (by simp)
    fun _ _ _ _ _ => .rfl

omit [DecidableEq ι] in
variable (L ι) in
abbrev indexed : Layout (Ω × ι) := L.prod (constOn L.support ⊥)

omit [DecidableEq ι] in
theorem size_indexed (pos : 0 < F.ghzRateOn L.support) (μ : ι → Ω → K) :
    (L.indexed ι).size F (fun s => μ s.2 s.1) =
      (∑ i, L.size F (μ i) ^ (F.ghzRateOn L.support)⁻¹) ^ F.ghzRateOn L.support := by
  classical
  set V := F.ghzRateOn L.support
  let D := L.indexed ι
  let a (i) := L.size F (μ i) ^ V⁻¹
  have nonneg (i) : 0 ≤ a i := rpow_nonneg (size_nonneg ..) _
  have prod_nonneg {n} (v : Fin n → ι) : 0 ≤ ∏ l, a (v l) := prod_nonneg fun _ _ => nonneg _
  let part {n} (v : Fin n → ι) (s : Fin n → Ω × ι) :=
    if letterCount (Prod.snd ∘ s) = letterCount v then ∏ l, μ (s l).2 (s l).1 else 0
  have copies {n} (v : Fin n → ι) : (D.pow n).size F (part v) =
      ((L.pow n).indexed (Rearrangement v)).size F fun z => ∏ l, μ (v l) (z.1 l) := by
    refine size_eq_of_forall_classOf_eq F (by simp [D]) fun P hP => ?_
    have place (p : P) : ↑p ∈ L.support := by simpa [D] using hP p p.2
    convert (classOf_pow_ite_letterCount (κ := fun p : P => L.partitionAt p) (μ := μ) v).symm
      using 2 <;> exact Partitions.ext fun p => by simp [D, place p]
  have type {n} (v : Fin n → ι) :
      (D.pow n).size F (part v) = (card (Rearrangement v) * ∏ l, a (v l)) ^ V :=
    calc _ = (∏ l, L.size F (μ (v l))) * exp (V * log (card (Rearrangement v))) := by
          rw [copies, ← size_pi, ← size_constOn, ← size_prod]
          simp only [Pi.one_apply, mul_one]
          rfl
      _ = _ := by
          rw [mul_rpow (by positivity) (prod_nonneg v), ← finsetProd_rpow _ _ (by simp [nonneg]),
            rpow_def_of_pos (by positivity), mul_comm, mul_comm V]
          simp [a, rpow_inv_rpow, size_nonneg, pos.ne']
  have sum_nonneg := sum_nonneg fun i (_ : i ∈ univ) => nonneg i
  apply le_antisymm
  ·
    refine size_le_of_types F (fun s => letterCount (Prod.snd ∘ s))
      (fun s => letterCount_comp_perm (Prod.snd ∘ s)) (by positivity) fun n s => ?_
    grw [type, Rearrangement.card_mul_prod_le _ nonneg, rpow_pow_comm sum_nonneg]
    positivity [prod_nonneg (Prod.snd ∘ s)]
  rw [← le_rpow_inv_iff_of_pos sum_nonneg (size_nonneg ..) pos]
  refine sum_le_of_card_mul_prod_le (by bound) fun n v => ?_
  have knows : (D.pow n).partitionAt L.support.nonempty.some ≤ .ker (Prod.snd ∘ ·) :=
    fun _ _ known => funext fun l => (known l).2 L.support.nonempty.some_mem
  rw [rpow_pow_comm (size_nonneg ..),
    le_rpow_inv_iff_of_pos (by positivity [prod_nonneg v]) (by bound) pos, ← type, ← size_pow]
  exact size_ite_le_of_le_ker F fun _ _ known => congrArg (letterCount · = _) (knows known)

omit [DecidableEq ι] in
theorem size_sum_le (pos : 0 < F.ghzRateOn L.support) (μ : ι → Ω → K) : L.size F (∑ i, μ i) ≤
    (∑ i, L.size F (μ i) ^ (F.ghzRateOn L.support)⁻¹) ^ F.ghzRateOn L.support := by
  classical
  refine .trans_eq (size_le_of_isSimulatedBy F ?_) (size_indexed F pos μ)
  exact .of_sum_fiber (fun s : Ω × ι => μ s.2 s.1) Prod.fst id
    (by simp [sum_filter, Fintype.sum_prod_type_right]) (by simp [sum_filter]) fun _ _ _ _ _ => And.left

theorem rpow_sum_le_size_of_triangular {c c' : Ω → ι} {p q : Plane} (hc : L.partitionAt p ≤ .ker c)
    (hc' : L.partitionAt q ≤ .ker c')
    (either : ∀ z ∈ L.support, L.partitionAt z ≤ .ker c ∨ L.partitionAt z ≤ .ker c')
    (height : ι → ℤ) (triangular : ∀ s, μ s ≠ 0 → c s ≠ c' s → height (c s) < height (c' s))
    (pos : 0 < F.ghzRateOn L.support) :
    (∑ m, L.size F (fun s => if c s = m ∧ c' s = m then μ s else 0) ^ (F.ghzRateOn L.support)⁻¹) ^
      F.ghzRateOn L.support ≤ L.size F μ := by
  classical
  let f : Fin 2 → Ω → ℤ := ![(-height <| c ·), (height <| c' ·)]
  have heights : ∀ i, L.partitionAt (![p, q] i) ≤ .ker (f i) := Fin.forall_fin_two.2
    ⟨fun _ _ same => congr(-height $(hc same)), fun _ _ same => congr(height $(hc' same))⟩
  have gap (s) : ∑ i, f i s = height (c' s) - height (c s) := by simp [f, neg_add_eq_sub]
  let ν (s : Ω) : K := if ∑ i, f i s = 0 then μ s else 0
  have degenerate : L.size F ν ≤ L.size F μ :=
    size_ite_le_of_sum_nonneg F heights fun s ne => gap s ▸ by grind
  have diagonal {s} (ne : ν s ≠ 0) : c s = c' s := by grind [gap s]
  have knows (z) (hz : z ∈ L.support) {s t} (hs : ν s ≠ 0) (ht : ν t ≠ 0)
      (known : L.partitionAt z s t) : c s = c t :=
    (either z hz).elim (· known) fun le => (diagonal hs).trans ((le known).trans (diagonal ht).symm)
  have graph (z : Ω × ι) :
      (if c z.1 = z.2 ∧ c' z.1 = z.2 then μ z.1 else 0) = ∑ s with (s, c s) = z, ν s := by
    simp [sum_filter, ite_and, Prod.ext_iff]
    grind [gap z.1]
  rw [← size_indexed F pos]
  refine .trans (size_le_of_isSimulatedBy F ?_) degenerate
  exact .of_sum_fiber ν _ id graph (by simp [sum_filter])
    fun z s hs t ht known => ⟨known, fun hz => knows z hz hs ht known⟩

end Gaussian.Layout
