import Gln.GaussianModel.FiniteCovers.IsolatedValues.LowCostMarks
import Gln.GaussianModel.FiniteCovers.Cells.Energy
import Gln.GaussianModel.FiniteCovers.Cells.FinePartitions

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations GaussianFoundations.Rules Probes Set Real MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {K K' : ℝ} {r : Z → Z}

variable (P) in
def HasCells (r : Z → Z) (K : ℝ) : Prop := ∀ ⦃h ξ ℓ : ℝ⦄, 0 < h → ℓ ∈ Ioc 0 1 → ∃ (ι : Type) (s : Finset ι) (U : ι → Set Z),
  IsPartition (strip h ξ ℓ) s U ∧ (∀ i, ∀ z ∈ U i, ∀ z' ∈ U i, r z = r z') ∧
    ∑ i ∈ s, P.energy ((U i).indicator (strip h ξ ℓ)) ≤ .ofReal (K * h ^ 2 * exp ξ * ℓ * log (2 / ℓ))

theorem Cheapness.half_le_log {ℓ : ℝ} (l : ℓ ∈ Ioc 0 1) : 1 / 2 ≤ log (2 / ℓ) :=
  (log_le_log two_pos (le_div_self zero_le_two l.1 l.2)).trans' (by linarith [log_two_gt_d9])

theorem HasCells.mono (c : HasCells P r K) (k : K ≤ K') : HasCells P r K' := fun h ξ ℓ p l => by
  obtain ⟨ι, s, U, a, b, e⟩ := c (ξ := ξ) p l
  refine ⟨ι, s, U, a, b, e.trans ?_⟩
  gcongr
  exacts [by linarith [Cheapness.half_le_log l], l.1.le]

namespace Cheapness
variable (F : Coef Z) {I : Type} {U : I → Set Z} {n : ℕ}

theorem isClosed_near (n : ℕ) (y : Z) : IsClosed {z | F.Near n y z} := by
  have c (i j) : Continuous fun z => F.M z i j := F.continuous.matrix_elem i j
  simp only [Coef.Near, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => (isClosed_le (continuous_const.sub (c i j)).abs continuous_const).inter
    (isClosed_le (continuous_const.sub ((c i j).comp continuous_inv)).abs continuous_const)

theorem exists_of_cells [Fintype I] (o : ∀ i, IsOpen (U i)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (a : ∀ᵐ z, ∃ i, z ∈ U i)
    (near : ∀ i, ∀ y ∈ U i, ∀ z ∈ closure (U i), F.a * |Z.pos z| ≤ n → F.Near n y z)
    (e : ∀ h ξ ℓ : ℝ, 0 < h → ℓ ∈ Ioc 0 1 → ∑ i, P.energy ((U i).indicator (strip h ξ ℓ)) ≤ .ofReal (K * h ^ 2 * exp ξ * ℓ * log (2 / ℓ))) :
    ∃ r, F.IsRounding n r ∧ HasCells P r K := by
  have (z : Z) : ∃ i, z ∈ closure (U i) := by
    simpa only [ofPred_exists, closure_iUnion_of_finite, mem_iUnion, ofPred_mem_eq] using Measure.dense_of_ae a z
  choose f m using this
  have eq {i z} (h : z ∈ U i) : f z = i := by_contra fun ne => disjoint_left.1 ((d ne).closure_left (o i)) (m z) h
  have s : Stepwise f := ⟨toFinite _, a.mono fun z ⟨i, h⟩ => ((o i).eventually_mem h).mono fun y k => by rw [eq h, eq k]⟩
  refine ⟨_, ⟨s.comp fun i => Classical.epsilon (· ∈ U i), fun {z} => near _ _ ?_ z (m z)⟩, fun h ξ ℓ p l =>
    ⟨I, .univ, U, ⟨o, fun _ _ _ _ ne => d ne, a.mono (by simp +contextual)⟩, fun i z h z' k => by simp only [eq h, eq k], e h ξ ℓ p l⟩⟩
  exact Classical.epsilon_spec (p := (· ∈ U (f z))) (closure_nonempty_iff.1 ⟨z, m z⟩)

def bandCells (b : ℝ) (U : I → Set Z) : Option I → Set Z
  | none => {z | b < |Z.pos z|}
  | some i => {z | |Z.pos z| < b} ∩ U i

theorem isFine_bandCells {b N : ℝ} (f : IsFine (Z.pos ⁻¹' Icc (-b) b) N U) (n : 0 ≤ N) : IsFine univ (N + 4) (bandCells b U) where
  isOpen
    | none => isOpen_lt continuous_const Z.continuous_pos.abs
    | some i => (isOpen_lt Z.continuous_pos.abs continuous_const).inter (f.isOpen i)
  disjoint
    | none, none, h => (h rfl).elim
    | none, some _, _ => disjoint_left.2 fun z x y => lt_asymm (a := b) x y.1
    | some _, none, _ => disjoint_left.2 fun z y x => lt_asymm (a := b) x y.1
    | some _, some _, h => (f.disjoint fun e => h (congrArg some e)).mono inter_subset_right inter_subset_right
  le η p := by
    have : univ ∩ edge (bandCells b U) η ⊆
        Z.pos ⁻¹' Icc (-b) b ∩ edge U η ∪ Z.pos ⁻¹' Metric.closedBall b η ∪ Z.pos ⁻¹' Metric.closedBall (-b) η := by
      rintro z ⟨-, e⟩
      have l {y} (m : y ∈ Metric.ball z η) := (Z.abs_pos_sub_le y z).trans_lt m
      by_contra h
      simp only [mem_union, mem_inter_iff, mem_preimage, mem_Icc, Metric.mem_closedBall, Real.dist_eq, not_or] at h
      obtain ⟨⟨h, h₁⟩, h₂⟩ := h
      by_cases k : -b ≤ Z.pos z ∧ Z.pos z ≤ b
      · exact h ⟨k, fun i s => e (some i) fun y m => ⟨show |Z.pos y| < b by have := l m; clear l h e; grind, s m⟩⟩
      · exact e none fun y m => show b < |Z.pos y| by have := l m; clear l h e; grind
    grw [this, measure_union_le, measure_union_le, f.le η p]
    simp only [Z.volume_preimage_pos measurableSet_closedBall, Real.volume_closedBall]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

variable [Linear Z]

theorem lipschitz : ∃ C ≥ 1, ∀ b x y, |Z.pos x| ≤ b → |Z.pos y| ≤ b → ∀ i j,
    |F.M x i j - F.M y i j| ≤ C * exp (C * b) * dist x y ∧ |F.M x⁻¹ i j - F.M y⁻¹ i j| ≤ C * exp (C * b) * dist x y := by
  obtain ⟨C, p, -, h⟩ := Linear.lipschitz_entries F.M F.continuous
  exact ⟨C, p, fun b x y l m i j => ⟨h b x y l m i j, by simpa using h b x⁻¹ y⁻¹ (by simpa) (by simpa) i j⟩⟩

variable (H : HasNoDiffusionPart P.energy P.ι)
include H

theorem exists_of_eq_zero (poly : F.IsPolynomial P.ι) (a : F.a = 0) : ∃ K, ∀ n, ∃ r, F.IsRounding n r ∧ HasCells P r K := by
  obtain ⟨K, K0, hK⟩ := H.no_legs P.pos_ι
  obtain ⟨C, C1, lip⟩ := lipschitz F
  refine ⟨K, fun n => ?_⟩
  let φ (j : Bool × Fin F.D × Fin F.D) (z : Z) := F.M (bif j.1 then z else z⁻¹) j.2.1 j.2.2
  obtain ⟨m, U, f, small, sat⟩ := exists_grid φ (fun j => (F.continuous.matrix_elem _ _).comp (by cases j.1; exacts [continuous_inv, continuous_id]))
    (Z.isCompact_preimage_pos (isCompact_Icc (a := 0) (b := 1))).isBounded (K := C * exp (C * 2)) (r := (2 ^ (15 * n))⁻¹) (by positivity)
    ((inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans (one_le_mul_of_one_le_of_one_le C1 (one_le_exp (by positivity))))
    fun ⟨s, i, j⟩ x ⟨l, u⟩ y d => by
      have := abs_lt.1 ((Z.abs_pos_sub_le y x).trans_lt d)
      have := lip 2 y x (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) i j
      cases s; exacts [this.2, this.1]
  have inv (i z) {u} (e : F.M u = 1) : z * u ∈ U i ↔ z ∈ U i := by
    have e' : F.M u⁻¹ = 1 := F.M.ker.inv_mem e
    have this (j) : φ j (z * u) = φ j z := by rcases j with ⟨_ | _, _⟩ <;> simp [φ, e, e']
    exact ⟨fun h => sat i _ h _ this, fun h => sat i _ h _ fun j => (this j).symm⟩
  have col (i z t) := inv i z (u := Z.real t) (by simp [F.M_real, a])
  have ae : ∀ᵐ z, ∃ i, z ∈ U i := by
    filter_upwards [ae_all_iff.2 fun k : ℕ => (f.of_colours col (neg_le_self k.cast_nonneg)).ae_mem] with z h
    exact h _ (abs_le.1 (Nat.le_ceil _))
  refine exists_of_cells F f.isOpen f.disjoint ae (fun i y h z k _ => (isClosed_near F n y).closure_subset_iff.2
    (fun z k a b => ⟨(small i y h z k (true, a, b)).le, (small i y h z k (false, a, b)).le⟩) k) fun h ξ ℓ p l => ?_
  have o := Cells.isOpenProfile_strip (Z := Z) p.le ξ (ξ + ℓ)
  have : 0 ≤ log (2 / ℓ) := by linarith [half_le_log l]
  refine (Finset.sum_le_sum fun i _ => hK (U i) h ξ ℓ (f.isOpen i) (col i) (fun z g u => inv i z (poly.eq_one a g u)) p l).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (mass_nonneg (o.onOpen (f.isOpen i)).profile), ← Finset.mul_sum]
  grw [f.sum_mass_le o, Cells.mass_strip (by linarith [l.1])]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem exists_of_ne_zero (a : F.a ≠ 0) : ∃ K : ℝ, ∀ n : ℕ, ∃ r, F.IsRounding n r ∧ HasCells P r (K * (n + 1)) := by
  obtain ⟨K, K0, hK⟩ := H.strip_cells_le
  obtain ⟨C, C1, lip⟩ := lipschitz F
  obtain ⟨A, hA⟩ := Linear.exists_cells Z
  refine ⟨K * (2 * (A + 2 * C + 20) + 1), fun n => ?_⟩
  have nb : (n : ℝ) < n + 1 := lt_add_one _
  have b1 : (1 : ℝ) ≤ n + 1 := by simp
  generalize (n : ℝ) + 1 = b at nb b1
  have le (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]
  obtain ⟨m, U, -, f, -, small⟩ := hA (exp ((2 * C + 15) * b))⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (one_le_exp (by positivity))⟩ 0 b b1
  rw [zero_sub, zero_add] at f small
  replace f : IsFine univ (exp ((A + 2 * C + 20) * b)) (bandCells b U) := (isFine_bandCells f (by positivity)).mono le_rfl <| by
    rw [div_inv_eq_mul, show (A + 2 * C + 20) * b = (A + 5) * b + (2 * C + 15) * b by ring, exp_add]
    grw [← le ((A + 5) * b)]
    nlinarith [one_le_exp (x := (2 * C + 15) * b) (by positivity)]
  refine exists_of_cells F f.isOpen f.disjoint (f.ae_mem.mono fun _ h => h trivial) (fun i y h z k l => ?_) fun h ξ ℓ p l => ?_
  · obtain _ | i := i
    · have : b ≤ |Z.pos z| := closure_lt_subset_le continuous_const Z.continuous_pos.abs k
      have : (1 : ℝ) ≤ F.a := mod_cast Nat.pos_of_ne_zero a
      exfalso; nlinarith
    refine (isClosed_near F n y).closure_subset_iff.2 (fun z k p q => ?_) k
    have : C * exp (C * b) * dist y z ≤ (2 ^ (15 * n))⁻¹ := by
      grw [small i y h.2 z k.2 (abs_le.1 (le_of_lt h.1)), show (2 * C + 15) * b = C * b + C * b + 15 * b by ring, exp_add, exp_add]
      have x : C ≤ exp (C * b) := (le _).trans' (by nlinarith)
      have y : 2 ^ (15 * n) ≤ exp (15 * b) := by grw [exp_one_gt_two.le, ← exp_nat_mul, ← nb.le]; simp
      generalize C * b = s, 15 * b = t at x y
      field_simp; gcongr
    exact (lip b y z (le_of_lt h.1) (le_of_lt k.1) p q).imp this.trans' this.trans'
  · have := hK _ _ 1 h ξ ℓ _ p l (one_le_exp (by positivity)) (f.mono (subset_univ _) le_rfl) (by simp) fun x y => by simp; positivity
    rw [one_mul] at this
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    have l0 := l.1
    have : log (2 * exp ((A + 2 * C + 20) * b) / ℓ) ≤ (2 * (A + 2 * C + 20) + 1) * b * log (2 / ℓ) := by
      rw [mul_div_right_comm, log_mul (by positivity) (by positivity), log_exp]
      have := half_le_log l
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (A + 2 * C + 20) * b by positivity)]
    grw [this]; exact le_of_eq (by ring)

theorem exists_round (poly : F.IsPolynomial P.ι) :
    ∃ (C : ℕ) (r : ℕ → Z → Z), ∀ n, F.IsRounding n (r n) ∧ HasCells P (r n) (C * (1 + F.a * n)) := by
  by_cases a : F.a = 0
  · choose K r x y using exists_of_eq_zero F H poly a
    exact ⟨⌈K⌉₊, r, fun n => ⟨x n, (y n).mono (by simp [a, Nat.le_ceil])⟩⟩
  · choose K r x y using exists_of_ne_zero F H a
    have : (1 : ℝ) ≤ F.a := mod_cast Nat.pos_of_ne_zero a
    exact ⟨⌈K⌉₊, r, fun n => ⟨x n, (y n).mono (by grw [← this, one_mul, add_comm]; gcongr; exact Nat.le_ceil K)⟩⟩

end Cheapness
end FiniteCoverTheory.Isolation
