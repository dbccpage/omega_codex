import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.Pencil
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.NearlyIsomorphicTuples
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.UniformApproximateHomomorphism

namespace GaussianCohomology.Angles.Exact

open Filter Topology Function RamanujanBound GaussianFoundations.Laurent FormsAsCovers.Hall
open GaussianFoundations (Site)

variable {R ι : Type} [OpField R] [Fintype ι] {S : Set Site}

theorem exists_reflexive_off (c : S.Countable) {x : R} (l : Lies Sᶜ x) : ∃ d, Lies Sᶜ d ∧ d * x * d = d ∧ x * d * x = x := by
  obtain ⟨e, h⟩ := exists_onto_compl c
  obtain ⟨x, rfl⟩ := (range_copy e).ge (h ▸ l)
  obtain ⟨d, a, b⟩ := exists_reflexive x
  exact ⟨_, h ▸ lies_copyAlong e d, by simp only [← map_mul, a, b, and_self]⟩

theorem norm_pivot {x d : R} (h : d * x * d = d) : ‖x‖ = ‖d‖ + ‖x - x * d * x‖ := by
  simpa [mrank_unique, Matrix.mul_apply] using isMatrixRank_mrank.pivot (.of fun _ _ : Unit => x) (z := .of fun _ _ => d) (by ext; simpa [Matrix.mul_apply])

theorem exists_near_isUnit (x : R) : ∃ u : Rˣ, ‖u - x‖ ≤ 1 - ‖x‖ := by
  obtain ⟨d, h, k⟩ := exists_reflexive x
  have i : x * d * (x * d) = x * d := by rw [← mul_assoc, h]
  have n : ‖1 - d * x‖ = 1 - ‖x‖ := by rw [rank_one_sub (by rw [← mul_assoc, k]), Neumann.quasi_mul h]
  obtain ⟨a, b, e⟩ := Neumann.exists_factor (x := 1 - x * d) (y := 1 - d * x) (by rw [n, rank_one_sub i, Neumann.mul_quasi h])
  have : (x + a * (1 - d * x)) * (d + (1 - d * x) * b) = 1 := by linear_combination (norm := noncomm_ring) e - h * b + a * k * (x * b - 1)
  obtain ⟨u, w⟩ := isUnit_iff_rank.2 ((Neumann.le_one _).antisymm (le_of_eq_of_le (by rw [this, norm_one]) (rank_mul_le_left (x + a * (1 - d * x)) (d + (1 - d * x) * b))))
  exact ⟨u, by rw [w, add_sub_cancel_left, ← n]; apply rank_mul_le_right⟩

def IsNull (y : ι → R) : Prop := ∀ i j, y i * y j = 0

section

variable {y a b : ι → R} (l : ∀ i, Lies S (y i))
include l

theorem sum_mul_off {x : R} (h : Lies Sᶜ x) : (∑ i, a i * y i) * x = ∑ i, a i * x * y i := by
  simp only [Finset.sum_mul, fun i => (Apart.commute ⟨S, l i, h⟩).right_comm]

theorem IsNull.mul (n : IsNull y) (h : ∀ i, Lies Sᶜ (b i)) : (∑ i, a i * y i) * ∑ i, b i * y i = 0 := by
  simp only [Finset.mul_sum, ← mul_assoc, sum_mul_off l (h _)]; simp [Finset.sum_mul, mul_assoc, n _ _]

theorem IsNull.norm_add (n : IsNull y) {x d : R} (h : ∀ i, Lies Sᶜ (a i)) (lx : Lies Sᶜ x) (ld : Lies Sᶜ d) (e : d * x * d = d) (e' : x * d * x = x) :
    ‖x + ∑ i, a i * y i‖ = ‖d‖ + ‖dot (fun i => (1 - x * d) * a i * (1 - d * x)) y‖ := by
  have z : (∑ i, a i * y i) * d * ∑ i, a i * y i = 0 := by rw [sum_mul_off l ld, n.mul l h]
  have lq := (lying R Sᶜ).sub_mem (one_mem _) (mul_mem ld lx)
  rw [norm_dot, pencilRank_apart (fun _ _ i => (lying R Sᶜ).mul_mem (mul_mem (sub_mem (one_mem _) (mul_mem lx ld)) (h i)) lq) l, mrank_unique, Matrix.of_apply,
    ← sum_mul_off l lq]
  simp only [mul_assoc (1 - x * d) (a _), ← Finset.mul_sum]
  generalize ∑ i, a i * y i = N at z
  have u : IsUnit (1 - N * d) := IsNilpotent.isUnit_one_sub ⟨2, by rw [sq, ← mul_assoc, z, zero_mul]⟩
  have z' (w) : w * N * d * N = 0 := by simpa [mul_assoc] using congr(w * $z)
  have k (w) : w * d * x * d = w * d := by simpa [mul_assoc] using congr(w * $e)
  rw [norm_pivot (d := d * (1 - N * d)), rank_mul_unit u]
  · congr 2; simp [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, z, z', e']; abel
  · simp [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, z', e, k]

end

theorem lookAlike {z : Bool → ι → R} (c : S.Countable) (l : ∀ b i, Lies S (z b i)) (null : ∀ b, IsNull (z b)) (same : ∀ a, ‖dot a (z true)‖ = ‖dot a (z false)‖) :
    AgreeOverSubfield (.id R) S z := fun I g apart f m π π' => by
  classical
  have step (π n b) : ‖f (update π n b)‖ = ‖f (update π n false)‖ := by
    have l' (b i) := (l b i).image (g n)
    have null' (b) : IsNull (g n • z b ·) := fun i j => by simp [← smul_mul', null b i j]
    obtain ⟨x, a, e⟩ : ∃ (x : lying R (g n '' S)ᶜ) (a : ι → lying R (g n '' S)ᶜ), ∀ b, f (update π n b) = x + ∑ i, a i * g n • z b i := by
      induction m using Subring.closure_induction with
      | mem f m =>
        obtain ⟨x, h, rfl⟩ | ⟨k, i, rfl⟩ := m
        · exact ⟨⟨x, h.mono (Set.compl_subset_compl.2 (Set.subset_iUnion (g · '' S) n))⟩, 0, by simp⟩
        obtain rfl | d := eq_or_ne k n
        · exact ⟨0, fun j => if j = i then 1 else 0, by simp [apply_ite Subtype.val]⟩
        · exact ⟨⟨_, ((l (π k) i).image (g k)).mono (apart d).subset_compl_right⟩, 0, by simp [d]⟩
      | zero => exact ⟨0, 0, by simp⟩
      | one => exact ⟨1, 0, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨⟨x, a, p⟩, x', a', q⟩ := And.intro p q
        exact ⟨x + x', a + a', fun b => by simp [p, q, add_mul, Finset.sum_add_distrib, add_add_add_comm]⟩
      | neg _ _ p => obtain ⟨x, a, p⟩ := p; exact ⟨-x, -a, fun b => by simp [p, add_comm]⟩
      | mul _ _ _ _ p q =>
        obtain ⟨⟨x, a, p⟩, x', a', q⟩ := And.intro p q
        refine ⟨x * x', fun i => a i * x' + x * a' i, fun b => ?_⟩
        rw [Pi.mul_apply, p, q, mul_add, add_mul, add_mul, (null' b).mul (l' b) fun i => (a' i).2, sum_mul_off (l' b) x'.2]
        simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]
    obtain ⟨d, ld, u, v⟩ := exists_reflexive_off (c.image (g n)) x.2
    simp only [e, fun b => (null' b).norm_add (l' b) (fun i => (a i).2) x.2 ld u v]
    simp only [← copy_perm, norm_dot, pencilRank_right] at same ⊢
    cases b; exacts [rfl, congrArg _ (same _)]
  obtain ⟨s, h⟩ : ∃ s : Finset I, f (s.piecewise π' π) = f π' := Eventually.exists (f := atTop) <| by
    clear step
    induction m using Subring.closure_induction with
    | mem f m =>
      obtain ⟨x, h, rfl⟩ | ⟨k, i, rfl⟩ := m
      exacts [.of_forall fun _ => rfl, (eventually_ge_atTop {k}).mono (by simp +contextual)]
    | zero | one => exact .of_forall fun _ => rfl
    | add _ _ _ _ p q | mul _ _ _ _ p q => exact (p.and q).mono (by simp +contextual)
    | neg _ _ p => exact p.mono (by simp)
  rw [← h]; clear h
  induction s using Finset.induction with
  | empty => simp
  | insert n s _ h => rw [Finset.piecewise_insert, step, ← step _ n (s.piecewise π' π n), update_eq_self, h]

variable [IsHard (lin R)]

variable (R ι) in
theorem exists_modulus {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, ∀ y z : ι → R, IsNull y → IsNull z → (∀ a, |‖dot a y‖ - ‖dot a z‖| ≤ δ) →
    ∃ u : Rˣ, ∀ i, ‖u * y i * ↑u⁻¹ - z i‖ ≤ ε := by
  by_contra! h
  choose y z ny nz near far using fun n : ℕ => h _ (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨K, _, _, π, onto, smul, lim⟩ := FormsAsCovers.Hall.Angles.exists_hard_ultrapower R
  obtain ⟨φ, all⟩ : ∃ φ : K →ₒ Op (lin K), Surjective φ := ⟨toOp K, fun x => ⟨GaussianFoundations.Laurent.ofOp K x, by simp⟩⟩
  have nearIso := fun S z => AgreeOverSubfield.nearIso (J := ι) (η := ε / 4) (i := .id (Op (lin K))) (S := S) (z := z)
  have copy (e x) : copyAlong e (φ (π x)) = φ (π fun n => copyAlong e (x n)) := by
    obtain ⟨S, c, l⟩ := exists_lies (x, φ (π x))
    obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
    simp only [copyAlong_eq (lies_prod.1 l).2 h, fun n => copyAlong_eq ((lies_prod.1 l).1.apply n) h]
    rw [← map_smul, ← smul]; rfl
  let w (b : Bool) (i) := φ (π (cond b y z · i))
  obtain ⟨S, c, l⟩ := exists_lies w
  replace l (b i) := (l.apply b).apply i
  obtain ⟨θ, -, h⟩ := nearIso S w (lookAlike c l (fun b i j => by
    rw [← map_mul, ← map_mul, ← map_zero φ, ← map_zero π]; congr 2; ext n; cases b; exacts [nz n i j, ny n i j]) fun a => by
      obtain ⟨a, rfl⟩ := (all.comp onto).comp_left a
      have t (b) : Tendsto (fun n => ‖dot (a · n) (cond b y z n)‖) (hyperfilter ℕ) (𝓝 ‖dot ((φ ∘ π) ∘ a) (w b)‖) := by
        convert lim fun n => dot (a · n) (cond b y z n) using 2
        simp only [dot, odds, evens, comp_apply, w, copy, ← map_mul, ← map_sum]
        exact (φ.rank_map _).trans (by congr 2; ext; simp)
      exact Eq.symm <| tendsto_nhds_unique (t false) <| (t true).congr_dist ((squeeze_zero (fun _ => dist_nonneg) (fun n => near n _)
        tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop)) c l (by positivity)
  obtain ⟨θ, rfl⟩ := all.comp onto θ
  have t := (((lim θ).const_sub 1).const_mul 2).add (tendsto_finsetSum .univ fun i _ => lim (θ * (y · i) - (z · i) * θ))
  obtain ⟨n, h⟩ := (t.eventually_le_const (u := ε) (by
    have one : ‖(1 : Op (lin K))‖ = 1 := IsRank.one
    have : ∑ i, ‖π (θ * (y · i) - (z · i) * θ)‖ = ∑ i, ‖(φ ∘ π) θ * w true i - w false i * (φ ∘ π) θ‖ :=
      Finset.sum_congr rfl fun i _ => (φ.rank_map _).symm.trans (by simp only [map_sub, map_mul]; rfl)
    have k : ‖(φ ∘ π) θ‖ = ‖π θ‖ := φ.rank_map _
    linarith)).exists
  obtain ⟨u, k⟩ := exists_near_isUnit (θ n)
  obtain ⟨i, far⟩ := far n u
  rw [← rank_mul_unit u.isUnit, sub_mul, Units.inv_mul_cancel_right,
    show u * y n i - z n i * u = (u - θ n) * y n i - z n i * (u - θ n) + (θ n * y n i - z n i * θ n) by noncomm_ring] at far
  grw [norm_add_le, norm_sub_le, rank_mul_le_left, rank_mul_le_right] at far
  have := Finset.single_le_sum (f := fun i => ‖θ n * y n i - z n i * θ n‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  simp only [Pi.sub_apply, Pi.mul_apply] at h this; linarith

theorem exists_limit {g : ∀ {p q : Type} [Fintype p] [Fintype q], (p → q → ι → R) → ℝ}
    (h : ∀ η > 0, ∃ y, ∀ (p q : Type) [Fintype p] [Fintype q] (A : p → q → _), |pencilRank A y - g A| ≤ η * (Fintype.card p + Fintype.card q)) :
    ∃ y, ∀ {p q : Type} [Fintype p] [Fintype q] (A : p → q → _), g A = 2 * pencilRank A y := by
  choose δ pos conj using fun n : ℕ => exists_modulus R ι (ε := 2⁻¹ ^ n) (by positivity)
  let η (n : ℕ) := min (1 / (n + 1 : ℝ)) (min (δ n / 2) (δ (n - 1) / 2))
  let Near (n) (y) := IsNull y ∧ ∀ (p q : Type) [Fintype p] [Fintype q] (A : p → q → _), |2 * pencilRank A y - g A| ≤ η n * (Fintype.card p + Fintype.card q)
  have ex (n) : ∃ y, Near n y := by
    obtain ⟨y, h⟩ := h (η n) (lt_min Nat.one_div_pos_of_nat (lt_min (half_pos (pos _)) (half_pos (pos _))))
    obtain ⟨E, -, u, -⟩ := exists_units Bool R Set.countable_empty
    have l (a b c d) : ‖E a d‖ ≤ ‖E b c‖ := by simpa [u.mul] using rank_mul_le_mid (E a b) (E b c) (E c d)
    have : 2 * ‖E true false‖ = 1 := by
      simpa [(l true true true false).antisymm (l ..)] using u.norm_corner (fun _ _ => Commute.one_right _) true
    exact ⟨fun i => odds (E true false) * evens (y i), fun i j => by simp [tensor_mul, u.mul], by simpa only [pencilRank_spectator, ← mul_assoc, this, one_mul]⟩
  have step (n y) (a : Near n y) : ∃ z, Near (n + 1) z ∧ dist y z ≤ 1 * 2⁻¹ ^ n := by
    obtain ⟨z, b⟩ := ex (n + 1)
    obtain ⟨u, l⟩ := conj n z y b.1 a.1 fun x => by
      have p := a.2 Unit Unit fun _ _ => x
      have q := b.2 Unit Unit fun _ _ => x
      have : η n ≤ δ n / 2 ∧ η (n + 1) ≤ δ n / 2 := by simp [η]
      simp only [norm_dot, abs_le, Fintype.card_unit, Nat.cast_one] at p q ⊢; constructor <;> linarith
    exact ⟨fun i => u * z i * ↑u⁻¹, ⟨fun i j => by simpa [mul_assoc] using congr(u * $(b.1 i j) * ↑u⁻¹), by simpa only [pencilRank_conj] using b.2⟩,
      (dist_pi_le_iff (by positivity)).2 (by simpa only [dist_eq_norm', one_mul])⟩
  choose! next good near using step
  let y (n : ℕ) : ι → R := n.rec (ex 0).choose next
  have all (n) : Near n (y n) := n.rec (ex 0).choose_spec fun n => good n _
  obtain ⟨z, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := y) 2⁻¹ 1 two_inv_lt_one fun n => near n _ (all n))
  refine ⟨z, fun {p q} _ _ A => tendsto_nhds_unique tendsto_const_nhds (((((continuous_pencilRank A).tendsto z).comp t).const_mul 2).congr_dist ?_)⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ((all n).2 p q A).trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))) ?_
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Fintype.card p + Fintype.card q : ℝ)

end GaussianCohomology.Angles.Exact
