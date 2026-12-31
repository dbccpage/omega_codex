import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.EstimateAtPrime


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Gh
open Finset
section
variable {𝓛 : Finset Nat.Primes} {e e' : ℝ} {f g : Nat.Primes → ℝ}
def PrimeAverageBound (𝓛 : Finset Nat.Primes) (e : ℝ) (f : Nat.Primes → ℝ) : Prop := ∑ q ∈ 𝓛, f q ≤ e * 𝓛.card
theorem PrimeAverageBound.add (a : PrimeAverageBound 𝓛 e f) (b : PrimeAverageBound 𝓛 e' g) : PrimeAverageBound 𝓛 (e + e') fun q => f q + g q := by
  rw [PrimeAverageBound, sum_add_distrib, add_mul]; exact add_le_add a b
theorem PrimeAverageBound.mul (a : PrimeAverageBound 𝓛 e f) {c : ℝ} (h : 0 ≤ c) : PrimeAverageBound 𝓛 (c * e) fun q => c * f q := by
  rw [PrimeAverageBound, ← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left a h
theorem average_const₂ (c : ℝ) : PrimeAverageBound 𝓛 c fun _ => c := by simp [PrimeAverageBound, mul_comm]
theorem primeAverageBound_sum {n : ℕ} {e : ℕ → ℝ} {f : ℕ → Nat.Primes → ℝ} (h : ∀ i < n, PrimeAverageBound 𝓛 (e i) (f i)) :
    PrimeAverageBound 𝓛 (∑ i ∈ range n, e i) fun q => ∑ i ∈ range n, f i q := by
  rw [PrimeAverageBound, sum_comm, sum_mul]; exact sum_le_sum fun i l => h i (mem_range.1 l)
theorem PrimeAverageBound.mono (a : PrimeAverageBound 𝓛 e f) (h : ∀ q ∈ 𝓛, g q ≤ f q) (l : e ≤ e') : PrimeAverageBound 𝓛 e' g :=
  ((sum_le_sum h).trans a).trans (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))
theorem PrimeAverageBound.le (a : PrimeAverageBound 𝓛 e f) (n : 𝓛.Nonempty) (h : ∀ q ∈ 𝓛, e' ≤ f q) : e' ≤ e := by
  have := a.mono h le_rfl
  rw [PrimeAverageBound, sum_const, nsmul_eq_mul, mul_comm] at this
  exact le_of_mul_le_mul_right this (Nat.cast_pos.2 n.card_pos)
theorem PrimeAverageBound.sq (a : PrimeAverageBound 𝓛 (e ^ 2) fun q => f q ^ 2) (h : 0 < e) : PrimeAverageBound 𝓛 e f :=
  ((a.mul (c := (2 * e)⁻¹) (by positivity)).add (average_const₂ (e / 2))).mono (fun q _ => by
    rw [← sub_le_iff_le_add, le_inv_mul_iff₀ (by positivity)]; nlinarith [sq_nonneg (f q - e)]) (le_of_eq (by field_simp; ring))
theorem PrimeAverageBound.rt (a : PrimeAverageBound 𝓛 (e ^ 2) f) (h : 0 < e) (p : ∀ q, 0 ≤ f q) : PrimeAverageBound 𝓛 e fun q => √(f q) :=
  PrimeAverageBound.sq (a.mono (fun q _ => (Real.sq_sqrt (p q)).le) le_rfl) h
theorem average_le_one_of_le_card {H : ℝ} (m : HasTotalWeightAtMost H f) (p : ∀ q, 0 ≤ f q) (h7 : ∀ q ∈ 𝓛, 7 ≤ q.1) (h : H ≤ 𝓛.card) : PrimeAverageBound 𝓛 (1 ^ 2) f :=
  ((sum_le_sum fun q a => le_mul_of_one_le_left (p q) ((Real.le_log_iff_exp_le (Nat.cast_pos.2 q.2.pos)).2
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by linarith [h7 q a] : 3 ≤ q.1))))).trans (m 𝓛)).trans (by simpa using h)
theorem dist_reduction_singleJetSum_le_on_average {A : Arith} {w} {𝒮 : PrimeJetSystems A w} {a b j V y} (h : ReadsInMean 𝒮 𝓛 a b j V (e ^ 2) y) (e0 : 0 < e) : ∃ φ, PrimeAverageBound 𝓛 e φ ∧ ∀ q ∈ 𝓛, ∀ h E, JetTheory.Unif E →
    pr (fun ω => E ω ≠ JetTheory.rs _ V ω) ≤ (q.1 : ℝ)⁻¹ → dist (A.reduceFiltration q y) (z1 (𝒮 q h).1 a b j E) ≤ φ q :=
  let ⟨_, p, s, k⟩ := h; ⟨_, PrimeAverageBound.rt s e0 p, fun q a h E u m => Real.le_sqrt_of_sq_le (k q a h E u m)⟩
end
variable {A : Arith} {dg : Degree A} {C : ℕ} (k : HeightReductionLaws dg C)
def DegreeNameCondition (dg : Degree A) (I : Finset Name) (y : A.M.F) : Prop := ∀ᶠ R in atTop, Lo dg I R R y
include k
theorem one_le : 1 ≤ C := by
  refine Nat.pos_of_ne_zero fun e => ?_
  obtain ⟨x, ⟨a, b, -⟩, -⟩ := k.lo_sum ∅ 1 2 0 0 le_rfl (by norm_num) le_rfl (by simp)
  simp only [e, pow_zero, Nat.floor_one, Nat.cast_one] at a b
  have := congrArg lg (Set.encard_le_one_iff.1 a _ _ ⟨_, b.1 _ le_rfl⟩ ⟨2, b.2 _ one_lt_two⟩)
  exact one_ne_zero (A.mass.symm.trans (this.trans length_bot₂))
theorem wo {I I' H R y} (h : Lo dg I H R y) (l : I ⊆ I') : DegreeNameCondition dg I' y :=
  (eventually_ge_atTop (max H R)).mono fun _ a => k.lo_mono _ _ _ _ _ _ _ l (le_of_max_le_left a) (le_of_max_le_right a) h
theorem wordOn_boxSum {I} {u : ℕ → A.M.F} {n} (h : ∀ i < n, DegreeNameCondition dg I (u i)) : DegreeNameCondition dg I (JetTheory.boxSum u n) := by
  induction n with
  | zero =>
    obtain ⟨y, a, -⟩ := k.lo_F I 3 (fun _ => ()) le_rfl fun _ _ _ => rfl
    exact wo k (HCone.zero_smul y ▸ k.lo_smul _ _ _ 0 y (by norm_num) zero_le_one a) le_rfl
  | succ n ih =>
    obtain ⟨R, ⟨a, b⟩, c⟩ := (((ih fun i l => h i (by omega)).and (h n n.lt_succ_self)).and (eventually_ge_atTop 2)).exists
    exact wo k (k.lo_box _ _ _ _ _ c (by linarith) a b).1 le_rfl
theorem inner_eq_mean_mul_mean_of_disjoint {I I' y y'} (d : Disjoint I I') (h : DegreeNameCondition dg I y) (h' : DegreeNameCondition dg I' y') : ip y y' = y.mean * y'.mean :=
  let ⟨_, a, b⟩ := (h.and h').exists; k.orth _ _ _ _ _ _ d a b
omit k in
theorem mean_boxSum_eq_zero {u : ℕ → A.M.F} {n} (h : ∀ i < n, (u i).mean = 0) : (JetTheory.boxSum u n).mean = 0 := by
  induction n with
  | zero => exact Fil.mean_zero
  | succ n ih => rw [JetTheory.boxSum, Fil.mean_box, ih fun i l => h i (by omega), h n n.lt_succ_self, add_zero]
section
variable {N : ℕ → Finset Name} (d : Pairwise fun i k => Disjoint (N i) (N k)) {Y : ℕ → A.M.F} (h : ∀ i, DegreeNameCondition dg (N i) (Y i)) (m : ∀ i, (Y (i + 1)).mean = 0)
include d h m
theorem nrm_S (n) : nrm (JetTheory.boxSum Y n) ^ 2 = ∑ i ∈ range n, nrm (Y i) ^ 2 := by
  induction n with
  | zero => simp [JetTheory.boxSum]
  | succ n ih =>
    rw [JetTheory.boxSum, nrm_box_sq, ih, sum_range_succ, add_eq_left]
    cases n with
    | zero => simp [JetTheory.boxSum]
    | succ n =>
      rw [inner_eq_mean_mul_mean_of_disjoint k (I := (range (n + 1)).biUnion N) ((disjoint_biUnion_left _ _ _).2 fun i l => d (mem_range.1 l).ne)
        (wordOn_boxSum k fun i l => wo k (h i).exists.choose_spec (subset_biUnion_of_mem N (mem_range.2 l))) (h _), m, mul_zero, mul_zero]
theorem inner_le_inner_boxSum {n i z} (l : i < n) (a : DegreeNameCondition dg (N i) z) (b : i = 0 ∨ z.mean = 0) : ip z (Y i) ≤ ip z (JetTheory.boxSum Y n) := by
  refine le_trans (le_of_eq (sum_eq_single_of_mem (f := fun i => ip z (Y i)) i (mem_range.2 l) fun r _ e => ?_).symm) (JetTheory.sum_inner_le_inner_boxSum z Y n)
  rw [inner_eq_mean_mul_mean_of_disjoint k (d e.symm) a (h r)]
  rcases b with rfl | b
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero e; rw [m, mul_zero]
  · rw [b, zero_mul]
end
omit k
variable {β β' : ℕ} (f : CompanionConfiguration β β')
def bz (β β' : ℕ) : ℕ → ℕ
  | 0 => β
  | _ + 1 => β'
def lz : ℕ → ℕ
  | 0 => f.l
  | i + 1 => (f.B i).lY
def Vz (i : ℕ) : NameSampleSpace → ℤ := iv (coord (bz β β' i) (lz f i))
theorem companionName_mem : ∀ i, nm (bz β β' i) (lz f i) ∈ f.I i
  | 0 => f.mem₀
  | i + 1 => f.mem i
theorem companionName_inj {i r} (e : nm (bz β β' i) (lz f i) = nm (bz β β' r) (lz f r)) : i = r :=
  by_contra fun n => disjoint_left.1 (f.disj n) (companionName_mem f i) (e ▸ companionName_mem f r)
theorem hat_all (J m : ℕ) [NeZero m] {q : ℕ} (q2 : 2 ≤ q) (h : q * m ≤ β') (h' : β' ≤ β) {I : Fintype (Fin (J + 1) → ZMod m)} :
    ∃ E : Fin (J + 1) → NameSampleSpace → ZMod m, JetTheory.Unif (fun ω α => E α ω) ∧ ∀ α, pr (fun ω => E α ω ≠ JetTheory.rs m (Vz f α) ω) ≤ (q : ℝ)⁻¹ := by
  have m0 := NeZero.pos m
  have b : ∀ i, q * m ≤ bz β β' i := fun i => by cases i; exacts [h.trans h', h]
  have b2 : ∀ i, 2 ≤ bz β β' i := fun i => le_trans (by nlinarith) (b i)
  have : ∀ i, NeZero (bz β β' i) := fun i => ⟨by have := b2 i; omega⟩
  have u := unif_coords (σ := Fin (J + 1)) (β := fun α => bz β β' α) (fun α => b2 α) (l := fun α => lz f α) fun _ _ e => Fin.ext (companionName_inj f e)
  obtain ⟨E, a, -, c⟩ := hats m u (Vars.indep_const u.1) fun α => le_trans (by nlinarith) (b α)
  refine ⟨E, by convert a, fun α => (c α).trans ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.2 (by linarith [b2 α])), le_inv_mul_iff₀ (Nat.cast_pos.2 (by omega))]
  exact_mod_cast b α
theorem wrap (h2 : 2 ≤ β') (h' : β' ≤ β) (r s i : ℕ) :
    pr (fun ω => variableMap₂ ((f.B r).g s) (Vz f i) ω ≠ Vz f i ω + if i = 0 then s * Vz f (r + 1) ω else 0) ≤ s * β' / β := by
  have : NeZero β := ⟨by omega⟩
  have : NeZero β' := ⟨by omega⟩
  cases i with
  | zero =>
    obtain ⟨a, -, c⟩ := unif_pair_iff.1 ((f.B r).unif (h2.trans h') h2)
    have := JetTheory.prob_wrap_le a (V := fun ω => s * iv (f.B r).Y ω) (c.mono (fun _ _ e => e) fun _ _ e => by simp only [iv, e]) (m := s * β') fun ω => by
      simp only [iv, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]; gcongr; exact (ZMod.val_lt _).le
    rw [← (f.B r).gX] at this
    simp only [Box.X, f.lX] at this
    exact this
  | succ i =>
    have e : variableMap₂ ((f.B r).g s) (coord β' (f.B i).lY) = coord β' (f.B i).lY := by
      rcases eq_or_ne i r with rfl | n
      · exact (f.B i).shiftCoordSnd s
      refine Renaming.varMove_eq_of_disjoint ((f.B r).ren s) (J := {_}) (disjoint_singleton_right.2 fun a => ?_) (Vars.dependsOn_coord _ _)
      rw [f.lX, mem_insert, mem_singleton] at a
      exact a.elim (fun a => i.succ_ne_zero (companionName_inj f (i := i + 1) (r := 0) a)) fun a => n (Nat.succ_injective (companionName_inj f (i := i + 1) (r := r + 1) a))
    have e' : variableMap₂ ((f.B r).g s) (Vz f (i + 1)) = Vz f (i + 1) := congrArg iv e
    simp only [e', i.succ_ne_zero, if_false, add_zero, ne_eq, not_true, pr, Set.setOf_false, MeasureTheory.measureReal_empty]
    positivity
end Gh

end JetModuleSystems.U
