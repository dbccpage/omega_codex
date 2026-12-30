import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.ShortestVectorDivisor
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Main
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Entry Grand.Limit Grand.𝔸 Set Real Filter Topology
variable {n : ℕ} {P : Type} [Divisors P] {w R : ℝ}

theorem exists_atoms (c : Chain n) (N : Window) (hw : 0 < w) :
    ∃ A : Atoms c N, ∀ t < A.stop w, c.modulusChangeTime N.mod 1 (t - c.z * log N.mod) ≤ stopTime c (w / N.mod) := by
  have pos : (0 : ℝ) < N.mod := mod_cast NeZero.pos _
  unfold stopTime
  generalize Classical.arbitrary (Atoms c (.int 1)) = B
  obtain s | p := z_cases c
  · refine ⟨Classical.arbitrary _, fun t l => ?_⟩
    obtain ⟨a, -, m⟩ := ((Classical.arbitrary (Atoms c N)).le_stop hw).1 le_rfl
    rw [s, zero_mul, sub_zero]
    refine (B.le_stop (by positivity)).2 ⟨fun _ k => c.isLowerSet_times 1 (le_of_lt k) (c.timeChange_mem_times _ 1 (a l)), by rw [spread_of_sharp s]; positivity,
      (B.misses_of_sharp s).2 fun r lt _ v mem fin short => ?_⟩
    have mem := c.group_mono 1 lt.le mem
    rw [c.group_timeChange _ 1 (a l)] at mem
    have := (Atoms.misses_of_sharp _ s).1 m t l (a l) _ (nsmul_mem mem N.mod) ?_ ?_
    · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at this; simpa [NeZero.ne] using this
    · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (NeZero.ne _)]; simpa [NeZero.ne] using fin
    · grw [map_nsmul, norm_nsmul_le, short, mul_div_cancel₀ _ pos.ne']
  obtain ⟨j, b, e, h, H, H'⟩ := B.blurred p
  refine ⟨.ofBlurred h N, fun t l => ?_⟩
  obtain ⟨-, sp, m⟩ := (Atoms.le_stop _ hw).1 l.le
  rw [(Atoms.ofBlurred h N).misses_of_blurred (b := b) p (.refl _) (fun _ => rfl) fun _ => quad_eq_exp h _] at m
  rw [c.timeChange_eq_of_z_pos _ 1 p]
  refine (B.le_stop (by positivity)).2 ⟨by simp [c.times_of_z_pos 1 p], ?_, (B.misses_of_blurred p e H H').2 fun v ne short => ?_⟩
  · grw [sub_eq_add_neg, ← mul_neg, ← log_inv, spread_add p (by positivity), sp, inv_mul_eq_div]
  have := m v ne
  have quad (a : ℝ) (u) : b.quad (a • u) = a ^ 2 * b.quad u := by
    obtain ⟨ρ, e⟩ := exists_root b.toBallForms
    simp [e, norm_smul, mul_pow]
  rw [show (fun i => (N.mod : ℝ) * v i) = (N.mod : ℝ) • fun i => (v i : ℝ) from rfl, map_smul, quad, norm_smul, norm_of_nonneg pos.le] at this
  simp only [Nat.cast_one, one_mul] at short ⊢
  rw [show 2 * (t - c.z * log N.mod) / c.z = 2 * t / c.z - log (N.mod ^ 2) by rw [log_pow]; push_cast; field_simp, exp_sub, exp_log (by positivity)]
  exact (div_le_iff₀' (by positivity)).2 (this ((le_div_iff₀' pos).1 short))

theorem exists_atom {c : Chain n} {N} (A : Atoms c N) (hw : 0 < w) (l : w ≤ R) (lt : A.stop R < A.stop w) :
    ∃ a ≠ 0, (A.addr a).2 = 0 ∧ ‖(A.addr a).1‖ ∈ Icc w R ∧ A.time a = A.stop R := by
  obtain ⟨times, sp, m⟩ := (A.le_stop hw).1 le_rfl
  obtain h | h | ⟨a, ne, ⟨cell, near⟩, e⟩ := A.stop_cases (hw.trans_le l)
  · exact (h (times lt)).elim
  · obtain s | p := z_cases c
    · linarith [spread_of_sharp s (A.stop R)]
    rw [spread_eq c _ (A.stop R), h] at sp
    nlinarith [one_lt_exp_iff.2 (div_pos (sub_pos.2 lt) p)]
  exact ⟨a, ne, cell, ⟨le_of_not_ge fun k => lt.not_ge (e ▸ m a ne ⟨cell, by simpa⟩), by simpa using near⟩, e⟩

theorem Short.le_half {c : P → Chain n} {D} (s : Short c R D) (U : HasUnits c) : ∃ w > 0, ∃ K, IsCompact K ∧ 0 ∉ K ∧ ∃ g : Test (Fin n) ℝ,
    (∀ x, g x ∈ Icc 0 1) ∧ Function.support g ⊆ K ∧ ∃ C ≥ 0, ∃ C' ≥ 0, ∀ p, D p ≤ C * half (c p) w g + C' * (c p).z := by
  obtain ⟨N, w, ⟨hw, l⟩, C, hC, s⟩ := s
  have pos : (0 : ℝ) < N.mod := mod_cast NeZero.pos _
  have hw' := div_pos hw pos
  let K (a b : ℝ) : Set (Fin n → 𝔸) := Chain.box b N.mod ∩ {x | a ≤ ‖real x‖}
  have compact (a b) : IsCompact (K a b) := (Chain.isCompact_box ..).inter_right (isClosed_le continuous_const continuous_real.norm)
  obtain ⟨φ, one, mem, -, sub⟩ := Test.exists_plateau (compact w R) ((isOpen_Ioo (a := w / 2) (b := R + 1)).preimage continuous_real.norm)
    fun x m => ⟨(half_lt_self hw).trans_le m.2, m.1.1.trans_lt (lt_add_one R)⟩
  set g := bump (φ.slice 0) N.mod 0
  have value (x) : g x = 0 ∨ finite x ∈ lattice (Fin n) N.mod ∧ g x = φ (vec (real x) 0) := by
    by_cases m : finite x ∈ lattice (Fin n) N.mod
    · exact .inr ⟨m, (bump_of_mem (by simpa)).trans (by simp)⟩
    · exact .inl (bump_of_notMem (by simpa))
  have mem (x) : g x ∈ Icc 0 1 := by obtain e | ⟨-, e⟩ := value x <;> simp [e, mem]
  have supp : Function.support g ⊆ K (w / 2) (R + 1) := fun x ne => by
    obtain ⟨m, e⟩ := (value x).resolve_left ne
    have : ‖real x‖ ∈ Ioo (w / 2) (R + 1) := by simpa using sub (subset_tsupport φ (e.symm.trans_ne ne))
    exact ⟨⟨this.2.le, m⟩, this.1.le⟩
  have out : 0 ∉ K (w / 2) (R + 1) := fun m => (half_pos hw).not_ge (by simpa using m.2)
  have zero : g 0 = 0 := Function.notMem_support.1 (mt (supp ·) out)
  obtain ⟨C₁, h₁, sum⟩ := Half.exists_before_sub hw (fits_bump N (φ.slice 0))
  obtain ⟨C₂, cut⟩ := (isCut (Half.dim_ne_zero c) hw').stop_le
  have log := log_natCast_nonneg N.mod
  refine ⟨_, hw', _, compact _ _, out, g, mem, supp, C, hC, C * (C₁ + |C₂| + Real.log N.mod + 1), by positivity, fun p => ?_⟩
  obtain ⟨A, early⟩ := exists_atoms (c p) N hw
  have z := (c p).z_nonneg
  have nonneg := half_nonneg (w := w / N.mod) (c p) (fun x => (mem x).1) zero
  suffices A.stop w - A.stop R ≤ half (c p) (w / N.mod) g + (C₁ + |C₂| + Real.log N.mod) * (c p).z by
    grw [s p A, max_le this (by positivity)]; exact le_of_eq (by ring)
  obtain le | lt := le_or_gt (A.stop w) (A.stop R)
  · exact (sub_nonpos.2 le).trans (by positivity)
  obtain ⟨a, ne, cell, norm, e⟩ := exists_atom A hw l lt
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have gauged := Half.isGauged U p
  have times := ((A.le_stop hw).1 le_rfl).1
  set t := A.stop w - ε - (|C₂| + Real.log N.mod) * (c p).z with ht
  have lt : t < A.stop w := by nlinarith [abs_nonneg C₂]
  have before : (c p).before N.mod t g ≤ half (c p) (w / N.mod) g := by
    rw [Chain.before_eq_upto _ _ (times lt)]
    refine Half.upto_mono (fun x => (mem x).1) ((lt_cutRadius U hw').2 ⟨(c p).atomic_radius (times lt), ?_⟩).le
    have early := early (A.stop w - ε / 2) (by linarith)
    change (c p).modulusChangeTime N.mod 1 t < _
    obtain s | q := z_cases (c p)
    · have := (c p).strictMonoOn_timeChange N.mod 1 (times lt) (times (show A.stop w - ε / 2 < _ by linarith)) (by rw [ht, s]; linarith)
      have cut := cut (c p)
      simp only [s, zero_mul, mul_zero, sub_zero] at early cut
      linarith
    rw [Chain.timeChange_eq_of_z_pos _ _ 1 q] at early ⊢
    nlinarith [cut (c p), le_abs_self C₂]
  have age := (Half.summable_age hw gauged lt.le g).le_tsum a fun _ _ => mul_nonneg (mem _).1 (A.age_nonneg ..)
  have one : g (N.point (A.addr a)) = 1 :=
    (bump_of_mem (by simp [Window.point, cell])).trans (by simpa [Window.point] using one (vec (A.addr a).1 0) ⟨⟨by simpa using norm.2, by simp⟩, by simpa using norm.1⟩)
  have sum := (abs_le.1 (sum gauged lt)).1
  rw [Half.sum, zero] at sum
  rw [one, Atoms.age, ite_eq_right ne, e] at age
  linarith [le_max_left (t - A.stop R) 0]

end FormsAsCovers.Boundary.Good
