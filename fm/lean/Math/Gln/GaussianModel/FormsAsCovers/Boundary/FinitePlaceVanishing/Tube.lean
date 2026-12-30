import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.FiniteTubes
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.MirrorCoordinates

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory Half
open FormsAsCovers.Tube hiding fibre
open scoped Matrix
variable {n D M N Q : ℕ} {c : Chain n} {a : GL (Fin n) 𝔸} {R w t s δ : ℝ} {x y : Fin n → 𝔸} {v : Fin n → ℤ} {φ : Test (Fin n) ℝ}

theorem exists_dirichlet (n : ℕ) (p : 0 < δ) : ∃ Q : ℕ, Q ≠ 0 ∧ ∀ y : Euc (Fin n), ∃ j, j ∣ Q ∧ ∃ v, ‖j • y - ι v‖ ≤ δ := by
  obtain ⟨T, -, f, cover⟩ := finite_cover_balls_of_compact ((isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).image (PiLp.continuous_toLp 2 _)) (half_pos p)
  have := f.fintype
  refine ⟨(Fintype.card T).factorial, Nat.factorial_ne_zero _, fun y => ?_⟩
  have (j : ℕ) : ∃ z : T, dist (j • y - ι fun i => ⌊j * y i⌋) z < δ / 2 := by
    simpa using cover (a := j • y - ι fun i => ⌊j * y i⌋) ⟨fun i => Int.fract (j * y i), ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩, by ext; simp⟩
  choose z near using this
  obtain ⟨i, j, lt, e⟩ : ∃ i j : Fin (Fintype.card T + 1), i < j ∧ z i = z j := by
    obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (Fintype.card T + 1) => z j) (by simp)
    exact ne.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  refine ⟨j.1 - i.1, Nat.dvd_factorial (by omega) (by omega), (fun k => ⌊j.1 * y k⌋) - fun k => ⌊i.1 * y k⌋, ?_⟩
  rw [sub_nsmul _ (show i.1 ≤ j.1 from lt.le), ← sub_eq_add_neg, map_sub, sub_sub_sub_comm, ← dist_eq_norm]
  exact (dist_triangle_right _ _ (z j).1).trans (by linarith [near j, e ▸ near i])

def Over (M : ℕ) (x : Fin n → 𝔸) (v : Fin n → ℤ) : Prop := real x = ι v ∧ finite (x - diag v) ∈ lattice (Fin n) M

theorem Over.mono (h : Over M x v) (d : N ∣ M) : Over N x v := ⟨h.1, lattice_le_of_dvd d h.2⟩

theorem Over.int (h : Over M x v) : finite x ∈ lattice (Fin n) 1 := integral_of_sub h.2

theorem exists_residue (z : M ≠ 0) (h : finite x ∈ lattice (Fin n) 1) : ∃ v, finite (x - diag v) ∈ lattice (Fin n) M := by
  choose v m using fun i => exists_int_sub_mem (mem_lattice.1 h i) z
  exact ⟨v, mem_lattice.2 fun i => by simpa using! m i⟩

theorem inv_smul_integral (z : M ≠ 0) (h : finite x ∈ lattice (Fin n) M) : finite ((M : ℚ)⁻¹ • x) ∈ lattice (Fin n) 1 :=
  (smul_mem_lattice_iff (y := finite x) (q := (M : ℚ)⁻¹) (by simpa)).2 (by simpa)

theorem nsmul_integral (M : ℕ) (h : finite x ∈ lattice (Fin n) 1) : finite (M • x) ∈ lattice (Fin n) M := by
  simpa only [mul_one, Nat.cast_smul_eq_nsmul, map_nsmul] using smul_mem_lattice M h

theorem div_mem_group [NeZero M] (z : c.z = 0) (h : t ∈ c.times 1) (m : x ∈ c.group 1 t) : (M : ℚ)⁻¹ • x ∈ c.group 1 (t + c.zp M) := by
  rw [← anomaly_eq z (NeZero.ne M), ← c.smul_mem_group_mul 1 (NeZero.ne M), smul_inv_smul₀ (NeZero.ne _), mul_one]
  refine group_mono _ _ (show c.modulusChangeTime 1 M t ≤ t from le_of_le_of_eq ?_ (c.time_radius h)) ((c.group_timeChange 1 M h).ge m)
  refine (latticeParameter_box_zero z _).le (latticeParameter_box_zero z _) (c.atomic_radius h) fun x _ => ?_
  simp only [mem_box_zero, Nat.cast_one]
  exact .imp_right (lattice_le_one ·)

theorem exists_rigid (n : ℕ) (p : 0 < δ) : ∃ Q : ℕ, Q ≠ 0 ∧ ∀ {M : ℕ} {H K : AddSubgroup (Fin n → 𝔸)}, M ≠ 0 → H ≤ K →
    (∀ x ∈ H, ((Q * M : ℕ) : ℚ)⁻¹ • x ∈ K) → (∀ x ∈ K, finite x ∈ lattice (Fin n) 1 → ‖real x‖ ≤ δ → real x = 0) →
    (∀ v, ∃ x ∈ H, Over (Q * M) x v) → ∀ x ∈ H, finite x ∈ lattice (Fin n) 1 → ∃ v, Over M x v := by
  obtain ⟨Q, z, near⟩ := exists_dirichlet n p
  refine ⟨Q, z, fun {M H K} o le div sparse all x m int => ?_⟩
  have ne : ((Q * M : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨v, res⟩ := exists_residue (mul_ne_zero z o) int
  obtain ⟨x', m', ov⟩ := all v
  obtain ⟨y, e⟩ : ∃ y, ((Q * M : ℕ) : ℚ)⁻¹ • (x - x') = y := ⟨_, rfl⟩
  have iy : finite y ∈ lattice (Fin n) 1 := e ▸ inv_smul_integral (mul_ne_zero z o) (by simpa using sub_mem res ov.2)
  obtain ⟨j, ⟨q, rfl⟩, u, short⟩ := near (real y)
  obtain ⟨y', my, oy⟩ := all u
  have k := sparse (j • y - y') (sub_mem (nsmul_mem (e ▸ div _ (sub_mem m m')) j) (le my)) (by rw [map_sub, map_nsmul]; exact sub_mem (nsmul_mem iy j) oy.int)
  rw [map_sub, map_nsmul, oy.1, sub_eq_zero] at k
  rw [inv_smul_eq_iff₀ ne, Nat.cast_smul_eq_nsmul, sub_eq_iff_eq_add'] at e
  refine ⟨v + M • q • u, by rw [e]; simp only [map_add, map_nsmul, ov.1, ← k short]; module, ?_⟩
  rw [map_add, ← sub_sub, map_sub]
  exact sub_mem (lattice_le_of_dvd (dvd_mul_left ..) res) (by rw [map_nsmul]; exact nsmul_integral M (finite_diag_mem _))

variable (D R) in
structure Tame (a : GL (Fin n) 𝔸) : Prop where
  int {x : Fin n → 𝔸} : finite x ∈ lattice (Fin n) 1 → finite (D • a.1 *ᵥ x) ∈ lattice (Fin n) 1
  le (x : Fin n → 𝔸) : ‖real (a.1 *ᵥ x)‖ ≤ R * ‖real x‖

theorem cancel_inv (a : GL (Fin n) 𝔸) (x) : a⁻¹.1 *ᵥ a.1 *ᵥ x = x := by rw [Matrix.mulVec_mulVec, a.inv_mul, Matrix.one_mulVec]

theorem inv_cancel (a : GL (Fin n) 𝔸) (x) : a.1 *ᵥ a⁻¹.1 *ᵥ x = x := cancel_inv a⁻¹ x

theorem stab_smul : x ∈ (a • c).fwd.stab s ↔ a⁻¹.1 *ᵥ x ∈ c.fwd.stab s := by rw [← (c.carries_smul a).mem_stab_iff, inv_cancel]; rfl

theorem Tame.real_zero (h : Tame D R a) (z : real x = 0) : real (a.1 *ᵥ x) = 0 := by simpa [z] using h.le x

theorem Tame.sparse (h : Tame D R a) (k : Tame D R a⁻¹) (z : D ≠ 0) (o : 0 ≤ R) (l : D * (R * w) ≤ δ) {H : AddSubgroup (Fin n → 𝔸)}
    (s : ∀ x ∈ H, finite x ∈ lattice (Fin n) 1 → ‖real x‖ ≤ δ → real x = 0) (m : a.1 *ᵥ x ∈ H) (i : finite x ∈ lattice (Fin n) 1) (b : ‖real x‖ ≤ w) :
    real x = 0 := by
  have := s _ (nsmul_mem m D) (h.int i) (by grw [map_nsmul, norm_nsmul_le, h.le, b, l])
  exact cancel_inv a x ▸ k.real_zero (by rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero_iff_right (by simpa)] at this)

theorem time_le_time (z : c.z = 0) {s'} (a : c.Atomic s) (b : c.Atomic s') : c.time 1 s ≤ c.time 1 s' ↔ s ≤ s' :=
  ((c.beginsSharp z).timed 1).mono.le_iff_le a b

def Beside (φ : Test (Fin n) ℝ) (v : Fin n → ℤ) : Prop := ∀ x, φ x ≠ 0 → finite x ∈ lattice (Fin n) 1 ∧ ‖real x - ι v‖ < 1

theorem ι_short (h : ‖ι v‖ < 1) : v = 0 := funext fun i => Int.abs_lt_one_iff.1 <| by
  have := (PiLp.norm_apply_le (ι v) i).trans_lt h
  rw [ι_apply, Real.norm_eq_abs] at this; exact mod_cast this

theorem Beside.zero (h : Beside φ v) (o : v ≠ 0) : φ 0 = 0 := by_contra fun ne => o (ι_short (by simpa using (h 0 ne).2))

theorem Beside.upto_le (h : Beside φ v) (o : v ≠ 0) (st : Stays c) (S : c.Atomic s) (l : c.time 1 s < stop c) {b B : ℝ}
    (near : ∀ x ∈ c.fwd.stab s, x ∈ Tube.fibre (ι v) → |φ x - b| ≤ B) :
    |c.upto s φ - b * max (c.time 1 s - start c + age c v) 0| ≤ B * max (c.time 1 s - start c + age c v) 0 := by
  have ae := ae_early st.sharp (S.time_mem 1)
  have mass : (c.fwd.early s).real (Tube.fibre (ι v)) = max (c.time 1 s - start c + age c v) 0 := by
    nth_rw 1 [← S.radius_time 1]
    by_cases m : ι v ∈ points c (c.time 1 s)
    · rw [early_fibre st.sharp (S.time_mem 1) (by simpa) m, max_eq_left (by linarith [(st.mem_points o).1 m]), age_eq o]; ring
    rw [max_eq_right (by linarith [not_le.1 ((st.mem_points o).not.1 m)]), Measure.real,
      (measure_eq_zero_iff_ae_notMem (s := Tube.fibre (ι v))).2 (ae.mono fun x a b => m ⟨x, a, b⟩), ENNReal.toReal_zero]
  have z := h.zero o
  have fin : c.fwd.early s (Tube.fibre (ι v)) < ⊤ := by
    obtain ⟨ψ, lev, one, zero⟩ := exists_delta n
    have lev' : (Test.translate (diag v) ψ).level ∣ 1 := Test.level_translate_dvd lev (by simpa using finite_diag_mem v)
    refine (measure_mono fun x m => ?_).trans_lt ((c.fwd.integrable_early (φ := Test.translate (diag v) ψ) ?_ s).measure_ge_lt_top one_pos)
    · exact le_of_le_of_eq (by simp [one]) (apply_fibre lev' m).symm
    · simpa using zero (-v) (by simpa)
  have := norm_setIntegral_le_of_norm_le_const_ae' (f := fun x => φ x - b) fin
    ((S.radius_time 1 ▸ ae).mono fun x m => near x (S.group_time 1 ▸ m))
  rwa [integral_sub (c.fwd.integrable_early z s).restrict (integrableOn_const fin.ne), setIntegral_const, mass, smul_eq_mul, mul_comm _ b,
    setIntegral_eq_integral_of_ae_compl_eq_zero, ← c.upto_of_zero z] at this
  refine (S.radius_time 1 ▸ ae).mono fun x m out => by_contra fun ne => out ⟨?_, (h x ne).1⟩
  obtain ⟨u, e⟩ := st.points_le l ⟨x, m, rfl, (h x ne).1⟩
  rw [← e, sub_eq_zero.1 (ι_short (v := u - v) (by simpa only [map_sub, e] using (h x ne).2))]

section
variable (hn : n ≠ 0) (hw : 0 < w)
include hn hw

theorem cut_times (l : t < cutTime c w) : t ∈ c.times 1 := have ⟨_, p, le⟩ := (isCut hn hw).le_stop; Half.mem_times p (l.trans_le (le c))

theorem le_cutRadius (g : IsLargeOrder c) (z : c.z = 0) (S : c.Atomic s) (h : Good.Sparse c w s) : s ≤ cutRadius c w := by
  obtain ⟨⟨C, lo⟩, ⟨r, p, le⟩, -⟩ := isCut hn hw
  exact ((lt_radiusAt p g (le c)).2 ⟨S, ((h.clean z S hw).lt (Classical.arbitrary (Entry.Atoms c (.int 1)))).trans_le (by simpa [z] using! lo c)⟩).le

theorem exists_near_cut (φ : Test (Fin n) ℝ) : ∃ C ≥ 0, ∀ {c : Chain n} {s}, IsLargeOrder c → c.z = 0 → c.Atomic s → c.time 1 s < cutTime c w →
    |half c w φ - c.upto s φ| ≤ C * (cutTime c w - c.time 1 s) := by
  obtain ⟨r, p, le⟩ := (isCut hn hw).le_stop
  obtain ⟨C, q, b⟩ := exists_before_sub_before p φ
  refine ⟨C, q, fun {c s} g z S l => le_of_tendsto ((tendsto_before p g (le c) φ).sub_const _).abs ?_⟩
  filter_upwards [Ioo_mem_nhdsLT l] with t m
  have := b g m.1.le (m.2.trans_le (le c))
  rw [c.before_eq_upto 1 (S.time_mem 1), S.radius_time 1, z, add_zero] at this
  exact this.trans (by grw [m.2])

theorem exists_lasts (z : D ≠ 0) (p : 0 < R) : ∃ Q : ℕ, Q ≠ 0 ∧ ∀ {c : Chain n} {a : GL (Fin n) 𝔸} {s : ℝ} {M : ℕ}, Tame D R a → Tame D R a⁻¹ → c.z = 0 → M ≠ 0 → c.Atomic s →
    c.time 1 s + c.zp (Q * M) < cutTime c w → (∀ v, ∃ x ∈ (a • c).fwd.stab s, Over (Q * M) x v) →
    ∀ x ∈ (a • c).fwd.stab s, finite x ∈ lattice (Fin n) 1 → ∃ v, Over M x v := by
  obtain ⟨r, q, le⟩ := (isCut hn hw).le_stop
  obtain ⟨Q, ne, h⟩ := exists_rigid n (δ := r / D / R) (by positivity)
  refine ⟨Q, ne, fun {c a s M} x y sharp o S l => ?_⟩
  obtain ⟨s', S', e⟩ := c.exists_time (cut_times hn hw l)
  have : NeZero (Q * M) := ⟨mul_ne_zero ne o⟩
  refine h (K := (a • c).fwd.stab s') o (stab_mono _ ((time_le_time sharp S S').1 (by linarith [c.fibreWeight_nonneg (Q * M)]))) (fun u m => ?_) fun u m =>
    y.sparse (δ := r) x z p.le (le_of_eq (by field_simp)) (fun u m i => ?_) (stab_smul.1 m)
  · rw [stab_smul, Matrix.mulVec_smul, ← S'.group_time 1, e]
    exact div_mem_group sharp (S.time_mem 1) (S.group_time 1 ▸ stab_smul.1 m)
  · exact Good.sparse_of_lt (A := atomsOf c 1) (w' := r) sharp S' q (by rw [stop_atomsOf]; exact (e.trans_lt l).trans_le (le c)) (by simp) _
      ⟨u, S'.group_time 1 ▸ m, rfl, i⟩

variable (z : D ≠ 0) (p : 0 < R) (small : D * (R * w) < 1)
include z p small

theorem exists_stop_sub_time_le : ∃ C ≥ 0, ∀ {c : Chain n} {a : GL (Fin n) 𝔸} {s : ℝ}, Tame D R a → Tame D R a⁻¹ → IsLargeOrder c → Stays (a • c) → c.Atomic s → c.time 1 s < cutTime c w →
    stop (a • c) - (a • c).time 1 s ≤ C * (cutTime c w - c.time 1 s) := by
  obtain ⟨ψ, b⟩ := Chain.exists_bump (isCompact_box (ι := Fin n) 0 (D : ℚ)⁻¹) isOpen_univ (subset_univ _)
  obtain ⟨C, q, near⟩ := exists_near_cut hn hw ψ
  refine ⟨C, q, fun {c a s} x y g st S l => sub_le_iff_le_add.2 (le_of_forall_lt_imp_le_of_dense fun t lt => ?_)⟩
  have sharp : c.z = 0 := by simpa using st.sharp
  obtain ⟨s', A, rfl⟩ := (a • c).exists_time (st.mem_times lt)
  have S' : c.Atomic s' := (c.carries_smul a).atomic.1 A
  have A' : (a • c).Atomic s := (c.carries_smul a).atomic.2 S
  obtain le | le := le_total s' s
  · exact le_add_of_nonneg_of_le (mul_nonneg q (sub_nonneg.2 l.le)) ((time_le_time st.sharp A A').2 le)
  have cut : s' ≤ cutRadius c w := le_cutRadius hn hw g sharp S' <| by
    rintro _ ⟨u, m, rfl, i⟩
    refine x.sparse (H := (a • c).fwd.stab s') y z p.le le_rfl (fun u m i b => ?_) ((c.carries_smul a).mem_stab (S'.group_time 1 ▸ m)) i
    obtain ⟨v, e⟩ := st.points_le lt ⟨u, A.group_time 1 ▸ m, rfl, i⟩
    rw [← e, ι_short (v := v) (e ▸ b.trans_lt small), map_zero]
  have mass : (a • c).time 1 s' - (a • c).time 1 s ≤ (a • c).upto s' (a • ψ) - (a • c).upto s (a • ψ) := by
    have i := (a • c).fwd.integrable (a • ψ) s s'
    have o (u) : 0 ≤ (a • ψ) u := by simpa using b.nonneg _
    rw [upto_sub _ le, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg o), ← green_fibre st.sharp A le]
    refine i.measure_le_integral (.of_forall o) fun u m => ?_
    simpa using (b.eq_one (x := a⁻¹.1 *ᵥ u) (mem_box_zero.2 ⟨y.real_zero m.1, by
      have := y.int m.2
      rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (by simpa), mul_one] at this⟩)).ge
  simp only [upto_smul, inv_smul_smul] at mass
  linarith [le_of_abs_le (near g sharp S l), show c.upto s' ψ ≤ half c w ψ from Half.upto_mono b.nonneg cut]

theorem exists_half_eq (φ : Test (Fin n) ℝ) (o : M ≠ 0) : ∃ N ≠ 0, ∃ C, ∀ {c : Chain n} {a : GL (Fin n) 𝔸} {v}, Tame D R a → Tame D R a⁻¹ → IsLargeOrder c → Stays (a • c) →
    Accurate (a • c) N → c.zp N < duration (a • c) → v ≠ 0 → Beside (a • φ) v → (∀ x, Over M x v → (a • φ) x = (a • φ) (diag v)) →
    |half c w φ - (a • φ) (diag v) * (duration (a • c) + age (a • c) v)| ≤ C * c.zp N := by
  obtain ⟨Q, ne, lasts⟩ := exists_lasts hn hw z p
  obtain ⟨C, q, near⟩ := exists_near_cut hn hw φ
  obtain ⟨C', q', late⟩ := exists_stop_sub_time_le hn hw z p small
  refine ⟨Q * M, mul_ne_zero ne o, C + φ.seminorm 0 * C', fun {c a v} x y g st acc long nz by' level => ?_⟩
  refine ge_of_tendsto (x := 𝓝[>] c.zp (Q * M)) ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _) (eventually_nhdsWithin_of_forall fun η (big : _ < η) => ?_)
  have sharp : c.z = 0 := by simpa using st.sharp
  have pos := (c.fibreWeight_nonneg _).trans_lt big
  obtain ⟨s, S, e⟩ := c.exists_time (cut_times hn hw (sub_lt_self (cutTime c w) pos))
  have A : (a • c).Atomic s := (c.carries_smul a).atomic.2 S
  have onto : ∀ u ∈ (a • c).fwd.stab s, finite u ∈ lattice (Fin n) 1 → ∃ v, Over M u v := by
    obtain l | l := le_total (start (a • c)) ((a • c).time 1 s)
    · exact lasts x y sharp o S (by linarith) fun v => (acc v).imp fun _ => .imp_left fun m => A.group_time 1 ▸ group_mono _ _ l m
    intro u m i
    rw [← A.group_time 1] at m
    obtain ⟨v, e⟩ := st.points_le (l.trans_lt st.start_lt) ⟨u, m, rfl, i⟩
    exact ⟨v, Over.mono ⟨e.symm, acc.address st (mul_ne_zero ne o) (by simpa) (by rw [smul_fibreWeight]; unfold duration at long; linarith) m e.symm i⟩ (dvd_mul_left ..)⟩
  have lt := st.lt_stop (A.time_mem 1) (by rintro _ ⟨u, m, rfl, i⟩; exact (onto u (A.group_time 1 ▸ m) i).imp fun _ h => h.1.symm)
  have eq := by'.upto_le (b := (a • φ) (diag v)) (B := 0) nz st A lt fun u m f => by
    obtain ⟨v', h⟩ := onto u m f.2
    rw [level u (ι_injective (h.1.symm.trans f.1) ▸ h), sub_self, abs_zero]
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero, upto_smul, inv_smul_smul, by'.zero nz, zero_mul, sub_zero] at eq
  replace late := late x y g st S (by linarith)
  replace near := near g sharp S (by linarith)
  rw [e, sub_sub_cancel] at near late
  rw [id, add_mul, mul_assoc]
  refine (abs_sub_le ..).trans (add_le_add near ?_)
  rw [eq, ← mul_sub]
  refine norm_mul_le_of_le (α := ℝ) (by simpa using φ.norm_le_seminorm _ _) ?_
  have := st.age_nonneg v
  have := st.start_lt
  rw [Real.norm_eq_abs, duration]; grind

omit small in
theorem exists_stays (o : M ≠ 0) : ∃ N ≠ 0, ∀ {c : Chain n} {a : GL (Fin n) 𝔸} {s : ℝ}, Tame D R a → Tame D R a⁻¹ → c.z = 0 → c.Atomic s → c.time 1 s + c.zp N < cutTime c w →
    (∀ v, ∃ x ∈ (a • c).fwd.stab s, Over N x v) → Stays (a • c) ∧ Accurate (a • c) M ∧
    ∀ {φ : Test (Fin n) ℝ} {v}, v ≠ 0 → Beside (a • φ) v → |c.upto s φ| ≤ φ.seminorm 0 * (duration (a • c) + age (a • c) v) := by
  obtain ⟨Q, ne, lasts⟩ := exists_lasts hn hw z p
  refine ⟨Q * M, mul_ne_zero ne o, fun {c a s} x y sharp S l all => ?_⟩
  have onto := lasts x y sharp o S l all
  have A : (a • c).Atomic s := (c.carries_smul a).atomic.2 S
  rw [← A.group_time 1] at onto all
  have mem : (a • c).time 1 s ∈ stay (a • c) (grid n) := ⟨A.time_mem 1, le_antisymm (by rintro _ ⟨u, m, rfl, i⟩; exact (onto u m i).imp fun _ h => h.1.symm)
    (by rintro _ ⟨v, rfl⟩; exact (all v).imp fun _ h => ⟨h.1, h.2.1, h.2.int⟩)⟩
  have st : Stays (a • c) := ⟨by simpa, _, mem⟩
  have lt := (st.stay_eq ▸ mem).2
  refine ⟨st, fun v => ?_, fun {φ v} nz h => ?_⟩
  · obtain ⟨u, m, e, i⟩ := st.start_mem.2.ge (ι_mem v)
    obtain ⟨v', h⟩ := onto u (group_mono _ _ (start_le mem) m) i
    exact ⟨u, m, show Over M u v from ι_injective (h.1.symm.trans e) ▸ h⟩
  have := h.upto_le (b := 0) (B := φ.seminorm 0) nz st A lt fun _ _ _ => by simpa using φ.norm_le_seminorm _ _
  rw [zero_mul, sub_zero, upto_smul, inv_smul_smul, h.zero nz, zero_mul, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (max_le (by rw [duration]; linarith) (add_nonneg st.duration_pos.le (st.age_nonneg v)))
    (φ.seminorm_nonneg 0))

end
end FormsAsCovers.Boundary.FinitePlaceVanishing
