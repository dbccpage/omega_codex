import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.PeriodDuration
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.StoppingTimeDivisor

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Entry Grand.Limit Grand.𝔸 Set Filter Topology
open FormsAsCovers.Infinity.Patch (Stencil Clear)
open Matrix hiding vec
open scoped SchwartzMap
variable {n D k : ℕ} [NeZero D] {c : Chain n} {w t τ δ : ℝ} {φ : Test (Fin n) ℝ} {f : 𝓢(Euc (Fin n), ℝ)} {u v : Fin n → 𝔸} (S : Stencil k)

theorem upto_le_G (h : ∀ ξ, 0 ≤ Test.mirror φ ξ) (z : ∫ x, φ x = 0) (s) : c.upto s φ ≤ c.G φ :=
  ge_of_tendsto (c.tendsto_upto_atTop z) ((eventually_ge_atTop s).mono fun _ => c.green_nonneg fun ξ _ => h ξ)

def probe (f : 𝓢(Euc (Fin n), ℝ)) (u : Fin n → 𝔸) : Test (Fin n) ℝ := ∑ i, S.c i • gap f 1 (S.m i • u)

theorem highDifference_eq_time : c.G (probe S (round _ δ) u) = S.time c δ u := by simp [probe, Stencil.time]

theorem integral_testFunction : ∫ x, probe S f u x = 0 := by
  rw [← Test.mass_apply, probe, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, Test.mass_apply, integral_gap, smul_zero]

theorem testMap_congr (r : real u = real v) (h : finite (u - v) ∈ lattice (Fin n) 1) : probe S f u = probe S f v :=
  Finset.sum_congr rfl fun i _ => by
    rw [gap_eq, gap_eq, bump_congr (u := S.m i • u) (u' := S.m i • v) (by simp only [map_zsmul, r])
      (by simpa only [map_zsmul, map_sub, smul_sub, Nat.cast_one] using zsmul_mem h (S.m i))]

theorem mirror_higherDifference (b : IsBump δ f) {ξ : Fin n → 𝔸} {θ : ℝ} (e : Circle.exp θ = psi (ξ ⬝ᵥ u)) :
    Test.mirror (probe S f u) ξ = (1 - ∑ i, S.c i * Real.cos (S.m i * θ) + (∑ i, S.c i - 1)) * Test.mirror (bump f 1 0) ξ := by
  have (m : ℤ) : Test.mirror (bump f 1 (m • u)) ξ = Real.cos (m * θ) * Test.mirror (bump f 1 0) ξ := by
    have h := Chain.mirror_translate_add (bump f 1 0) (m • u) ξ
    rw [← bump_add, ← bump_add, add_zero, add_zero, Chain.mirror_of_neg (bump_neg b.even), dotProduct_smul, AddChar.map_zsmul_eq_zpow, ← e,
      ← Circle.exp_intCast_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
    linarith
  simp only [probe, map_sum, map_smul, gap_eq, map_sub, Test.sum_apply, Test.smul_apply, Test.sub_apply, this, smul_eq_mul, mul_sub, ← mul_assoc,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem window_fits_test_function (b : IsBump δ f) (hu : finite u ∈ lattice (Fin n) (D : ℚ)⁻¹) : (Window.of D 1).Fits (probe S f u) := by
  refine ⟨fun {x} => not_imp_comm.1 fun m => ?_, fun {x y} r m => ?_⟩
  · have (j : ℤ) : bump f 1 (j • u) x = 0 := not_imp_comm.1 (fun h => by
      simpa only [map_sub, map_zsmul, sub_add_cancel] using add_mem (one_le_lattice (NeZero.ne D) (near_of_bump b h).1) (zsmul_mem hu j)) m
    have z := this 0
    rw [zero_smul] at z
    simp only [probe, gap_eq, Test.sum_apply, Test.smul_apply, Test.sub_apply, this, z, sub_self, smul_zero, Finset.sum_const_zero]
  · have (v : Fin n → 𝔸) : bump f 1 v x = bump f 1 v y := by
      simpa [bump] using (fits_bump (.of D 1) f).periodic (x := x - v) (y := y - v) (by simp [r]) (by simpa using m)
    simp only [probe, gap_eq, Test.sum_apply, Test.smul_apply, Test.sub_apply, this]

theorem Vacant.mono {q τ' δ'} (h : Vacant D c τ δ q u) (l : τ' ≤ τ) (l' : δ' ≤ δ) : Vacant D c τ' δ' q u :=
  fun a f r => (h a f (r.trans l')).imp_right l.trans

theorem sum_atomsOf_test_function_eq (hk : k ≠ 0) (b : IsBump δ f) (l : δ ≤ w) (h : τ ≤ stopTime c w) (V : ∀ i, Vacant D c τ δ 1 (S.m i • u)) :
    sum (atomsOf c D) τ (probe S f u) = τ := by
  have (a : atomsOf c D) (h : ¬(a ≠ 0 ∧ τ ≤ (atomsOf c D).time a)) : probe S f u (site a) = bump f 1 0 (site a) := by
    have (i : S.ι) : bump f 1 (S.m i • u) (site a) = 0 := not_imp_comm.1 (fun m => (near_of_bump b m).elim (V i a)) h
    simp only [probe, gap_eq, Test.sum_apply, Test.smul_apply, Test.sub_apply, this, ← Finset.sum_smul, S.sum_eq hk, sub_zero, one_smul]
  refine .trans (congrArg₂ (· * τ + ·) (by simpa [site] using this 0 (by simp)) (tsum_congr fun a => ?_)) (sum_bump (D := D) b l h)
  have := this a
  unfold Atoms.age; unfold site at this; grind

theorem upto_of_sharp (hw : 0 < w) (g : IsLargeOrder c) (s : c.z = 0) (l : τ ≤ stopTime c w) (f : (Window.of D 1).Fits φ) :
    c.upto (radiusAt c τ) φ = sum (atomsOf c D) τ φ := by
  obtain ⟨C, -, H⟩ := exists_upto_sub hw f
  simpa [s, sub_eq_zero] using H g le_rfl l

theorem le_time_of_sharp (hk : k ≠ 0) (g : IsLargeOrder c) (s : c.z = 0) (hδ : 0 < δ) (l : δ ≤ w) (h : τ ≤ stopTime c w)
    (hu : finite u ∈ lattice (Fin n) (D : ℚ)⁻¹) (V : ∀ i, Vacant D c τ δ 1 (S.m i • u)) : τ ≤ S.time c δ u := by
  have b := isBump_round (E := Euc (Fin n)) hδ
  rw [← highDifference_eq_time, ← sum_atomsOf_test_function_eq S hk b l h V, ← upto_of_sharp (hδ.trans_le l) g s h (window_fits_test_function S b hu)]
  exact upto_le_G (S.mirror_nonneg hk hδ u) (integral_testFunction S) _

variable (c D) in
structure Alone (w τ δ : ℝ) (u : Fin n → 𝔸) : Prop where
  gauged : IsLargeOrder c
  pos : 0 < δ
  le : 2 * δ ≤ w
  stop : τ ≤ stopTime c w
  spread : spread c τ ≤ δ
  mem : finite u ∈ lattice (Fin n) (D : ℚ)⁻¹
  vacant (i) : Vacant D c τ (2 * δ) 1 (S.m i • u)

variable {S} in
theorem Alone.clear (h : Alone D c S w τ δ u) (B : (atomsOf c D).Lift) : Clear S B.toBlurred δ τ u := by
  have hδ := h.pos
  refine ⟨hδ, h.spread, by simpa using B.apart (((le_stopTime (by linarith [h.le]) D).1 h.stop).2.2.mono le_rfl h.le) one_ne_zero, fun i t m => ?_⟩
  rw [Nat.cast_one] at m
  obtain ⟨a, rfl⟩ := B.surj (t := t) (by simpa only [map_zsmul, sub_add_cancel] using add_mem (one_le_lattice (NeZero.ne D) m) (zsmul_mem h.mem (S.m i)))
  refine (le_total _ _).imp_left fun r => ?_
  obtain ⟨z, l⟩ := h.vacant i a (by simpa using! sub_mem m (lattice_le_one (B.inCell a))) (by simpa [B.real_eq] using r)
  rw [B.size_emb z]
  exact Real.one_le_exp (div_nonneg (sub_nonneg.2 l) c.z_nonneg)

theorem exists_le_time (hk : k ≠ 0) (n : ℕ) : ∃ C ≥ 0, ∀ {c : Chain n} {w τ δ u}, Alone D c S w τ δ u → τ - C * fibre c D ≤ S.time c δ u := by
  obtain ⟨C, H⟩ := S.exists_le_time hk n
  refine ⟨|C|, abs_nonneg _, fun {c w τ δ u} h => ?_⟩
  grw [← z_le_fibre]
  obtain s | p := z_cases c
  · have := h.pos
    simpa [s] using le_time_of_sharp S hk h.gauged s h.pos (by linarith [h.le]) h.stop h.mem fun i => (h.vacant i).mono le_rfl (by linarith)
  · grw [← le_abs_self]; exact H (h.clear ((atomsOf c D).nonempty_lift p).some)

theorem exists_time_le (S : Stencil (n + n + 2 + 1)) {K : ℝ} (hK : 0 ≤ K) : ∃ C ≥ 0, ∀ {c : Chain n} {w τ δ} {a : atomsOf c D},
    Alone D c S w τ δ (site a) → a ≠ 0 → (atomsOf c D).time a = τ + K * fibre c D → (atomsOf c D).time a < stopTime c w →
    S.time c δ (site a) ≤ τ + C * fibre c D := by
  obtain ⟨C, H⟩ := S.exists_time_le (Real.exp_pos K)
  have hk := (n + n + 2).succ_ne_zero
  refine ⟨max |C| ((1 + ∑ i, |S.c i|) * K), by positivity, fun {c w τ δ a} h z e l => ?_⟩
  have o := fibre_nonneg c D
  obtain s | p := z_cases c
  swap
  · obtain ⟨B⟩ := (atomsOf c D).nonempty_lift p
    grw [← le_max_left, ← z_le_fibre, ← le_abs_self, ← highDifference_eq_time, ← testMap_congr S (v := site a) (B.real_eq a) (by simpa using! B.inCell a), highDifference_eq_time]
    have cl := h.clear B
    refine H ⟨cl.1, cl.2, cl.3, fun i t m => ?_⟩ (.atom ?_)
    · simpa only [map_zsmul, B.real_eq, real_site] using cl.4 i t (by
        simpa only [map_zsmul, smul_sub, sub_add_sub_cancel] using! add_mem m (zsmul_mem (B.inCell a) (S.m i)))
    · simp [B.size_emb z, e, fibre, atom_zp_eq_zero_of_z_pos p, p.ne']
  have b := isBump_round (E := Euc (Fin n)) h.pos
  have le : δ ≤ w := by linarith [h.pos, h.le]
  have hw := h.pos.trans_le le
  have m := mem_times hw l
  have lt : τ ≤ (atomsOf c D).time a := by nlinarith
  obtain ⟨y, i, mem⟩ := ((atomsOf c D).addr_mem_atoms (a := a) s).2 fun _ => le_rfl
  have E : S.time c δ (site a) = c.before 1 ((atomsOf c D).time a) (probe S (round _ δ) (site a)) := by
    rw [← highDifference_eq_time, ← testMap_congr S (u := vec ((atomsOf c D).addr a).1 y) (v := site a) rfl (by simpa using! i), c.before_eq_upto 1 m]
    simp only [probe, map_sum, map_smul]
    congr! 2 with i
    have := c.mem_stab_iff.1 (c.group_of_mem m ▸ zsmul_mem mem (S.m i)) (Test.cell (round _ δ) 0 (1 : ℕ)) _ le_rfl
    simp only [gap, map_sub] at this ⊢; linarith
  have := c.green_nonneg (φ := (1 + ∑ i, |S.c i|) • bump (round _ δ) 1 0 - probe S (round _ δ) (site a)) (fun ξ _ => by
    obtain ⟨θ, e⟩ := Circle.exp_surjective (psi (ξ ⬝ᵥ site a))
    rw [map_sub, map_smul, Test.sub_apply, mirror_higherDifference S b e, S.sum_eq hk, Test.smul_apply, smul_eq_mul, ← sub_mul]
    refine mul_nonneg ?_ (by rw [mirror_cell b.even]; split_ifs <;> simp [b.definite])
    have : |∑ i, S.c i * Real.cos (S.m i * θ)| ≤ ∑ i, |S.c i| := by
      grw [Finset.abs_sum_le_sum_abs]; gcongr 1; grw [abs_mul, Real.abs_cos_le_one, mul_one]
    linarith [(abs_le.1 this).1]) (c.radius_le_radius 1 lt m)
  have F := window_fits_test_function S b h.mem
  have F' := fits_bump (.of D 1) (round (Euc (Fin n)) δ)
  simp only [map_sub, map_smul, smul_eq_mul] at this
  simp only [← c.before_eq_upto 1 m, ← c.before_eq_upto 1 (mem_times hw (lt.trans_lt l)), ← E,
    before_of_sharp hw h.gauged s (lt.trans_lt l) F, before_of_sharp hw h.gauged s (lt.trans_lt l) F', before_of_sharp hw h.gauged s l F',
    sum_bump b le l.le, sum_bump b le h.stop, sum_atomsOf_test_function_eq S hk b le h.stop fun i => (h.vacant i).mono le_rfl (by linarith [h.pos])] at this
  grw [← le_max_right]
  rw [e] at this; linarith

end FormsAsCovers.Boundary.Half
