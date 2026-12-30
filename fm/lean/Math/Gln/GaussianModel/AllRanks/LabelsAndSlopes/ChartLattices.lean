import Gln.GaussianModel.AllRanks.Chart.Sharp
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.SharpChainTimes

namespace Grand.Label
open Matrix Set Tube Entry
open scoped RealInnerProductSpace
variable {n : ℕ} {N : Window} (U : Chart n N) {c : Chain n} {t w : ℝ} {x y : N.Point n} {a : (Fin n → ℤ) × N.Cell n}

noncomputable def cols (c : Chain n) (j : Fin n) : Euc (Fin n) := WithLp.toLp 2 fun i => (N.den : ℝ)⁻¹ * U.g c i j

noncomputable def pos (c : Chain n) : (Fin n → ℝ) →ₗ[ℝ] Euc (Fin n) := Fintype.linearCombination ℝ (cols U c)

noncomputable def spacing : ℝ := (2 * U.height * N.den)⁻¹

theorem den_pos (N : Window) : (0 : ℝ) < N.den := Nat.cast_pos.2 (NeZero.pos _)

theorem spacing_pos : 0 < spacing U := inv_pos.2 (mul_pos (mul_pos two_pos U.box.height_pos) (den_pos N))

theorem pos_eq (c v) : pos U c v = WithLp.toLp 2 ((N.den : ℝ)⁻¹ • U.g c *ᵥ v) := by
  ext i; simp [pos, cols, Fintype.linearCombination_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

theorem point_eq (c a) : Datum.point N (U.g c) a = (pos U c (pt a.1), a.2) := by rw [pos_eq]; rfl

@[simp] theorem pos_single (c j) : pos U c (pt (Pi.single j 1)) = cols U c j := by
  simp [pos, Fintype.linearCombination_apply, pt, Pi.single_apply]

theorem norm_combination_le (e : Fin n → Euc (Fin n)) (v) : ‖Fintype.linearCombination ℝ e v‖ ≤ n * ‖e‖ * ‖v‖ :=
  (norm_sum_le_of_le _ fun j _ => (norm_smul_le _ _).trans (mul_le_mul (norm_le_pi_norm v j) (norm_le_pi_norm e j) (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)

theorem norm_pos_sub_le (c c' v) : ‖pos U c v - pos U c' v‖ ≤ n * dist (cols U c) (cols U c') * ‖v‖ := by
  simpa [pos, Fintype.linearCombination_apply, smul_sub, dist_eq_norm] using norm_combination_le (cols U c - cols U c') v

theorem dist_cols_le (c c') : n * dist (cols U c) (cols U c') ≤ spacing U / 100 := by
  obtain ⟨x, hx, e⟩ := U.exists_g c
  obtain ⟨y, hy, e'⟩ := U.exists_g c'
  have d := den_pos N
  have R := U.box.one_le
  have r := radius_pos (n := n) U.box.height_pos
  have l : ‖x - y‖ ≤ 2 * radius n U.height := by linarith [norm_sub_le_norm_sub_add_norm_sub x U.box.center y, hx.2, hy.2, norm_sub_rev y U.box.center]
  have : dist (cols U c) (cols U c') ≤ n * ((N.den : ℝ)⁻¹ * (2 * radius n U.height)) := (dist_pi_le_iff (by positivity)).2 fun j => by
    rw [dist_eq_norm, ← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (_ - _)]
    refine (norm_sum_le_of_le _ (n := fun _ => (N.den : ℝ)⁻¹ * (2 * radius n U.height)) fun i _ => ?_).trans (by simp)
    simpa [norm_smul, cols, ← mul_sub, e, e'] using mul_le_mul_of_nonneg_left (((x - y).abs_g_le i j).trans l) (inv_pos.2 d).le
  refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans ?_
  simp only [radius, spacing, Chart.height]
  field_simp
  nlinarith [mul_le_mul (pow_le_pow_left₀ n.cast_nonneg (lt_add_one (n : ℝ)).le 2) (one_le_pow₀ R (n := 2)) zero_le_one (sq_nonneg _), sq_nonneg (n : ℝ)]

theorem norm_pos_sub_le' (c c' v) : ‖pos U c v - pos U c' v‖ ≤ spacing U / 100 * ‖v‖ :=
  (norm_pos_sub_le U c c' v).trans (mul_le_mul_of_nonneg_right (dist_cols_le U c c') (norm_nonneg _))

theorem isBounded_cols : Bornology.IsBounded (range (cols U)) := Metric.isBounded_range_iff.2 ⟨_, fun c c' =>
  (le_mul_of_one_le_left dist_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero c.dim_ne_zero))).trans (dist_cols_le U c c')⟩

theorem exists_norm_pos_le : ∃ C ≥ 1, ∀ c v, ‖pos U c v‖ ≤ C * ‖v‖ :=
  let ⟨C, h⟩ := (isBounded_cols U).exists_norm_le
  ⟨max 1 (n * C), le_max_left _ _, fun c v => (norm_combination_le _ v).trans (by gcongr; exact le_max_of_le_right (by gcongr; exact h _ ⟨c, rfl⟩))⟩

def atom : (Fin n → ℤ) →+ (Fin n → ℤ) × N.Cell n :=
  .mk' (fun t => (t, U.datum.cell *ᵥ fun i => (t i : ZMod N.size))) fun t t' => by rw [Prod.mk_add_mk, ← mulVec_add]; simp [Pi.add_def]

@[simp] theorem atom_fst (t) : (atom U t).1 = t := rfl

theorem atom_mem (t) : atom U t ∈ U.datum.atoms := U.datum.mem_atoms.2 (by simp [atom])

theorem atom_single_ne (j) : atom U (Pi.single j 1) ≠ 0 := fun e => by simpa using congrArg (·.1 j) e

theorem eq_atom (z : U.datum.tors = ⊥) (h : a ∈ U.datum.atoms) : a = atom U a.1 :=
  Prod.ext rfl (sub_eq_zero.1 (z.le (U.datum.mem_atoms.1 h)))

theorem point_mem (c) (h : a ∈ U.datum.atoms) : Datum.point N (U.g c) a ∈ U.datum.lattice (U.g c) := ⟨a, h, rfl⟩

theorem mem_lattice_clean (z : U.datum.tors = ⊥) : x ∈ U.datum.lattice (U.g c) ↔ ∃ t, Datum.point N (U.g c) (atom U t) = x :=
  ⟨fun ⟨a, h, e⟩ => ⟨a.1, eq_atom U z h ▸ e⟩, fun ⟨t, e⟩ => ⟨_, atom_mem U t, e⟩⟩

theorem eq_zero_of_norm_pt {t : Fin n → ℤ} (h : ‖pt t‖ < 1) : t = 0 :=
  funext fun i => Int.abs_lt_one_iff.1 (by exact_mod_cast (show |(t i : ℝ)| < 1 from (norm_le_pi_norm (pt t) i).trans_lt h))

variable {U}

theorem pure_lattice (cl : U.datum.Clean) {d : ℕ} (dv : d ∣ N.size) (m : x ∈ U.datum.lattice (U.g c)) (e : ∃ b, d • b = x.2) :
    ∃ y ∈ U.datum.lattice (U.g c), d • y = x := by
  obtain ⟨t, rfl⟩ := (mem_lattice_clean U cl.1).1 m
  obtain ⟨b, e⟩ := e
  obtain ⟨A, hA⟩ := cl.2.exists_left_inv
  replace e : A *ᵥ (d • b) = A *ᵥ U.datum.cell *ᵥ fun i => (t i : ZMod N.size) := congrArg _ e
  rw [mulVec_mulVec, hA, one_mulVec, mulVec_smul] at e
  have h (i) : (d : ℤ) ∣ t i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 <| by
    rw [← map_intCast (ZMod.castHom dv (ZMod d)), ← congrFun e i, Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  choose s hs using h
  exact ⟨_, point_mem U c (atom_mem U s), by rw [← map_nsmul, ← map_nsmul]; congr 2; exact (funext hs).symm⟩

variable (h : U.IsSharp c)
include h

theorem le_norm_pos (v) : spacing U * ‖v‖ ≤ ‖pos U c v‖ := by
  have d := den_pos N
  have R := U.box.one_le
  rw [spacing, inv_mul_le_iff₀ (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => abs_le_of_sq_le_sq ?_ (by positivity)
  have a := (Box.heightLE h.point_mem).le_length v
  have b : v i ^ 2 ≤ v ⬝ᵥ v := (sq _).trans_le (Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
  have e : (U.g c *ᵥ v) ⬝ᵥ (U.g c *ᵥ v) = (N.den * ‖pos U c v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, pos_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  simp only [Chart.point, Coord.g_mk, Coord.q_mk, quad, zero_mulVec, dotProduct_zero, zero_add, e] at a
  rw [mul_assoc, mul_pow]
  exact b.trans (a.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) two_ne_zero) (sq_nonneg _)))

theorem pos_injective : Function.Injective (pos U c) := (injective_iff_map_eq_zero _).2 fun v e =>
  norm_le_zero_iff.1 (le_of_mul_le_mul_left (by simpa [e] using le_norm_pos h v) (spacing_pos U))

theorem pos_surjective : Function.Surjective (pos U c) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 (pos_injective h)

theorem eq_zero_of_within (l : w < spacing U) (e : Within w (Datum.point N (U.g c) a) 0) : a = 0 := by
  rw [point_eq] at e
  exact Prod.ext (eq_zero_of_norm_pt ((mul_lt_iff_lt_one_right (spacing_pos U)).1 ((le_norm_pos h _).trans_lt (by simpa using e.2.trans_lt l)))) e.1

theorem point_ne_zero (z : a ≠ 0) : Datum.point N (U.g c) a ≠ 0 := fun e => z (eq_zero_of_within h (spacing_pos U) (e ▸ ⟨rfl, by simp⟩))

theorem eq_of_within (l : w < spacing U) (hx : x ∈ U.datum.lattice (U.g c)) (hy : y ∈ U.datum.lattice (U.g c)) (e : Within w x y) : x = y := by
  obtain ⟨a, -, ha⟩ := sub_mem hx hy
  rw [← sub_eq_zero, ← ha, eq_zero_of_within (a := a) h l (ha ▸ ⟨sub_eq_zero.2 e.1, by simpa using e.2⟩), map_zero]

theorem free_lattice (z : U.datum.tors = ⊥) : Free (U.datum.lattice (U.g c)) := fun x m e => by
  obtain ⟨t, rfl⟩ := (mem_lattice_clean U z).1 m
  rw [point_eq] at e
  rw [eq_zero_of_norm_pt (t := t) (by simp [show pt t = 0 from (map_eq_zero_iff _ (pos_injective h)).1 e]), map_zero, map_zero]

theorem enter_mem : U.enter c ∈ c.times N.mod := h.mem_times h.enter_lt

theorem atoms_enter : c.atoms N (U.enter c) = U.datum.lattice (U.g c) := (h.mem_Ico_iff.1 ⟨le_rfl, h.enter_lt⟩).2

theorem atoms_le (l : t < U.leave c) : c.atoms N t ≤ U.datum.lattice (U.g c) :=
  (c.atoms_mono N (le_max_right _ t)).trans (h.mem_Ico_iff.1 ⟨le_max_left _ _, max_lt h.enter_lt l⟩).2.le

theorem lt_atoms_leave : U.datum.lattice (U.g c) < c.atoms N (U.leave c) := by
  refine ((atoms_enter h).ge.trans (c.atoms_mono N h.enter_lt.le)).lt_of_ne fun e => ?_
  refine c.atoms_ne_core N h.z_eq (enter_mem h) (by rw [h.meets_enter.ball, Datum.rank_ball]) ?_
  rw [atoms_enter h, e, Chain.atoms, c.group_of_notMem _ fun m => (h.mem_Ico_iff.2 ⟨m, e.symm⟩).2.false]

theorem mass_eq {φ : Test (Fin n) ℝ} (f : N.Fits φ) (m : t ∈ Ico (U.enter c) (U.leave c)) : c.mass N.mod t φ = (U.ball c).mass φ := by
  rw [c.mass_eq_ball N (h.mem_times m.2) f, (h.meets m).ball]; rfl

end Grand.Label
