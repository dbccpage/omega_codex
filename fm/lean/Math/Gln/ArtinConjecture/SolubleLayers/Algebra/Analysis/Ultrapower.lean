import Mathlib

namespace ArtinSoluble

open Filter Topology

namespace Ultra

variable (F : Type) [NormedField F]

def bdd : Subalgebra F (ℕ → F) where
  carrier := {a | ∃ C : ℝ, ∀ᶠ m in hyperfilter ℕ, ‖a m‖ ≤ C}
  mul_mem' := fun ⟨C, h⟩ ⟨D, k⟩ => ⟨C * D, (h.and k).mono fun _ h => norm_mul_le_of_le h.1 h.2⟩
  add_mem' := fun ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, (h.and k).mono fun _ h => norm_add_le_of_le h.1 h.2⟩
  algebraMap_mem' r := ⟨‖r‖, .of_forall fun _ => le_rfl⟩

variable {F}

theorem exists_tendsto (a : bdd F) : ∃ r, Tendsto (fun m => ‖a.1 m‖) (hyperfilter ℕ) (𝓝 r) := by
  obtain ⟨C, h⟩ := a.2
  obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map fun m => ‖a.1 m‖)
    (Ultrafilter.mem_map.2 (h.mono fun m h => ⟨norm_nonneg _, h⟩))
  exact ⟨r, hr⟩

variable (F) in
def null : Ideal (bdd F) where
  carrier := {a | Tendsto a.1 (hyperfilter ℕ) (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {a b} h k := by
    have := Tendsto.add h k
    rwa [add_zero] at this
  smul_mem' c _ h := isBoundedUnder_le_mul_tendsto_zero (f := c.1) c.2 h

instance : (null F).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => one_ne_zero (α := F)
    (tendsto_nhds_unique tendsto_const_nhds h), fun J a hJ ha haJ => ?_⟩
  obtain ⟨r, hr⟩ := exists_tendsto a
  have h0 : r ≠ 0 := fun h => ha (tendsto_zero_iff_norm_tendsto_zero.2 (h ▸ hr))
  let b : bdd F := ⟨a.1⁻¹, r⁻¹ + 1, by
    simpa using (hr.inv₀ h0).eventually_le_const (lt_add_one _)⟩
  have : 1 - b * a ∈ null F := tendsto_const_nhds.congr' <| (hr.eventually_ne h0).mono fun m h => by
    simp [b, norm_ne_zero_iff.1 h]
  simpa using J.add_mem (hJ this) (J.mul_mem_left b haJ)

end Ultra

def Ultra (F : Type) [NormedField F] : Type := Ultra.bdd F ⧸ Ultra.null F

namespace Ultra

variable {F : Type} [NormedField F]

attribute [local instance] Ideal.Quotient.field in
noncomputable instance instField : Field (Ultra F) := inferInstanceAs (Field (bdd F ⧸ null F))

noncomputable def mk : bdd F →+* Ultra F := Ideal.Quotient.mk (null F)

noncomputable instance instAlgebra : Algebra F (Ultra F) := (mk.comp (algebraMap F (bdd F))).toAlgebra

def HasLim (a : ℕ → F) (z : Ultra F) : Prop := ∃ h : a ∈ bdd F, mk ⟨a, h⟩ = z

variable {a b : ℕ → F} {z w : Ultra F}

theorem exists_seq (z : Ultra F) : ∃ a, HasLim a z := by
  obtain ⟨a, h⟩ := Ideal.Quotient.mk_surjective (I := null F) z
  exact ⟨a, a.2, h⟩

theorem exists_hasLim {C : ℝ} (h : ∀ᶠ m in hyperfilter ℕ, ‖a m‖ ≤ C) : ∃ z, HasLim a z :=
  ⟨_, ⟨C, h⟩, rfl⟩

theorem HasLim.unique (h : HasLim a z) (k : HasLim a w) : z = w := h.2.symm.trans k.2

theorem HasLim.const (c : F) : HasLim (fun _ => c) (algebraMap F (Ultra F) c) :=
  ⟨(bdd F).algebraMap_mem c, rfl⟩

theorem HasLim.zero : HasLim (fun _ => (0 : F)) 0 := by simpa using HasLim.const (0 : F)

theorem HasLim.one : HasLim (fun _ => (1 : F)) 1 := by simpa using HasLim.const (1 : F)

theorem HasLim.add (h : HasLim a z) (k : HasLim b w) : HasLim (fun m => a m + b m) (z + w) := by
  obtain ⟨h, rfl⟩ := h; obtain ⟨k, rfl⟩ := k; exact ⟨add_mem h k, map_add mk ⟨a, h⟩ ⟨b, k⟩⟩

theorem HasLim.sub (h : HasLim a z) (k : HasLim b w) : HasLim (fun m => a m - b m) (z - w) := by
  obtain ⟨h, rfl⟩ := h; obtain ⟨k, rfl⟩ := k; exact ⟨sub_mem h k, map_sub mk ⟨a, h⟩ ⟨b, k⟩⟩

theorem HasLim.mul (h : HasLim a z) (k : HasLim b w) : HasLim (fun m => a m * b m) (z * w) := by
  obtain ⟨h, rfl⟩ := h; obtain ⟨k, rfl⟩ := k; exact ⟨mul_mem h k, map_mul mk ⟨a, h⟩ ⟨b, k⟩⟩

theorem HasLim.neg (h : HasLim a z) : HasLim (fun m => -a m) (-z) := by
  simpa using HasLim.zero.sub h

theorem HasLim.pow (h : HasLim a z) (n : ℕ) : HasLim (fun m => a m ^ n) (z ^ n) := by
  obtain ⟨h, rfl⟩ := h; exact ⟨pow_mem h n, map_pow mk ⟨a, h⟩ n⟩

theorem HasLim.sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → F} {z : ι → Ultra F}
    (h : ∀ i ∈ s, HasLim (a i) (z i)) : HasLim (fun m => ∑ i ∈ s, a i m) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasLim.zero
  | cons i s hi ih =>
    simp only [Finset.sum_cons, Finset.forall_mem_cons] at h ⊢; exact h.1.add (ih h.2)

theorem HasLim.prod {ι : Type*} (s : Finset ι) {a : ι → ℕ → F} {z : ι → Ultra F}
    (h : ∀ i ∈ s, HasLim (a i) (z i)) : HasLim (fun m => ∏ i ∈ s, a i m) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasLim.one
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.forall_mem_cons] at h ⊢; exact h.1.mul (ih h.2)

theorem hasLim_zero_iff : HasLim a 0 ↔ Tendsto a (hyperfilter ℕ) (𝓝 0) := by
  refine ⟨fun ⟨h, k⟩ => (Ideal.Quotient.eq_zero_iff_mem (I := null F)).1 k, fun h => ?_⟩
  exact ⟨⟨1, h.norm.eventually_le_const (by simp)⟩,
    (Ideal.Quotient.eq_zero_iff_mem (I := null F)).2 h⟩

theorem HasLim.of_sub (h : HasLim a z) (k : Tendsto (fun m => b m - a m) (hyperfilter ℕ) (𝓝 0)) :
    HasLim b z := by simpa using h.add (hasLim_zero_iff.2 k)

theorem HasLim.congr (h : HasLim a z) (k : ∀ᶠ m in hyperfilter ℕ, a m = b m) : HasLim b z :=
  h.of_sub (tendsto_const_nhds.congr' (k.mono fun m h => by simp [h]))

theorem hasLim_const_iff {c : F} :
    HasLim a (algebraMap F (Ultra F) c) ↔ Tendsto a (hyperfilter ℕ) (𝓝 c) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact ⟨fun h => hasLim_zero_iff.1 (by simpa using h.sub (.const c)), (HasLim.const c).of_sub⟩

theorem exists_norm (z : Ultra F) :
    ∃ r, ∀ a, HasLim a z → Tendsto (fun m => ‖a m‖) (hyperfilter ℕ) (𝓝 r) := by
  obtain ⟨b, hb⟩ := exists_seq z
  obtain ⟨r, hr⟩ := exists_tendsto ⟨b, hb.1⟩
  refine ⟨r, fun a ha => hr.congr_dist ?_⟩
  have := hb.sub ha
  rw [sub_self, hasLim_zero_iff, tendsto_zero_iff_norm_tendsto_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_norm_norm_le _ _) this

noncomputable def abv : AbsoluteValue (Ultra F) ℝ :=
  have H := fun z : Ultra F => (exists_norm z).choose_spec
  { toFun z := (exists_norm z).choose
    map_mul' z w := by
      obtain ⟨a, ha⟩ := exists_seq z; obtain ⟨b, hb⟩ := exists_seq w
      exact tendsto_nhds_unique (H _ _ (ha.mul hb)) (by
        simpa only [norm_mul] using (H _ _ ha).mul (H _ _ hb))
    nonneg' z := by
      obtain ⟨a, ha⟩ := exists_seq z
      exact ge_of_tendsto' (H _ _ ha) fun _ => norm_nonneg _
    eq_zero' z := by
      obtain ⟨a, ha⟩ := exists_seq z
      refine ⟨fun h => ha.unique (hasLim_zero_iff.2 (tendsto_zero_iff_norm_tendsto_zero.2 ?_)), ?_⟩
      · exact h ▸ H _ _ ha
      · rintro rfl; exact tendsto_nhds_unique (H _ _ .zero) (by simp)
    add_le' z w := by
      obtain ⟨a, ha⟩ := exists_seq z; obtain ⟨b, hb⟩ := exists_seq w
      exact le_of_tendsto_of_tendsto' (H _ _ (ha.add hb)) ((H _ _ ha).add (H _ _ hb))
        fun _ => norm_add_le _ _ }

noncomputable instance : NormedField (Ultra F) := abv.toNormedField

theorem HasLim.tendsto_norm (h : HasLim a z) : Tendsto (fun m => ‖a m‖) (hyperfilter ℕ) (𝓝 ‖z‖) :=
  (exists_norm z).choose_spec a h

theorem HasLim.norm_le (h : HasLim a z) {C : ℝ} (k : ∀ᶠ m in hyperfilter ℕ, ‖a m‖ ≤ C) : ‖z‖ ≤ C :=
  le_of_tendsto h.tendsto_norm k

theorem HasLim.eventually_lt (h : HasLim a z) {C : ℝ} (k : ‖z‖ < C) :
    ∀ᶠ m in hyperfilter ℕ, ‖a m‖ < C := h.tendsto_norm.eventually_lt_const k

theorem norm_const (c : F) : ‖algebraMap F (Ultra F) c‖ = ‖c‖ :=
  tendsto_nhds_unique (HasLim.const c).tendsto_norm tendsto_const_nhds

noncomputable instance instNormedAlgebra : NormedAlgebra F (Ultra F) where
  norm_smul_le c z := by rw [Algebra.smul_def, norm_mul, norm_const]

instance instCharZero [CharZero F] : CharZero (Ultra F) :=
  charZero_of_injective_algebraMap (algebraMap F (Ultra F)).injective

instance [IsUltrametricDist F] : IsUltrametricDist (Ultra F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun z w => by
    obtain ⟨a, ha⟩ := exists_seq z; obtain ⟨b, hb⟩ := exists_seq w
    exact le_of_tendsto_of_tendsto' (ha.add hb).tendsto_norm (ha.tendsto_norm.max hb.tendsto_norm)
      fun _ => IsUltrametricDist.norm_add_le_max _ _

noncomputable instance {F : Type} [NontriviallyNormedField F] : NontriviallyNormedField (Ultra F) where
  non_trivial := by
    obtain ⟨c, h⟩ := NontriviallyNormedField.non_trivial (α := F)
    exact ⟨algebraMap F _ c, by rwa [norm_const]⟩

theorem HasLim.of_approx (h : ∀ e > 0, ∃ b w, HasLim b w ∧ ‖z - w‖ ≤ e ∧
    ∀ᶠ m in hyperfilter ℕ, ‖a m - b m‖ ≤ e) : HasLim a z := by
  obtain ⟨y, hy⟩ : ∃ y, HasLim a y := by
    obtain ⟨b, w, hb, -, k⟩ := h 1 one_pos
    obtain ⟨y, hy⟩ := exists_hasLim k
    exact ⟨y + w, by simpa using hy.add hb⟩
  refine (eq_of_forall_dist_le fun e he => ?_ : y = z) ▸ hy
  obtain ⟨b, w, hb, k1, k2⟩ := h (e / 2) (half_pos he)
  have := dist_triangle_right y z w
  have k3 := (hy.sub hb).norm_le k2
  simp only [dist_eq_norm] at this ⊢
  linarith

theorem exists_diag {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ m in hyperfilter ℕ, P n m) :
    ∃ j : ℕ → ℕ, ∀ n, ∀ᶠ m in hyperfilter ℕ, n ≤ j m ∧ P (j m) m := by
  classical
  refine ⟨fun m => Nat.findGreatest (P · m) m, fun n => ?_⟩
  filter_upwards [h n, Nat.hyperfilter_le_atTop (eventually_ge_atTop n)] with m h1 h2
  exact ⟨Nat.le_findGreatest h2 h1, Nat.findGreatest_spec (P := (P · m)) h2 h1⟩

instance instCompleteSpace : CompleteSpace (Ultra F) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  choose a ha using fun n => exists_seq (u n)
  obtain ⟨j, hj⟩ := exists_diag (P := fun n m => ∀ i ∈ Finset.Iic n, ‖a n m - a i m‖ < (1 / 2 : ℝ) ^ i)
    fun n => (eventually_all_finset _).2 fun i hi => ((ha n).sub (ha i)).eventually_lt <| by
      rw [← dist_eq_norm]; exact hu i n i (Finset.mem_Iic.1 hi) le_rfl
  have k : ∀ n, ∀ᶠ m in hyperfilter ℕ, ‖a (j m) m - a n m‖ ≤ (1 / 2 : ℝ) ^ n := fun n =>
    (hj n).mono fun m h => (h.2 n (Finset.mem_Iic.2 h.1)).le
  obtain ⟨y, hy⟩ := exists_hasLim (k 0)
  have hz : HasLim (fun m => a (j m) m) (y + u 0) := by simpa using hy.add (ha 0)
  refine ⟨y + u 0, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))⟩
  rw [dist_comm, dist_eq_norm]
  exact (hz.sub (ha n)).norm_le (k n)

theorem HasLim.inv (h : HasLim a z) (hz : z ≠ 0) : HasLim (fun m => (a m)⁻¹) z⁻¹ := by
  have h0 := norm_ne_zero_iff.2 hz
  obtain ⟨y, hy⟩ := exists_hasLim (a := fun m => (a m)⁻¹) (C := ‖z‖⁻¹ + 1) (by
    simpa using (h.tendsto_norm.inv₀ h0).eventually_le_const (lt_add_one _))
  have : y * z = 1 := ((hy.mul h).congr ((h.tendsto_norm.eventually_ne h0).mono fun m h =>
    inv_mul_cancel₀ (norm_ne_zero_iff.1 h))).unique .one
  rwa [← eq_inv_of_mul_eq_one_left this]

open Polynomial in
instance [IsAlgClosed F] : IsAlgClosed (Ultra F) := by
  refine IsAlgClosed.of_exists_root _ fun P hP hi => ?_
  choose c hc using fun i => exists_seq (P.coeff i)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hi.natDegree_pos.ne'
  have : ∀ m, ∃ x : F, x ^ (n + 1) + ∑ i : Fin (n + 1), c i m * x ^ (i : ℕ) = 0 := fun m => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ (n + 1) + ∑ i : Fin (n + 1), C (c i m) * X ^ (i : ℕ)) (by
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _), degree_X_pow]
      exact_mod_cast n.succ_ne_zero)
    exact ⟨x, by simpa [eval_finsetSum] using hx⟩
  choose x hx using this
  have hb : ∀ m, ‖x m‖ ≤ max 1 (∑ i : Fin (n + 1), ‖c i m‖) := fun m => by
    rcases le_or_gt ‖x m‖ 1 with h | h
    · exact le_max_of_le_left h
    refine le_max_of_le_right (le_of_mul_le_mul_right (a := ‖x m‖ ^ n) ?_ (by positivity))
    rw [← pow_succ', ← norm_pow, eq_neg_of_add_eq_zero_left (hx m), norm_neg, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (Nat.lt_succ_iff.1 i.2)) (norm_nonneg _)
  obtain ⟨y, hy⟩ := exists_hasLim (a := x) ((((tendsto_const_nhds (x := (1 : ℝ))).max
    (tendsto_finsetSum Finset.univ fun (i : Fin (n + 1)) _ => (hc i).tendsto_norm)).eventually_le_const
      (lt_add_one _)).mono fun m h => (hb m).trans h)
  refine ⟨y, ?_⟩
  have := (((hy.pow (n + 1)).add (HasLim.sum Finset.univ fun (i : Fin (n + 1)) _ =>
    (hc i).mul (hy.pow i))).congr (.of_forall hx)).unique .zero
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, hn, Finset.sum_range, ← this]
  ring

end Ultra

end ArtinSoluble
