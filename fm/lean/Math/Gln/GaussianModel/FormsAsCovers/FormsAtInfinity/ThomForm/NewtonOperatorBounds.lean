import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.WeaklyBoundedFamilies
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Dilations
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CotangentThomChernForm

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Set Topology MeasureTheory
open scoped ContDiff

variable {n : ℕ} {ι κ : Type} {r w R : ι → ℝ} {x : Point n} {C D : ℝ} {W V : Forms n} {B : FormOperator n} {U : ι → Forms n}

theorem len_eq (u : Fin n → ℂ) : len u = ‖WithLp.toLp 2 u‖ := by simp [len, EuclideanSpace.norm_eq]
theorem len_nonneg (u : Fin n → ℂ) : 0 ≤ len u := Real.sqrt_nonneg _
theorem len_smul (c : ℂ) (u : Fin n → ℂ) : len (c • u) = ‖c‖ * len u := by simp [len_eq, norm_smul]
theorem len_add (u v : Fin n → ℂ) : len (u + v) ≤ len u + len v := by simpa [len_eq] using norm_add_le _ _
theorem le_len (u : Fin n → ℂ) (i) : ‖u i‖ ≤ len u := len_eq u ▸ PiLp.norm_apply_le (WithLp.toLp 2 u) i

theorem len_le (u : Fin n → ℂ) : len u ≤ √n * ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2).trans (by simp))

theorem rho_eq (x : Point n) : rho x = len ((len x.2.1 : ℂ) • (βC · x)) := by
  rw [len_smul]; simp [rho, abs_of_nonneg (len_nonneg _), mul_comm]

theorem rho_nonneg (x : Point n) : 0 ≤ rho x := rho_eq x ▸ len_nonneg _

theorem rho_zoom {t : ℝ} (h : 0 ≤ t) (x : Point n) : rho (zoom t x) = t * rho x := by
  have := len_smul t (βC · x)
  simp only [rho, βC_zoom, zoom_p, ← mul_assoc]; congr 1; simpa [abs_of_nonneg h, Pi.smul_def] using this

theorem continuousOn_rho : ContinuousOn rho (dom n) := by
  have : Continuous (len (n := n)) := by unfold len; fun_prop
  exact (this.comp_continuousOn (continuousOn_pi.2 fun i x hx => ((βC i).smooth x hx).continuousAt.continuousWithinAt)).mul
    (this.comp continuous_snd.fst).continuousOn

def perp (p s : Fin n → ℂ) : Fin n → ℂ := (len p : ℂ) • proj p s

theorem perp_apply (h : x.2.1 ≠ 0) (s : Fin n → ℂ) (j) : perp x.2.1 s j = s j - (∑ a, s a * x.2.1 a) * dualP j x := by
  have : (len x.2.1 : ℂ) ≠ 0 := by exact_mod_cast (len_pos h).ne'
  rw [show s j = ∑ a, s a * if a = j then 1 else 0 by simp]
  simp only [perp, proj, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ell, dualP_apply]
  exact Finset.sum_congr rfl fun a _ => by field_simp

theorem len_mul_norm_dualP_le_one (h : x.2.1 ≠ 0) (j) : len x.2.1 * ‖dualP j x‖ ≤ 1 := by
  have p := len_pos h
  have := le_len x.2.1 j
  simp [dualP_apply]; field_simp; exact this

theorem perp_le (h : x.2.1 ≠ 0) (s : Fin n → ℂ) : ‖perp x.2.1 s‖ ≤ (n + 1) * ‖s‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [perp_apply h, Finset.sum_mul]
  refine (norm_sub_le_of_le (norm_le_pi_norm s j) (norm_sum_le_of_le _ (n := fun _ => ‖s‖ * 1) fun a _ => ?_)).trans_eq (by simp; ring)
  rw [norm_mul, norm_mul, mul_assoc]
  gcongr
  exacts [norm_le_pi_norm s a, le_trans (by gcongr; exact le_len ..) (len_mul_norm_dualP_le_one h j)]

theorem rho_le_shift (hx : x ∈ dom n) {v : Flat n} (l : ‖v‖ ≤ C) : rho x ≤ rho (shift v x) + √n * ((n + 1) * C) * (1 + ‖yAt x‖) := by
  have b (f : Fin n → Period n) : len (perp x.2.1 fun a => v (f a)) ≤ √n * ((n + 1) * C) := by
    grw [len_le, perp_le hx.1]; gcongr
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun _ => norm_le_pi_norm v _).trans l
  have : (len x.2.1 : ℂ) • (βC · x) = (len x.2.1 : ℂ) • (βC · (shift v x)) + (-1 : ℂ) • perp x.2.1 (fun a => v (.inr a)) +
      yAt x • perp x.2.1 fun a => v (.inl a) := by ext i; simp [βC_shift v hx, perp]; ring
  rw [rho_eq, rho_eq, shift_p, this]
  grw [len_add, len_add, len_smul (-1), len_smul (yAt x), b, b]
  simp; linarith

theorem rho_le_drop (hx : x ∈ dom n) : rho x ≤ rho (drop x) + √n * ‖yAt x‖ := by
  have : (len x.2.1 : ℂ) • (βC · x) = (len (drop x).2.1 : ℂ) • (βC · (drop x)) + yAt x • (len x.2.1 : ℂ) • (dualP · x) := by
    ext i; simp [βC_drop hx, show (drop x).2.1 = x.2.1 from rfl]; ring
  have b : ‖(len x.2.1 : ℂ) • (dualP · x)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by simpa [abs_of_nonneg (len_nonneg _)] using len_mul_norm_dualP_le_one hx.1 j
  rw [rho_eq, rho_eq, this]
  grw [len_add, len_smul (yAt x), len_le ((len x.2.1 : ℂ) • (dualP · x)), b]
  linarith

def Supp (C : ℝ) (W : Forms n) : Prop := ∀ x ∈ dom n, C * (1 + ‖yAt x‖) < rho x → W x = 0

theorem vanishes_op {S : Set (Point n)} (o : IsOpen (dom n ∩ S)) (b : B ∈ diffOps n) (h : ∀ x ∈ dom n, x ∈ S → W x = 0) :
    ∀ x ∈ dom n, x ∈ S → B W x = 0 := by
  induction b using Algebra.adjoin_induction generalizing W with
  | mem B m =>
    obtain ⟨k, rfl⟩ | ⟨A, rfl⟩ | ⟨e, X, rfl⟩ := m <;> intro x hx m
    · simp [h x hx m]
    · simp [h x hx m]
    · rw [wd_apply hx, wirtingerDeriv_congr (G := fun _ => 0) (Filter.eventually_of_mem (o.mem_nhds ⟨hx, m⟩) fun y m => h y m.1 m.2), wirtingerDeriv_const]
  | algebraMap c => exact fun x hx m => by simp [h x hx m]
  | add _ _ _ _ a b => exact fun x hx m => by simp [a h x hx m, b h x hx m]
  | mul _ _ _ _ a b => exact a (b h)

namespace Supp

theorem mono (h : Supp C W) (l : C ≤ D) : Supp D W := fun x hx m => h x hx (lt_of_le_of_lt (by gcongr) m)

theorem add (h : Supp C W) (k : Supp D V) : Supp (max C D) (W + V) := fun x hx m => by
  simp [h.mono (le_max_left ..) x hx m, k.mono (le_max_right ..) x hx m]

theorem smul (h : Supp C W) (c : ℂ) : Supp C (c • W) := fun x hx m => by simp [h x hx m]

theorem op (h : Supp C W) (b : B ∈ diffOps n) : Supp C (B W) :=
  vanishes_op (S := (fun x => (yAt x, rho x)) ⁻¹' {z | C * (1 + ‖z.1‖) < z.2}) ((ContinuousOn.prodMk
    (fun x hx => (smooth_yAt x hx).continuousAt.continuousWithinAt) continuousOn_rho).isOpen_inter_preimage isOpen_dom
    (isOpen_lt (by fun_prop) continuous_snd)) b h

theorem dil (h : Supp C W) {t : ℝ} (l : 1 ≤ t) : Supp |C| (dil t W) := fun x hx m => by
  have p := zero_le_one.trans l
  rw [dil_apply, h.mono (le_abs_self C) (zoom t x) hx, map_zero]
  simp only [rho_zoom p, yAt_zoom, norm_mul, Complex.norm_real, Real.norm_of_nonneg p]
  nlinarith [abs_nonneg C]

end Supp

def strong (n : ℕ) (r w : ι → ℝ) : Submodule ℂ (ι → Forms n) where
  carrier := {U | Bdd (dom n) w (fun i => dil (r i) (U i)) ∧ ∃ C, ∀ i, Supp C (dil (r i) (U i))}
  zero_mem' := ⟨(Bdd.zero isOpen_dom).congr (by simp), 0, by simp [Supp]⟩
  add_mem' := fun ⟨a, _, s⟩ ⟨b, _, t⟩ => ⟨(a.add b).congr (by simp), _, fun i => by simpa using (s i).add (t i)⟩
  smul_mem' := fun c _ ⟨a, C, s⟩ => ⟨(a.clm (.lsmul ℝ ℂ c)).congr (by simp), C, fun i => by simpa using (s i).smul c⟩

def weak (n : ℕ) (r w : ι → ℝ) : Submodule ℂ (ι → Forms n) where
  carrier := {U | Weak r w (fun i => dil (r i) (U i)) ∧ ∃ C, ∀ i, Supp C (dil (r i) (U i))}
  zero_mem' := ⟨⟨fun _ => Forms.smooth _, fun _ _ _ _ => (Bdd.zero isOpen_dom).congr (by simp)⟩, 0, by simp [Supp]⟩
  add_mem' := fun ⟨a, _, s⟩ ⟨b, _, t⟩ => ⟨(a.add b).congr (by simp), _, fun i => by simpa using (s i).add (t i)⟩
  smul_mem' := fun c _ ⟨a, C, s⟩ => ⟨(a.clm (.lsmul ℂ ℂ c)).congr (by simp), C, fun i => by simpa using (s i).smul c⟩

theorem strong_index (h : U ∈ strong n r w) (j : κ → ι) (c : κ → ℝ) (C : ℝ) {r' w' : κ → ℝ} {U' : κ → Forms n}
    (e : ∀ a, dil (r' a) (U' a) = (c a : ℂ) • dil (r (j a)) (U (j a))) (l : ∀ a, |c a * w (j a)| ≤ |C| * |w' a|) : U' ∈ strong n r' w' :=
  ⟨(((h.1.reindex j).scale c).index id C l).congr fun a x _ => by simp only [e, Forms.smul_apply]; simp,
    h.2.imp fun _ s a => e a ▸ (s _).smul _⟩

theorem weak_index (h : U ∈ weak n r w) (j : κ → ι) (C : ℝ) {w' : κ → ℝ} (l : ∀ a, |w (j a)| ≤ |C| * |w' a|) :
    (fun a => U (j a)) ∈ weak n (fun a => r (j a)) w' := ⟨h.1.index j C l, h.2.imp fun _ s _ => s _⟩

theorem strong_mono (h : U ∈ strong n r w) (j : κ → ι) (C : ℝ) {w' : κ → ℝ} (l : ∀ a, |w (j a)| ≤ |C| * |w' a|) :
    (fun a => U (j a)) ∈ strong n (fun a => r (j a)) w' := ⟨h.1.index j C l, h.2.imp fun _ s _ => s _⟩

theorem strong_reindex (h : U ∈ strong n r w) (j : κ → ι) : (fun a => U (j a)) ∈ strong n (fun a => r (j a)) fun a => w (j a) :=
  strong_mono h j 1 (by simp)

def keeps (n : ℕ) (r w : ι → ℝ) : Subalgebra ℂ (ι → FormOperator n) where
  carrier := {A | (∀ U ∈ strong n r w, (fun i => A i (U i)) ∈ strong n r w) ∧ ∀ U ∈ weak n r w, (fun i => A i (U i)) ∈ weak n r w}
  mul_mem' a b := ⟨fun U u => a.1 _ (b.1 U u), fun U u => a.2 _ (b.2 U u)⟩
  add_mem' a b := ⟨fun U u => (strong n r w).add_mem (a.1 U u) (b.1 U u), fun U u => (weak n r w).add_mem (a.2 U u) (b.2 U u)⟩
  algebraMap_mem' c := ⟨fun _ => (strong n r w).smul_mem c, fun _ => (weak n r w).smul_mem c⟩

theorem smul_keeps {A : ι → FormOperator n} (a : A ∈ keeps n r w) {c : ι → ℝ} (l : ∀ i, |c i| ≤ 1) : (fun i => (c i : ℂ) • A i) ∈ keeps n r w := by
  have k (i) : |c i * w i| ≤ |1| * |w i| := by simpa using mul_le_of_le_one_left (abs_nonneg (w i)) (l i)
  refine ⟨fun U u => strong_index (a.1 U u) id c 1 (fun _ => by rw [LinearMap.smul_apply, map_smul]; rfl) k, fun U u => ?_⟩
  obtain ⟨b, C, s⟩ := a.2 U u
  exact ⟨((b.scale c).index id 1 k).congr fun i x _ => by simp only [LinearMap.smul_apply, map_smul, Forms.smul_apply]; simp,
    C, fun i => by simpa only [LinearMap.smul_apply, map_smul] using (s i).smul (c i)⟩

theorem diff_induction {P : (ι → Point n → ExteriorFockSpace (Idx n)) → Prop} (b : B ∈ diffOps n)
    (congr : ∀ {U V}, P U → (∀ i, ∀ x ∈ dom n, V i x = U i x) → P V) (add : ∀ {U V}, P U → P V → P fun i x => U i x + V i x)
    (clm : ∀ {U} (A : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n)), P U → P fun i x => A (U i x))
    (times : ∀ {U} (h : Coef n), P U → P fun i x => h x • U i x) (der : ∀ {U X}, Smooth X → P U → P fun i x => fderiv ℝ (U i) x (X x))
    (u : P fun i => U i) : P fun i => B (U i) := by
  induction b using Algebra.adjoin_induction generalizing U with
  | mem B m =>
    obtain ⟨k, rfl⟩ | ⟨A, rfl⟩ | ⟨e, X, rfl⟩ := m
    · exact times k u
    · exact clm A u
    · exact congr (clm (.lsmul ℂ ℂ (2⁻¹ : ℂ)) (add (der X.smooth u) (clm (.lsmul ℂ ℂ (-tw e Complex.I))
        (der (fun x hx => (X.smooth x hx).const_smul Complex.I) u)))) fun i x hx => by simp [wd_apply hx, wirtingerDeriv, sub_eq_add_neg]
  | algebraMap c => exact clm (.lsmul ℂ ℂ c) u
  | add _ _ _ _ a b => exact add (a u) (b u)
  | mul _ _ _ _ a b => exact a (b u)

theorem Bdd.op (u : Bdd (dom n) w fun i => U i) (b : B ∈ diffOps n) : Bdd (dom n) w fun i => B (U i) :=
  diff_induction b .congr .add (fun A u => u.clm (A.restrictScalars ℝ)) (fun h => (Bdd.const isOpen_dom h.smooth).smul)
    (fun s u => u.along (.const isOpen_dom s)) u

theorem dil_conv {Ω : Type} [MeasurableSpace Ω] (k : Kernel n Ω) (t r : ℝ) (W : Forms n) (hx : x ∈ dom n) :
    dil r (conv k (t * r) W) x = ∫ a, k.φ a • dil r W (glide r (t • k.pos a) x) ∂k.μ := by
  have e (v : Flat n) : zoom r (glide r v x) = shift (r • v) (zoom r x) := by
    ext <;> simp [glide, shift, frameAt, gen, proj, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have m : zoom r x ∈ dom n := hx
  simp only [dil_apply, conv_apply k _ W m, ← (stretch r).integral_comp_comm (conv_integrable k _ W m), map_smul, e, smul_smul, mul_comm]

variable (m : ∀ i, r i ∈ Ioc 0 1)
include m

theorem strong_le : strong n r w ≤ weak n r w := fun _ u => ⟨u.1.weak fun i => Ioc_subset_Icc_self (m i), u.2⟩

theorem homog_keeps {k} (b : B ∈ diffOps n) (h : B ∈ homog n k) : (fun i => (r i : ℂ) ^ (-k) • B) ∈ keeps n r w := by
  have l (i) := Ioc_subset_Icc_self (m i)
  have e (i) (W : Forms n) : dil (r i) (((r i : ℂ) ^ (-k) • B) W) = B (dil (r i) W) := by
    rw [LinearMap.smul_apply, map_smul, h _ (m i).1.ne', smul_smul, ← zpow_add₀ (by simpa using (m i).1.ne')]; simp
  refine ⟨fun U u => ⟨?_, ?_⟩, fun U u => ⟨?_, ?_⟩⟩ <;> simp only [e]
  exacts [u.1.op b, u.2.imp fun _ s i => (s i).op b, diff_induction b .congr .add (fun A u => u.clm A) (fun h u => u.mul l h.smooth)
    (fun s u => u.along l s) u.1, u.2.imp fun _ s i => (s i).op b]

theorem level_keeps (b : B ∈ diffOps n) (h : B ∈ level n) : (fun _ => B) ∈ keeps n r w := by simpa using homog_keeps (w := w) m b h

theorem theta_keeps (e) : (fun _ => theta e) ∈ keeps n r w := by
  convert smul_keeps (homog_keeps (w := w) m (ops_le (theta_mem (n := n) e)) (theta_homog e)) (c := r)
    fun i => by rw [abs_of_pos (m i).1]; exact (m i).2 using 2 with i
  rw [smul_smul]; simp [(m i).1.ne']

theorem d₁_keeps : (fun _ => d₁) ∈ keeps n r w :=
  (keeps n r w).add_mem (level_keeps m (ops_le (del_mem _)) (del_level _)) (theta_keeps m _)

theorem d₂_keeps : (fun _ => d₂) ∈ keeps n r w :=
  (keeps n r w).sub_mem (level_keeps m (ops_le (del_mem _)) (del_level _)) (theta_keeps m _)

variable (l : ∀ i, R i ∈ Ioc 0 (r i))
include l

theorem conv_keeps {Ω : Type} [MeasurableSpace Ω] (k : Kernel n Ω) : (fun i => conv k (R i)) ∈ keeps n r w := by
  have t (i) : R i / r i ∈ Icc 0 1 := ⟨(div_pos (l i).1 (m i).1).le, (div_le_one (m i).1).2 (l i).2⟩
  have e (W : ι → Forms n) (i x) (hx : x ∈ dom n) := div_mul_cancel₀ (R i) (m i).1.ne' ▸ dil_conv k (R i / r i) (r i) (W i) hx
  have s {U : ι → Forms n} : (∃ C, ∀ i, Supp C (dil (r i) (U i))) → ∃ C, ∀ i, Supp C (dil (r i) (conv k (R i) (U i))) := by
    rintro ⟨C, s⟩
    obtain ⟨b, c⟩ := k.bounded
    refine ⟨C + √n * ((n + 1) * b), fun i x hx g => (e U i x hx).trans (integral_eq_zero_of_ae (.of_forall fun a => ?_))⟩
    refine smul_eq_zero.2 (or_iff_not_imp_left.2 fun z => s i _ (by simpa) ?_)
    have := rho_le_shift hx (v := fun j => (r i : ℂ) ^ (Sum.elim 1 0 j : ℕ) * ((R i / r i) • k.pos a) j) (C := b)
      (((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
        rw [norm_mul, norm_pow, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (m i).1.le, Real.norm_of_nonneg (t i).1]
        exact (mul_le_of_le_one_left (mul_nonneg (t i).1 (norm_nonneg _)) (pow_le_one₀ (m i).1.le (m i).2)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (t i).2).trans (norm_le_pi_norm _ j))).trans (c a z))
    rw [glide, yAt_shift _ hx]; linarith
  exact ⟨fun U u => ⟨(u.1.conv k (fun i => Ioc_subset_Icc_self (m i)) t).congr (e U), s u.2⟩,
    fun U u => ⟨(u.1.conv k t).congr (e U), s u.2⟩⟩

theorem K₀_gains : (fun i => (r i / R i : ℂ) ^ 2 • K₀ (R i)) ∈ keeps n r w := by
  have i (e a) : iota e a ∈ homog n (-1) := contractOp_homog e fun a t _ x => by cases a <;> simp [row]
  have a := homog_keeps (w := w) (k := -2) m (ops_le lefschetz_mem) (sum_mem fun a _ => homog_mul (i _ a) (i _ a))
  convert mul_mem (mul_mem (level_keeps m (ops_le gauge_mem.1.1) gauge_level.1) (mul_mem a (conv_keeps m l (green n))))
    (level_keeps m (ops_le gauge_mem.1.2) gauge_level.2) using 1
  funext i
  simp only [Pi.mul_apply, K₀, smul_smul, smul_mul_assoc, mul_smul_comm, ← mul_pow, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (l i).1.ne')]
  rfl

theorem of_gains {A : ι → FormOperator n} (a : (fun i => (r i / R i : ℂ) ^ 2 • A i) ∈ keeps n r w) : A ∈ keeps n r w := by
  convert smul_keeps a (c := fun i => (R i / r i) ^ 2) fun i => by
    rw [abs_sq]; exact pow_le_one₀ (div_pos (l i).1 (m i).1).le ((div_le_one (m i).1).2 (l i).2) using 2 with i
  rw [smul_smul]; push_cast; simp [← mul_pow, (m i).1.ne', (l i).1.ne']

theorem step_keeps : (fun i => 1 - hat (K₀ (R i))) ∈ keeps n r w := by
  have k := of_gains (n := n) (w := w) m l (K₀_gains m l)
  have a := d₁_keeps (n := n) (w := w) m
  have b := d₂_keeps (n := n) (w := w) m
  have := sub_mem (one_mem (keeps n r w)) (sub_mem (add_mem (sub_mem (mul_mem (mul_mem a b) k) (mul_mem (mul_mem a k) b))
    (mul_mem (mul_mem b k) a)) (mul_mem (mul_mem k b) a))
  simpa only [Pi.mul_def, Pi.sub_def, Pi.add_def, Pi.one_def, hat] using this

theorem P_keeps : (fun i => P (R i)) ∈ keeps n r w := by
  simpa only [Pi.pow_def, P] using pow_mem (step_keeps (n := n) (w := w) m l) (2 * n + 1)

theorem K_gains : (fun i => (r i / R i : ℂ) ^ 2 • K (R i)) ∈ keeps n r w := by
  convert mul_mem (K₀_gains (n := n) (w := w) m l) (sum_mem (t := .range (2 * n + 1)) fun k _ => pow_mem (step_keeps m l) k) using 1
  funext i; simp [K]

theorem P_mapsWeakToStrong {c : ℝ} (c0 : c ≠ 0) (e : ∀ i, R i = c * r i) (u : U ∈ weak n r w) : (fun i => P (R i) (U i)) ∈ strong n r w := by
  obtain ⟨φ, -, -, s⟩ := exists_step (n := n)
  obtain ⟨ψ, d⟩ := mollify_dilate φ c0
  have a := step_keeps (n := n) (w := w) m l
  have b := conv_keeps (w := w) m l φ.kernel
  suffices ∀ k j, 2 * n < j + k → (∀ i, ∀ x ∈ dom n, U i x ∈ deep n j) → (fun i => ((1 - hat (K₀ (R i))) ^ k) (U i)) ∈ strong n r w from
    this _ 0 (by omega) fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  intro k
  induction k generalizing U with
  | zero =>
    intro j g z
    convert (strong n r w).zero_mem using 2 with i
    exact Forms.ext fun x hx => funext fun s => z i x hx s
      ((Finset.sum_le_sum_of_subset s.subset_univ).trans_lt (by simp [isP]; omega))
  | succ k ih =>
    intro j g z
    have v : (fun i => mollify φ (R i) (U i)) ∈ strong n r w := by
      obtain ⟨t, p⟩ := ψ.bounded
      refine ⟨(u.1.mean id (c := t) (φ := fun _ z => ψ z.2) ⟨isOpen_dom, .const (isOpen_dom.preimage continuous_fst)
        fun _ _ => (ψ.smooth.comp contDiff_snd).contDiffAt, fun _ _ _ v l => by_contra fun h => (p v h).not_gt l⟩).congr
        fun i x hx => ?_, (b.2 U u).2⟩
      simpa [e, d, Bump.kernel] using (show dil (r i) (mollify ψ (1 * r i) (U i)) x = _ from dil_conv ψ.kernel 1 (r i) (U i) hx)
    convert add_mem ((pow_mem a k).1 _ v) (ih ((sub_mem a b).2 U u) (j + 1) (by omega) fun i => s (R i) j _ (z i)) using 1
    funext i
    change _ = ((1 - hat (K₀ (R i))) ^ k) _ + ((1 - hat (K₀ (R i))) ^ k) ((1 - hat (K₀ (R i)) : FormOperator n) (U i) - mollify φ (R i) (U i))
    rw [← map_add, add_sub_cancel, pow_succ]; rfl

end FormsAsCovers.Infinity.Thom
