import Gln.GaussianModel.FiniteCovers.CostFunction.BaseFibreExchange.ConstrainedPolynomials
import Gln.GaussianModel.FiniteCovers.Probes.Layers.StripHeight
import Gln.GaussianModel.FiniteCovers.Probes.Basic

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Probes Probes.Layers

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {ι : Type} [Fintype ι] {X : L.Sub Unit} {φ ψ : Z → ℝ}
  {U : ι → Set Z} {A : ι → L.Sub Unit} {b : Bool} {w : ℕ} {s h ξ ℓ t : ℝ}

abbrev cellwiseSubspace (b : Bool) (w : ℕ) (U : ι → Set Z) (A : ι → L.Sub Unit) (ψ : Z → ℝ) : L.Sub Unit := obey P b w (fun i => (U i).indicator ψ) A

def deficit (U : ι → Set Z) (A : ι → L.Sub Unit) (ψ : Z → ℝ) : ℝ := ∑ i, mass ((U i).indicator ψ) * (1 - rk (A i))

def moved (b : Bool) (t : ℝ) (A : L.Sub Unit) : L.Sub Unit := bif b then A else P.c.tr (Z.real t) A

theorem open_cell (o : IsOpenProfile ψ) {V : Set Z} (v : IsOpen V) : IsOpenProfile (V.indicator ψ) := Trace.isOpenProfile_indicator o v

omit [Fintype ι] in
theorem part {S : Finset ι} (c : IsPartition 1 S U) (ψ) : IsPartition ψ S U := c.mono fun _ _ => one_ne_zero

theorem part_preimage (c : IsPartition 1 .univ U) {e : Z → Z} (k : Continuous e) (m : MeasurePreserving e) : IsPartition 1 .univ (e ⁻¹' U ·) :=
  ⟨fun i => (c.isOpen i).preimage k, fun i a j b ne => Disjoint.preimage (s := U i) (t := U j) e (c.disjoint a b ne),
    (m.quasiMeasurePreserving.ae c.ae).mono fun z h _ => by simpa using h⟩

theorem deficit_mem (c : IsPartition 1 .univ U) (o : IsOpenProfile ψ) : deficit U A ψ ∈ Icc 0 (mass ψ) :=
  have n i := mass_nonneg (open_cell o (c.isOpen i)).profile
  ⟨Finset.sum_nonneg fun i _ => mul_nonneg (n i) (sub_nonneg.2 (rk_le_one _)),
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (n i) (by simp)).trans_eq ((part c ψ).sum_mass o.profile.integrable)⟩

theorem comass_le (p : IsProfile φ) (l : ∀ z, φ z ≠ 0 → Z.pos z ≤ t) : comass φ ≤ exp t * mass φ := by
  rw [mass, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (Z.exp_pos z).le (p.nonneg z)) (p.integrable.const_mul _) (.of_forall fun z => ?_)
  by_cases e : φ z = 0
  exacts [by simp [e], mul_le_mul_of_nonneg_right (exp_le_exp.2 (l z e)) (p.nonneg z)]

theorem mem_of_strip {z : Z} (e : strip h ξ ℓ z ≠ 0) : Z.pos z ∈ Ioo ξ (ξ + ℓ) := mem_of_indicator_ne_zero (s := Z.pos ⁻¹' _) e

theorem comass_strip_le (p : 0 ≤ h) (l : 0 ≤ ℓ) : comass (strip h ξ ℓ : Z → ℝ) ≤ exp (ξ + ℓ) * (h * ℓ) :=
  mass_strip (Z := Z) (h := h) (ξ := ξ) l ▸ comass_le (open_strip p ξ ℓ).profile fun _ e => (mem_of_strip e).2.le

theorem strip_eq (h t ξ ℓ : ℝ) : strip h (t + ξ) ℓ = h • Z.shift (Z.real t) (strip 1 ξ ℓ) := by
  ext z; simp only [Pi.smul_apply, Flow.shift, strip_apply, Z.pos_mul, Z.pos_inv, Z.pos_real, smul_eq_mul]; grind

theorem exp_le_sq (p : 0 ≤ ℓ) (l : ℓ ≤ 1 / 2) : exp ℓ ≤ 1 + ℓ + ℓ ^ 2 := by
  linarith [(abs_le.1 (abs_exp_sub_one_sub_id_le (x := ℓ) (by rw [abs_of_nonneg p]; linarith))).2]

theorem exp_le_two_mul (p : 0 ≤ ℓ) (l : ℓ ≤ 1 / 2) : exp ℓ ≤ 1 + 2 * ℓ := by nlinarith [exp_le_sq p l]

theorem fin_strip (p : 0 ≤ h) (ξ ℓ) : P.Fin (strip h ξ ℓ) := Crossings.square_finite_band _ p

theorem exists_energy : ∃ B ≥ 0, ∀ h ≥ 0, ∀ ξ, ∀ ℓ ∈ Icc 0 (1 / 2), P.E (strip h ξ ℓ) ≤ h ^ 2 * (B * exp ξ) := by
  obtain ⟨B, n, k⟩ := exists_ht_strip P
  refine ⟨2 * B, by positivity, fun h p ξ ℓ l => ?_⟩
  have f := fin_strip P zero_le_one ξ ℓ
  have e := P.ht_K Nat.one_pos f (by rw [mass_strip l.1]; norm_num; linarith [l.2])
  have k := k (w := 1) (ℓ := ℓ) ξ zero_le_one ⟨l.1, by linarith [l.2]⟩ (by norm_num; linarith [l.2])
  rw [show (strip h ξ ℓ : Z → ℝ) = h • strip 1 ξ ℓ by simpa using strip_eq (Z := Z) h 0 ξ ℓ, Plane.E, (f.smul p).2]
  rw [mass_strip l.1, Nat.cast_one] at e
  gcongr; nlinarith [comass_nonneg f.profile, l.2]

theorem exists_slopes : ∃ C ≥ 0, ∀ ⦃w : ℕ⦄ ⦃h ξ ℓ : ℝ⦄ ⦃Y⦄, 0 ≤ h → ℓ ∈ Icc 0 (1 / 2) → h * ℓ < w → Bdl Y → P.K w (strip h ξ ℓ) ≤ Y →
    exp ξ * ((w - C * h) * cork Y) ≤ ht Y := by
  obtain ⟨p, g⟩ := P.eventually_good.exists
  have lp : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))
  refine ⟨1 + log p, by linarith, fun w h ξ ℓ Y ph l m y le => ?_⟩
  have μ := mul_nonneg ph l.1
  have n : 0 < w := Nat.cast_pos.1 (μ.trans_lt m)
  have o := (open_strip (Z := Z) ph ξ ℓ).profile
  have e := mass_strip (Z := Z) (h := h) (ξ := ξ) l.1
  have x := P.neutral_of_const (P.const_mult w p (w - h * ℓ))
  have top : P.mult w p (w - h * ℓ) ⊔ Y = ⊤ := by
    refine top_unique ((eq_of_le_of_rk_le le_top ?_).ge.trans (sup_le_sup_left le _))
    have i := P.rk_van_K n (P.regular_prime p (w - h * ℓ)) o le_rfl
    rw [P.T_width n, inf_top_eq, P.integral_prime, max_eq_left (sub_nonneg.2 m.le), ← Plane.mult, max_eq_right (by linarith)] at i
    have := congr(w * $(rk_sup_add_inf (P.mult w p (w - h * ℓ)) (P.K w (strip h ξ ℓ))))
    exact (rk_le_one _).trans (le_of_mul_le_mul_left
      (by linarith [P.rk_mult n p (s := w - h * ℓ) ⟨by linarith, by linarith⟩, P.mul_rk_K n o (e ▸ m.le)]) (Nat.cast_pos.2 n))
  refine le_trans (b := (w - h * ℓ - h * log p) * exp ξ * cork Y) (by
    nlinarith [mul_nonneg (mul_nonneg ph (exp_pos ξ).le) (jetCorank_nonneg Y), l.2]) ?_
  obtain d | d := le_or_gt (w - h * ℓ - h * log p) 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg d (exp_pos ξ).le) (jetCorank_nonneg Y)).trans (ht_nonneg y)
  have c := ((cost_lengthBound_sup x.1 y).le (K := ht Y) (by linarith [x.2, ht_nonneg (Bdl.inf x.1 y), ht_nonneg (Bdl.sup x.1 y)])).integral_le P.D p
    (mul_pos d (exp_pos ξ))
  rw [← le_div_iff₀' (by positivity)]
  refine le_trans (by simp) ((integral_congr_ae (g := fun _ => cork Y) ?_).ge.trans c)
  filter_upwards [P.ae_at g, ae_liesOver P.D p] with v t r
  have a := mul_pos (mul_pos d (exp_pos ξ)) t.ord_pos
  have z := ((FiniteCoverTheory.redLE_iff a).2 (t.mult o (e ▸ m) ph (fun z => by rw [strip_apply]; split_ifs <;> simp [ph]) fun _ e =>
    ⟨(mem_of_strip e.ne').1, by linarith [(mem_of_strip e.ne').2, l.2]⟩)).le r.regular a
  rw [top, sup_eq_right.2 (z.trans ((redAt ..).mono le)), Spec.rk_eq, cork]

variable {P}

theorem ht_sup_K (f : P.Fin ψ) (m : mass ψ < w) (x : Bdl X) : ht (X ⊔ P.K w ψ) ≤ ht X + comass ψ * cork X + P.E ψ / w := by
  have p := (mass_nonneg f.profile).trans_lt m
  have n : 0 < w := Nat.cast_pos.1 p
  have k := P.isBundle_K w f
  have e : ht (P.K w ψ) = comass ψ * rk (P.K w ψ) + P.E ψ / w := by
    field_simp; linear_combination P.ht_K n f m - comass ψ * P.mul_rk_K n f.profile m.le
  have r : rk (P.K w ψ) ≤ rk (X ⊓ P.K w ψ) + cork X := by linarith [rk_sup_add_inf X (P.K w ψ), rk_le_one (X ⊔ P.K w ψ), jetCorank_unit_eq_one_sub_rk X]
  linarith [ht_sup_add_inf x k, P.comass_mul_le f.1 (Bdl.inf x k) inf_le_right, mul_le_mul_of_nonneg_left r (comass_nonneg f.profile)]

theorem Value.any (a : Value P true s X) (b) : Value P b s X := { a with h0_le := fun _ => a.h0_le rfl }
theorem Value.base (a : Value P b s X) (p : 0 ≤ t) : Value P false t X := ⟨a.rat, a.off, a.bdl, p, nofun⟩

theorem Value.tr (a : Value P true s X) (u : Z) : Value P true (Z.exp u * s) (P.c.tr u X) := by
  obtain ⟨b, e⟩ : Bdl (P.c.tr u X) ∧ ht (P.c.tr u X) = Z.exp u * ht X := P.c.square.ht_tr a.rat a.bdl u
  refine ⟨P.c.alg_tr u a.rat, P.c.on_tr u a.off, b, mul_nonneg (Z.exp_pos u).le a.nonneg, fun _ => (P.c.square.h0_tr a.rat u s).trans_le ?_⟩
  rw [e, P.c.rk_tr]; linarith [mul_le_mul_of_nonneg_left (a.h0_le rfl) (Z.exp_pos u).le]

theorem Value.moved (a : Value P b s X) (t) : Value P b s (moved P b t X) := by
  cases b
  exacts [⟨P.c.alg_tr _ a.rat, P.c.on_tr _ a.off, (P.c.square.ht_tr a.rat a.bdl _).1, a.nonneg, nofun⟩, a]

theorem Value.turned (a : Value P true (1 / 2) X) (p : 0 < h) (b) : Value P (!b) (h * (1 / 2)) (Exchange.moved P b (log h) X) := by
  cases b
  exacts [by simpa only [Z.exp_real, exp_log p] using! a.tr (Z.real (log h)), a.base (by positivity)]

@[simp] theorem rk_moved : rk (moved P b t X) = rk X := by cases b <;> simp [moved]

theorem tr_obey {χ : ι → Z → ℝ} (p : ∀ i, IsProfile (χ i)) (a : ∀ i, P.Rat (A i)) (t) :
    P.c.tr (Z.real t) (obey P b w χ A) = obey P b w (fun i => Z.shift (Z.real t) (χ i)) fun i => moved P b t (A i) := by
  unfold obey glue
  induction (.univ : Finset ι) using Finset.cons_induction with
  | empty => exact P.c.tr_const (Class.top _)
  | cons i S _ ih =>
    have r i := Class.sup _ (rat_lift (b := b) (w := w) (a i)) (P.rat_K w (χ i))
    rw [Finset.inf_cons, Finset.inf_cons, PHom.map_inf _ (r i) (Class.finsetInf _ fun i _ => r i), ih,
      PHom.map_sup _ (rat_lift (a i)) (P.rat_K _ _), P.tr_K w (p i)]
    congr 2; cases b; exacts [rfl, P.c.tr_const (P.const_Γ ..)]

variable (c : IsPartition 1 .univ U) (o : IsOpenProfile ψ) (m : mass ψ < w)
include c o

theorem mass_cell_le (i) : mass ((U i).indicator ψ) ≤ mass ψ :=
  mass_mono (open_cell o (c.isOpen i)).profile o.profile (indicator_le_self' fun z _ => o.nonneg z)

include m

theorem le_cellwiseSubspace : P.K w ψ ≤ cellwiseSubspace P b w U A ψ := ((P.fibred o m).splits (part c ψ)).le_glue _

theorem mul_corank_tiled_eq_deficit (a : ∀ i, Value P b s (A i)) (l : mass ψ + s ≤ w) : w * cork (cellwiseSubspace P b w U A ψ) = deficit U A ψ := by
  have n : 0 < w := Nat.cast_pos.1 (P.fibred o m).pos
  rw [cellwiseSubspace, obey, ((P.fibred o m).splits (part c ψ)).corank_glue₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have p := (open_cell o (c.isOpen i)).profile
  have le := mass_cell_le c o i
  have := (a i).mul_exc_lift_eq n p (by linarith)
  rw [exc] at this; rw [jetCorank_unit_eq_one_sub_rk]; linarith [P.mul_rk_K n p (by linarith)]

theorem cellwiseSubspace_sup (o' : IsOpenProfile φ) (l : φ ≤ ψ) : cellwiseSubspace P b w U A ψ ⊔ P.K w φ = cellwiseSubspace P b w U A φ := by
  have le i : P.K w ((U i).indicator ψ) ≤ P.K w ((U i).indicator φ) :=
    P.K_anti w (open_cell o' (c.isOpen i)).profile (open_cell o (c.isOpen i)).profile fun z => indicator_le_indicator (l z)
  have := ((P.fibred o m).splits (part c ψ)).glue_sup (fun i => lift P b w (A i)) fun i => P.K w ((U i).indicator φ)
  simpa only [glue, sup_assoc, sup_eq_left.2 (le _), ((P.fibred o' ((mass_mono o'.profile o.profile l).trans_lt m)).splits (part c φ)).inf_eq] using! this

end FiniteCoverTheory.Cost.Exchange
