import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.Basic
import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.Lemmas
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.PeterWeyl
noncomputable section
namespace FormsAsCovers.Close.Span
open GaussianFoundations Filter Topology MeasureTheory Polynomial
open GaussianFoundations.Ideles (Place pnorm DegOne)
open GaussianFoundations.Zeros (haar polys integrable_haar continuous_mean)
variable {F : Type} [Field F] [NumberField F] {Z : Flow} {R : Recurrence F} {Fr : DegOne F → Z} {f p : Z → ℂ} {H Q : ℂ[X]} {θ η : Z}

theorem ne_zero_of_roots (h : ∀ z, H.IsRoot z → ‖z‖ = 1) : H ≠ 0 := by rintro rfl; simpa using h 0

theorem Kills.pow_mem (k : Kills H θ f) (ne : H ≠ 0) (N : Submodule ℂ (Z → ℂ)) (a b : Z) (base : ∀ j ≤ H.natDegree, act (a * θ ^ j * b) f ∈ N)
    (n : ℤ) : act (a * θ ^ n * b) f ∈ N :=
  mem_of_recurrent N (fun n => act (a * θ ^ n * b) f) ne (fun n => by ext σ; simpa [zpow_add, mul_assoc] using k a (θ ^ n * b * σ)) (by simpa) n

theorem Kills.two (k : Kills H θ f) (l : Kills Q η f) (h : H ≠ 0) (q : Q ≠ 0) (N : Submodule ℂ (Z → ℂ))
    (base : ∀ i ≤ H.natDegree, ∀ j ≤ Q.natDegree, act (θ ^ i * η ^ j) f ∈ N) (m n : ℤ) : act (θ ^ m * η ^ n) f ∈ N := by
  simpa using k.pow_mem h N 1 (η ^ n) (fun i a => by simpa using l.pow_mem q N (θ ^ i) 1 (by simpa using base i a) n) m

variable (Z) in
def tame : Subalgebra ℂ (Z → ℂ) where
  carrier := {f | ∃ E : Submodule ℂ (Z → ℂ), E.FG ∧ ∀ t, act (Z.real t) f ∈ E}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, fun t => Submodule.mul_mem_mul (b t) (d t)⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c, fun t => Submodule.add_mem_sup (b t) (d t)⟩
  algebraMap_mem' c := ⟨_, Submodule.fg_span_singleton fun _ : Z => c, fun _ => Submodule.mem_span_singleton_self _⟩

theorem tame_pow (h : f ∈ tame Z) (j : ℕ) : (fun z => f (z ^ j)) ∈ tame Z :=
  have ⟨_, a, b⟩ := h
  ⟨_, a.map (LinearMap.funLeft ℂ ℂ (· ^ j)), fun t => ⟨_, b (j * t), by ext z; simp [Z.real_nat_mul, Commute.mul_pow (Z.real_comm t z)]⟩⟩

theorem eq_zero_of_tame (c : IsChebotarev Fr) (d : Continuous f) (m : f ∈ tame Z) (h : ∀ᶠ v in cofinite, ∀ θ, IsConj (Fr v) θ → f θ = 0) (z) :
    f z = 0 := by
  obtain ⟨E, fg, m⟩ := m
  obtain ⟨N, e, ce, k⟩ := exists_sample (fun t σ => f (Z.real t * σ)) (by fun_prop) fg m
  obtain ⟨x, near⟩ := (eventually_all.2 fun n : N => c.eventually_meets h (eventually_sample ce n.1 one_half_pos)).exists
  let a (n : N) := f (Z.real x * n)
  have : ‖a‖ ≤ ‖a‖ * (1 / 2) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun n => by
    obtain ⟨v, h, y, l, j⟩ := near n
    have := l a
    rwa [← k, ← k, h _ j, zero_sub, norm_neg] at this
  have (n : N) : f (Z.real x * n) = 0 := congrFun (norm_le_zero_iff.1 (by linarith) : a = 0) n
  simpa [this] using k x ((Z.real x)⁻¹ * z)

def smear (p f : Z → ℂ) (z : Z) : ℂ := ∫ g, p g * f (g * z) ∂haar Z

theorem sum_smear (c : Continuous p) (d : Continuous f) {ι : Type*} (s : Finset ι) (a : ι → ℂ) (z : ι → Z) :
    ∑ j ∈ s, a j * smear p f (z j) = ∫ g, p g * ∑ j ∈ s, a j * f (g * z j) ∂haar Z := by
  simp only [Finset.mul_sum, mul_left_comm (p _)]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  simp only [integral_const_mul, smear]

theorem smear_mem (c : Continuous p) (h : f ∈ space R Fr) : smear p f ∈ space R Fr :=
  have d : Continuous f := h.1
  ⟨continuous_mean (by fun_prop), h.2.mono fun v k a b => by simp [sum_smear c d, ← mul_assoc, k _ b]⟩

theorem tame_of_ker (c : IsChebotarev Fr) (h : f ∈ space R Fr) {E : Submodule ℂ (Z → ℂ)} (fg : E.FG) (m : ∀ g : Z.ker, act g.1 f ∈ E) :
    f ∈ tame Z := by
  have far (r : ℝ) : ∃ v, (Kills (R.h v) (Fr v) f ∧ R.h v ≠ 0) ∧ r < Z.pos (Fr v) := by
    obtain ⟨x, ⟨v, k, y, a, b⟩, l⟩ := ((c.eventually_meets (h.2.and (R.good.mono fun _ k => ne_zero_of_roots k.2))
      (Z.continuous_pos.tendsto 1 (Ioi_mem_nhds (sub_one_lt _)))).and (eventually_gt_atTop (r + 1))).exists
    have := congrArg Z.pos (isConj_iff.1 b).choose_spec
    exact ⟨v, k, by simp at a this; linarith⟩
  obtain ⟨v, ⟨kv, nv⟩, -⟩ := far 0
  obtain ⟨w, ⟨kw, nw⟩, lt⟩ := far (Z.pos (Fr v))
  have i : Irrational (Z.pos (Fr v) / Z.pos (Fr w)) := by
    simp only [c.pos] at lt ⊢; exact irrational_log v.2 w.2 fun e => by simp [e] at lt
  let N := ⨆ (i : Set.Iic (R.h v).natDegree) (j : Set.Iic (R.h w).natDegree), E.map (act (Fr v ^ i.1 * Fr w ^ j.1))
  have fg : N.FG := Submodule.fg_iSup _ fun _ => Submodule.fg_iSup _ fun _ => fg.map _
  have := Module.Finite.iff_fg.2 fg
  refine ⟨N, fg, mem_of_irrational (S := {t | act (Z.real t) f ∈ N})
    (N.closed_of_finiteDimensional.preimage (continuous_pi fun z => h.1.comp (by fun_prop))) i fun a b => ?_⟩
  set t := a * Z.pos (Fr v) + b * Z.pos (Fr w)
  let g := Z.real t * (Fr v ^ a * Fr w ^ b)⁻¹
  have e : (fun σ => f (g * σ * 1)) = act g f := by ext; simp
  have := (kv.translate g 1).two (kw.translate g 1) nv nw N (fun i x j y => Submodule.mem_iSup_of_mem ⟨i, x⟩ <|
    Submodule.mem_iSup_of_mem ⟨j, y⟩ <| Submodule.mem_map_of_mem (e ▸ m ⟨g, by simp [g, t]⟩)) a b
  change act _ f ∈ N
  convert this using 1
  ext z; simp [g, mul_assoc]

theorem smear_tame (c : IsChebotarev Fr) (m : p ∈ polys Z) (h : f ∈ space R Fr) : smear p f ∈ tame Z := by
  obtain ⟨σ, M, rfl⟩ := m
  have d : Continuous f := h.1
  let q (i : σ.ι × σ.ι) (z : Z) := (M * σ.hom z) i.1 i.2
  have cq (i) : Continuous (q i) := by simp only [q, Matrix.mul_apply]; fun_prop
  refine tame_of_ker c (smear_mem (σ.continuous_coeff M) h) (Submodule.fg_span (Set.finite_range fun i => smear (q i) f)) fun k =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun i => σ.hom k.1⁻¹ i.2 i.1, funext fun z => ?_⟩
  have e (g : Z) : σ.coeff M (g * k.1⁻¹) = ∑ i, σ.hom k.1⁻¹ i.2 i.1 * q i g := by
    rw [Zeros.URep.coeff, map_mul, ← mul_assoc, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm ..
  rw [act_apply, smear, ← integral_mul_right_eq_self _ k⁻¹]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, e, mul_assoc, inv_mul_cancel_left, Finset.sum_mul]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by fun_prop)]
  simp [integral_const_mul, smear]

theorem eq_zero_of_polys {u : Z.ker → ℂ} (c : Continuous u) (h : ∀ p ∈ polys Z, ∫ g, p g * u g ∂haar Z = 0) (g) : u g = 0 := by
  by_contra n
  have p : 0 < ∫ g, ‖u g‖ ^ 2 ∂haar Z := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := g) (by fun_prop)
    (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa)
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt p (∫ g, ‖u g‖ ∂haar Z)
  obtain ⟨q, m, l⟩ := Zeros.polys.dense c.star e
  have d := Zeros.polys.continuous m
  have := norm_integral_le_of_norm_le ((integrable_haar c).norm.const_mul ε) (.of_forall fun g => norm_mul_le_of_le (l g) (le_refl ‖u g‖))
  simp only [sub_mul] at this
  rw [integral_sub (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop)), h q m, integral_const_mul] at this
  simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, sub_zero, Complex.norm_of_nonneg p.le] at this
  linarith

theorem exists_relation (c : IsChebotarev Fr) (z : Z) :
    ∃ a : Fin (R.degree + 1) → ℂ, a ≠ 0 ∧ ∀ f ∈ space R Fr, f ∈ tame Z → ∑ j, a j * f (z ^ j.1) = 0 := by
  let S := (space R Fr ⊓ (tame Z).toSubmodule).map (LinearMap.funLeft ℂ ℂ fun j : Fin (R.degree + 1) => z ^ j.1)
  have ne : S ≠ ⊤ := fun e => by
    choose f m k using fun i => Submodule.eq_top_iff'.1 e ((1 : Matrix (Fin (R.degree + 1)) _ ℂ) i)
    let M (y : Z) := Matrix.of fun i j : Fin (R.degree + 1) => f i (y ^ j.1)
    have one : M z = 1 := funext k
    suffices (M z).det = 0 by simp [one] at this
    refine eq_zero_of_tame (f := fun y => (M y).det) c (continuous_matrix fun i j => (m i).1.1.comp (continuous_pow _)).matrix_det ?_ ?_ z
    · convert (Matrix.of fun i j : Fin (R.degree + 1) => (⟨_, tame_pow (m i).2 j⟩ : tame Z)).det.2 using 2 with y
      exact (((Pi.evalRingHom _ y).comp (tame Z).val.toRingHom).map_det (.of fun i j : Fin _ => ⟨_, tame_pow (m i).2 j⟩)).symm
    filter_upwards [R.good, eventually_all.2 fun i => (m i).1.2] with v g h θ j
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => (R.h v).coeff j, fun e => ne_zero_of_roots g.2 ?_, funext fun i => ?_⟩
    · simpa using congrFun e ⟨_, Nat.lt_succ_of_le g.1⟩
    · have := kills_iff.1 (h i) θ j 1
      rw [sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le g.1), Finset.sum_range] at this
      simpa [Matrix.mulVec, dotProduct, M, mul_comm] using this
  obtain ⟨l, n, k⟩ := S.exists_le_ker_of_lt_top ne.lt_top
  refine ⟨fun i => l fun j => if i = j then 1 else 0, fun e => n (LinearMap.ext fun x => ?_), fun f a b => ?_⟩
  · simp [l.pi_apply_eq_sum_univ x, funext_iff.1 e]
  · have : l _ = 0 := k ⟨f, ⟨a, b⟩, rfl⟩
    rw [l.pi_apply_eq_sum_univ] at this
    simpa [mul_comm] using this

variable (R) in
theorem exists_kills (c : IsChebotarev Fr) (z : Z) : ∃ H : ℂ[X], H ≠ 0 ∧ H.natDegree ≤ R.degree ∧ ∀ f ∈ space R Fr, Kills H z f := by
  obtain ⟨a, n, h⟩ := exists_relation (R := R) c z
  obtain ⟨H, rfl⟩ := (degreeLTEquiv ℂ _).surjective a
  have ne : H.1 ≠ 0 := by simpa using n
  have lt := (natDegree_lt_iff_degree_lt ne).2 (mem_degreeLT.1 H.2)
  have key {f} (m : f ∈ space R Fr) : ∑ j : Fin (R.degree + 1), H.1.coeff j * f (z ^ j.1) = 0 := by
    have d : Continuous f := m.1
    simpa using eq_zero_of_polys (u := fun g : Z.ker => ∑ j : Fin (R.degree + 1), H.1.coeff j * f (g * z ^ j.1)) (by fun_prop) (fun p k =>
      (sum_smear (Zeros.polys.continuous k) d ..).symm.trans (h _ (smear_mem (Zeros.polys.continuous k) m) (smear_tame c k m))) 1
  refine ⟨H, ne, by omega, fun f m a b => (sum_over_range' H.1 (f := fun j c => c * f (a * z ^ j * b)) (by simp) _ lt).trans ?_⟩
  rw [Finset.sum_range]
  exact key (translate_mem m a b)

theorem norm_eq_one_of_periodic (d : Continuous f) (n : f ≠ 0) {z : Z} {r s : ℂ} (h : act z f = r • f) (p : 0 < Z.pos θ) (k : act θ f = s • f)
    (o : ‖s‖ = 1) : ‖r‖ = 1 := by
  have one (σ) : ‖f (θ * σ)‖ = ‖f σ‖ := by simpa [o] using congr(‖$k σ‖)
  have b : BddAbove (Set.range fun σ => ‖f σ‖) := ((Z.isCompact_setOf_pos_mem_Icc 0 (Z.pos θ)).bddAbove_image d.norm.continuousOn).mono <| by
    rintro _ ⟨σ, rfl⟩
    obtain ⟨m, ⟨a, b⟩, -⟩ := existsUnique_add_zsmul_mem_Ico p (Z.pos σ) 0
    have : Function.Periodic (fun m : ℤ => ‖f (θ ^ m * σ)‖) 1 := fun m => by simp [add_comm m, zpow_add, mul_assoc, one]
    exact ⟨θ ^ m * σ, by simp at a b ⊢; constructor <;> linarith, by simpa using this.int_mul_eq m⟩
  obtain ⟨σ, n⟩ := Function.ne_iff.1 n
  refine (mul_eq_right₀ ((norm_pos_iff.2 n).trans_le (le_ciSup b σ)).ne').1 ?_
  rw [Real.mul_iSup_of_nonneg (norm_nonneg r)]
  exact (mul_left_surjective z).iSup_congr _ fun σ => by simpa using congr(‖$h σ‖)

theorem norm_eq_one_of_commute (m : f ∈ space R Fr) (n : f ≠ 0) {z : Z} {r : ℂ} (h : act z f = r • f) (p : 0 < Z.pos θ) (c : Commute θ z)
    (ne : H ≠ 0) (k : Kills H θ f) (o : ∀ s, H.IsRoot s → ∀ g ∈ space R Fr, g ≠ 0 → act θ g = s • g → ‖s‖ = 1) : ‖r‖ = 1 := by
  obtain ⟨s, Q, a, b, e⟩ := exists_eigenvector ne n k.aeval
  refine norm_eq_one_of_periodic (z := z) (aeval_mem m θ Q).1 b (funext fun σ => ?_) p e (o s a _ (aeval_mem m θ Q) b e)
  have (σ : Z) : f (z * σ) = r * f σ := congrFun h σ
  simp [aeval_act, Polynomial.sum, (c.pow_left _).left_comm, this, Finset.mul_sum, mul_left_comm r]

theorem norm_eq_one (c : IsChebotarev Fr) (m : f ∈ space R Fr) (n : f ≠ 0) {z : Z} {r : ℂ} (h : act z f = r • f) : ‖r‖ = 1 := by
  obtain ⟨H, ne, -, k⟩ := exists_kills R c (Z.real 1)
  refine norm_eq_one_of_commute m n h (by simp) (Z.real_comm 1 z) ne (k f m) fun s _ g m n h => ?_
  obtain ⟨-, v, ⟨k, -, o⟩, -⟩ := (c.eventually_meets (m.2.and R.good) (z := 1) univ_mem).exists
  exact norm_eq_one_of_commute m n h (c.pos v ▸ Real.log_pos (mod_cast v.2.one_lt)) (Z.real_comm 1 _).symm (ne_zero_of_roots o) k
    fun s a _ _ _ _ => o s a

variable (R) in
theorem exists_roots (c : IsChebotarev Fr) (z : Z) :
    ∃ μ : Fin R.degree → Circle, ∀ f ∈ space R Fr, aeval (act z) (∏ i, (X - C (μ i : ℂ))) f = 0 := by
  obtain ⟨H, ne, le, k⟩ := exists_kills R c z
  simpa using exists_circle (W := space R Fr) (A := act z) (fun f m Q r n h => norm_eq_one c (aeval_mem m z Q) n h) ne le 1
    fun f m => by simpa using (k f m).aeval
end FormsAsCovers.Close.Span
