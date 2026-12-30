import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Filter MeasureTheory NumberField
open scoped ComplexOrder
namespace ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
open ArtinSoluble.L.Op
open ArtinSoluble.Z.K (herm gauss gaussAt)
variable {k J : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] {Z : Submodule ℂ (J → ℂ)} {m m' d : ℕ} {f g : (J → ℂ) → (J → ℂ) → ℂ}
  {P R : MvPolynomial J ℂ}

variable (Z m f) in
def Van : Prop := ∃ D : ℕ, ∀ (B : ℝ) u z, 2 ≤ B ∧ z ∈ Z ∧ ‖u‖ ≤ B ∧ ‖z‖ ≤ B → ‖f u z‖ ≤ ‖u‖ ^ m * B ^ D

theorem Van.congr (h : Van Z m f) (e : ∀ u, ∀ z ∈ Z, f u z = g u z) : Van Z m g := h.imp fun _ h B u z b => e u z b.2.1 ▸ h B u z b

theorem Van.mul : Van Z m f → Van Z m' g → Van Z (m + m') fun u z => f u z * g u z := fun ⟨D, h⟩ ⟨E, k⟩ => ⟨D + E, fun B u z b => by
  rw [norm_mul]; exact (mul_le_mul (h B u z b) (k B u z b) (norm_nonneg _) ((norm_nonneg _).trans (h B u z b))).trans_eq (by ring)⟩

theorem Van.add : Van Z m f → Van Z m g → Van Z m fun u z => f u z + g u z := fun ⟨D, h⟩ ⟨E, k⟩ => ⟨D + E + 1, fun B u z b => by
  refine (norm_add_le_of_le (h B u z b) (k B u z b)).trans ?_
  have o : 1 ≤ B := one_le_two.trans b.1
  rw [← mul_add, pow_succ]; gcongr
  nlinarith [pow_le_pow_right₀ o (D.le_add_right E), pow_le_pow_right₀ o (E.le_add_left D), one_le_pow₀ (n := D + E) o, b.1]⟩

theorem van_poly (P : MvPolynomial J ℂ) : Van Z 0 (fun u z => P.eval (u + z)) ∧ Van Z 1 fun u z => P.eval (u + z) - P.eval z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨D, h⟩ := pow_unbounded_of_one_lt ‖a‖ one_lt_two
    exact ⟨⟨D, fun B u z b => by simpa using h.le.trans (pow_le_pow_left₀ zero_le_two b.1 D)⟩, 0, by simp⟩
  | add P Q a b => exact ⟨(a.1.add b.1).congr (by simp), (a.2.add b.2).congr fun _ _ _ => by simp; ring⟩
  | mul_X P j a =>
    have h0 : Van Z 0 fun u _ => u j := ⟨1, fun B u z b => by simpa using (norm_le_pi_norm u j).trans b.2.2.1⟩
    have h1 : Van Z 1 fun u _ => u j := ⟨0, fun B u z b => by simpa using norm_le_pi_norm u j⟩
    have h2 : Van Z 0 fun _ z => z j := ⟨1, fun B u z b => by simpa using (norm_le_pi_norm z j).trans b.2.2.2⟩
    exact ⟨(a.1.mul (h0.add h2)).congr (by simp), (Van.add (m := 1) (a.1.mul h1) (a.2.mul h2)).congr fun _ _ _ => by simp; ring⟩

theorem van_of_mem (h : P ∈ MvPolynomial.vanishingIdeal ℂ (Z : Set (J → ℂ)) ^ m) : Van Z m fun u z => P.eval (u + z) := by
  induction m generalizing P with
  | zero => exact (van_poly P).1
  | succ m ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ((ih ha).mul (van_poly b).2).congr fun u z hz => ?_) fun a b ha hb => (ha.add hb).congr (by simp)
    simp [show b.eval z = 0 from hb z hz]

theorem homog_le (h : R.IsHomogeneous d) : ∃ C : ℝ, ∀ z, ‖R.eval z‖ ≤ C * ‖z‖ ^ d := by
  refine ⟨∑ e ∈ R.support, ‖R.coeff e‖, fun z => ?_⟩
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun e he => ?_
  rw [norm_mul, norm_prod, ← h (MvPolynomial.mem_support_iff.1 he)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one, ← Finset.prod_pow_eq_pow_sum, norm_pow]
  gcongr; exact norm_le_pi_norm _ _

theorem Van.bound (h : Van Z m fun u z => P.eval (u + z)) {C : ℝ} (C0 : 0 < C) : ∃ C' ≥ (0 : ℝ), ∀ (n : ℝ) (q t : J → ℝ) (v : J → J → ℂ), 0 < n → (∀ i, 0 < q i) →
    (∀ i, 0 < t i) → (∀ i, ‖v i‖ ≤ C * q i ∧ (v i ∉ Z → ‖v i‖ ≤ n⁻¹ * C * q i)) →
    ‖P.eval (∑ i, (t i : ℂ) • v i)‖ * ‖(of v).det‖ * Real.exp (-∑ i, t i * q i) ≤ C' * n⁻¹ ^ m * ∏ i, q i * Real.exp (-(q i / 2) * t i) := by
  classical
  obtain ⟨D, h⟩ := h
  refine ⟨(2 + 2 * C) ^ (m + D) * Real.exp 1 * (m + D).factorial * Fintype.card (Equiv.Perm J) * C ^ Fintype.card J, by positivity, fun n q t v n0 q0 t0 hv => ?_⟩
  have pos i := (mul_pos (t0 i) (q0 i)).le
  have s0 : 0 ≤ ∑ i, t i * q i := Finset.sum_nonneg fun i _ => pos i
  have le (T : Finset J) (c : ℝ) (c0 : 0 < c) (e : ∀ i ∈ T, ‖v i‖ ≤ c * q i) : ‖∑ i ∈ T, (t i : ℂ) • v i‖ ≤ c * ∑ i, t i * q i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg (s := T) pos) c0.le)
    rw [Finset.mul_sum]
    exact norm_sum_le_of_le _ fun i hi => by rw [norm_smul, Complex.norm_of_nonneg (t0 i).le, mul_left_comm]; exact mul_le_mul_of_nonneg_left (e i hi) (t0 i).le
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, show ∑ i, -(q i / 2) * t i = (∑ i, t i * q i) / 2 + -∑ i, t i * q i by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
  generalize ∑ i, t i * q i = s at s0 le ⊢
  have B : 2 + C * s ≤ (2 + 2 * C) * (1 + s / 2) := by nlinarith
  have a : ‖P.eval (∑ i, (t i : ℂ) • v i)‖ ≤ n⁻¹ ^ m * ((2 + 2 * C) * (1 + s / 2)) ^ (m + D) := by
    rw [← Finset.sum_filter_not_add_sum_filter _ (v · ∈ Z), pow_add, ← mul_assoc, ← mul_pow]
    refine (h ((2 + 2 * C) * (1 + s / 2)) _ _ ⟨by nlinarith, sum_mem fun i hi => Z.smul_mem _ (Finset.mem_filter.1 hi).2,
      (le _ C C0 fun i _ => (hv i).1).trans (by linarith), (le _ C C0 fun i _ => (hv i).1).trans (by linarith)⟩).trans ?_
    gcongr
    refine (le _ (n⁻¹ * C) (by positivity) fun i hi => (hv i).2 (Finset.mem_filter.1 hi).2).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b : ‖(of v).det‖ ≤ ∑ _π : Equiv.Perm J, ∏ i, C * q i := by
    rw [← det_transpose, det_apply]
    refine norm_sum_le_of_le _ fun π _ => ?_
    rw [norm_units_zsmul, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_le_pi_norm (v i) _).trans (hv i).1
  have c := (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp (1 + s / 2) (by positivity) (m + D))
  rw [mul_pow] at a
  grw [c] at a
  refine (mul_le_mul_of_nonneg_right (mul_le_mul a b (norm_nonneg _) (by positivity)) (Real.exp_nonneg _)).trans_eq ?_
  simp only [Real.exp_add, Finset.sum_const, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, nsmul_eq_mul]; ring

def ann (σ : k →+* ℂ) (U : Submodule k (J → k)) : Submodule ℂ (J → ℂ) where
  carrier := {z | ∀ l ∈ U, σ ∘ l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' a b l m := by simp [a l m, b l m]
  smul_mem' c _ a l m := by simp [a l m]

def dens (H : J → Matrix J J ℂ) (P : MvPolynomial J ℂ) (z : J → ℂ) (t : J → ℝ) : ℂ :=
  P.eval (∑ i, (t i : ℂ) • H i *ᵥ star z) * (of fun i => H i *ᵥ star z).det * Complex.exp (-∑ i, t i * herm (H i) z z)

variable {σ : k →+* ℂ} {ϕ : (J → k) → ℂ} (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
include hk hσ

theorem summable_weight (t : IsTame 1 ϕ) (lt : 2 * Fintype.card J < d) : Summable fun l => ‖ϕ l‖ * ‖σ ∘ l‖⁻¹ ^ d := by
  obtain ⟨S, hS⟩ := Th.exists_supp t
  let L : Submodule ℤ (J → ℂ) := ((AddSubgroup.closure (S : Set (J → k))).map (σ.toAddMonoidHom.compLeft J)).toIntSubmodule
  choose D D0 hD using fun j => Th.gap hk hσ S (.proj j)
  obtain ⟨ε, e0, he⟩ := Pi.exists_forall_pos_add_lt (x := 0) fun i => inv_pos.2 (D0 i)
  have di : DiscreteTopology L := .of_forall_le_norm e0 (by
    rintro ⟨_, l, hl, rfl⟩ n
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (show l ≠ 0 from fun h => n (Subtype.ext (by simp [h])))
    exact ((zero_add ε).ge.trans (he j).le).trans (((inv_le_iff_one_le_mul₀' (D0 j)).2 (hD j l hl hj)).trans (norm_le_pi_norm (σ ∘ l) j)))
  have rk : Module.finrank ℤ L < d := by
    have := Real.finrank_eq_int_finrank_of_discrete (s := (L : Set (J → ℂ))) (by rwa [Submodule.span_eq])
    rw [Set.finrank, Set.finrank, Submodule.span_eq] at this
    exact (this.ge.trans (Submodule.finrank_le _)).trans_lt (by simpa [Module.finrank_pi_fintype, mul_comm] using lt)
  obtain ⟨M, hM⟩ := (t.finite_range one_ne_zero).isBounded.exists_norm_le
  have s := ((ZLattice.summable_norm_pow_inv L _ rk).comp_injective (i := fun l : {l // ϕ l ≠ 0} => ⟨σ ∘ l.1, l, hS l l.2, rfl⟩)
    fun a b h => Subtype.ext (σ.injective.comp_left (congrArg Subtype.val h))).mul_left M
  refine ((Subtype.val_injective (p := fun l => ϕ l ≠ 0)).summable_iff (by simp +contextual)).1 ?_
  exact s.of_nonneg_of_le (fun l => by dsimp; positivity) fun l => mul_le_mul_of_nonneg_right (hM _ ⟨_, rfl⟩) (by positivity)

theorem form_le {U U₀ H} (h : IsForm σ U H) (t : IsTame 1 ϕ) (ms : ∀ u ∈ U, ϕ u = 0) (le : U = ⊥ ∨ U₀ ≤ U) : ∀ᶠ C : ℝ in atTop, ∀ l, ϕ l ≠ 0 → ∃ q > (0 : ℝ),
    herm H (σ ∘ l) (σ ∘ l) = q ∧ ‖H *ᵥ star (σ ∘ l)‖ ≤ C * q ∧ (H *ᵥ star (σ ∘ l) ∉ ann σ U₀ → ‖H *ᵥ star (σ ∘ l)‖ ≤ ‖σ ∘ l‖⁻¹ * C * q) := by
  obtain ⟨A, h1, h2⟩ := Th.exists_root h.pos
  obtain ⟨ε, e0, he⟩ := Th.form_gap hk hσ h t ms
  obtain ⟨c, c0, hc⟩ : ∃ c ≥ (0 : ℝ), ∀ z, ‖H *ᵥ star z‖ ≤ ‖A z‖ * c :=
    ⟨‖fun j => A (Pi.single j 1)‖, norm_nonneg _, fun z => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [← single_one_dotProduct j (H *ᵥ star z), ← herm, h1]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun j => A (Pi.single j 1)) j) (norm_nonneg _))⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ z, H *ᵥ star z ∉ ann σ U₀ → ‖z‖ ≤ b * ‖A z‖ := by
    obtain rfl | le := le
    · obtain ⟨b, -, hb⟩ := A.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun z e => by simpa [h2, e] using h.ker z)
      exact ⟨b, fun z _ => by simpa using hb.le_mul_dist z 0⟩
    · refine ⟨0, fun z n => (n fun l m => (h1 _ z).trans ?_).elim⟩
      have : A (σ ∘ l) = 0 := by simpa [h2] using (h.ker (σ ∘ l)).2 (Submodule.subset_span ⟨l, le m, rfl⟩)
      simp [this]
  filter_upwards [eventually_ge_atTop (c / √ε), eventually_ge_atTop (b * c)] with C C1 C2 l hl
  specialize he l hl
  generalize σ ∘ l = z at he
  rw [h2, Complex.ofReal_re] at he
  have a : √ε ≤ ‖A z‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, he⟩
  have a0 := (Real.sqrt_pos.2 e0).trans_le a
  refine ⟨_, e0.trans_le he, h2 z, (hc z).trans ?_, fun n => (hc z).trans ?_⟩
  · have := (div_le_iff₀ a0).1 ((div_le_div_of_nonneg_left c0 (Real.sqrt_pos.2 e0) a).trans C1)
    nlinarith
  · rw [mul_assoc, le_inv_mul_iff₀ (norm_pos_iff.2 fun e => by simp [e] at a0)]
    grw [hb z n, ← C2]; exact le_of_eq (by ring)

theorem hasSum_gauss [Nonempty J] {U : J → Submodule k (J → k)} {H : J → Matrix J J ℂ} (hH : ∀ i, IsForm σ (U i) (H i)) {U₀} (le : ∀ i, U i = ⊥ ∨ U₀ ≤ U i)
    (hP : P ∈ MvPolynomial.vanishingIdeal ℂ (ann σ U₀ : Set (J → ℂ)) ^ m) (hR : R.IsHomogeneous d) (lt : d + 2 * Fintype.card J < m) :
    ∃ ω : (J → k) → ℂ, ∀ ϕ, IsThetaAdmissible 1 (Set.range U) ϕ → HasSum (fun l => ϕ l * ω l) (gauss H (frac σ ϕ P R)) := by
  have : Countable k := Th.countable
  refine ⟨fun l => R.eval (star (σ ∘ l)) * ∫ t, dens H P (σ ∘ l) t ∂Th.orth J, fun ϕ hϕ => ?_⟩
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => form_le hk hσ (hH i) hϕ.tame (hϕ.miss _ ⟨i, rfl⟩) (le i))).exists
  obtain ⟨C', C'0, hb⟩ := (van_of_mem hP).bound C0
  obtain ⟨c, hc⟩ := homog_le hR
  have n0 {l} (hl : ϕ l ≠ 0) : 0 < ‖σ ∘ l‖ := norm_pos_iff.2 fun e => hl (by rw [show l = 0 from funext fun j => by simpa using congrFun e j, hϕ.origin])
  have key {l} (hl : ϕ l ≠ 0) : Integrable (dens H P (σ ∘ l)) (Th.orth J) ∧ ∫ t, ‖dens H P (σ ∘ l) t‖ ∂Th.orth J ≤ C' * ‖σ ∘ l‖⁻¹ ^ m * ∏ _j : J, 2 := by
    choose q q0 e b using fun i => hC i l hl
    have I : Integrable (fun t : J → ℝ => C' * ‖σ ∘ l‖⁻¹ ^ m * ∏ i, q i * Real.exp (-(q i / 2) * t i)) (Th.orth J) :=
      (Integrable.fintype_prod fun i => (exp_neg_integrableOn_Ioi 0 (half_pos (q0 i))).const_mul (q i)).const_mul _
    have B : ∀ᵐ t ∂Th.orth J, ‖dens H P (σ ∘ l) t‖ ≤ C' * ‖σ ∘ l‖⁻¹ ^ m * ∏ i, q i * Real.exp (-(q i / 2) * t i) := Th.ae_orth.mono fun t ht => by
      refine le_of_eq_of_le ?_ (hb _ q t _ (n0 hl) q0 ht b)
      simp [dens, e, Complex.norm_exp]
    have co : Continuous (dens H P (σ ∘ l)) := ((P.continuous_eval.comp (by fun_prop)).mul continuous_const).mul (by fun_prop)
    have i := I.mono' co.aestronglyMeasurable B
    refine ⟨i, (integral_mono_ae i.norm I B).trans_eq ?_⟩
    rw [integral_const_mul]
    refine congrArg _ ((integral_fintype_prod_eq_prod fun i (t : ℝ) => q i * Real.exp (-(q i / 2) * t)).trans (Finset.prod_congr rfl fun i _ => ?_))
    have := q0 i
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero]; field_simp
  have e : gauss H (frac σ ϕ P R) = ∫ t, ∑' l, ϕ l * (R.eval (star (σ ∘ l)) * dens H P (σ ∘ l) t) ∂Th.orth J := by
    rw [gauss, Th.orth_eq]
    refine congrArg (integral _) (funext fun t => ?_)
    rw [gaussAt, ← σ.injective.comp_left.tsum_eq (Function.support_subset_iff'.2 fun x hx => by simp [frac, Function.extend_apply' _ _ _ hx])]
    exact tsum_congr fun l => by simp only [Th.frac_apply, Th.herm_sum, dens, sum_mulVec, smul_mulVec]; ring
  simp only [e, ← integral_const_mul]
  refine hasSum_integral_of_summable_integral_norm (fun l => ?_) ?_
  · by_cases hl : ϕ l = 0
    exacts [by simp [hl], ((key hl).1.const_mul _).const_mul _]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ m by omega)
  refine ((summable_weight hk hσ hϕ.tame (d := r) (by omega)).mul_left (c * C' * ∏ _j : J, 2)).of_nonneg_of_le (fun l => by positivity) fun l => ?_
  by_cases hl : ϕ l = 0
  · simp [hl]
  simp only [norm_mul, integral_const_mul]
  grw [(key hl).2, hc]
  have := n0 hl
  rw [norm_star, inv_pow, inv_pow, pow_add]; exact le_of_eq (by field_simp)

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
