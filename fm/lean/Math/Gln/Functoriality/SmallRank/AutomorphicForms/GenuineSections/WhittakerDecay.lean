import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.FinitePlace
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LatticeCoverIntegrals
open AdelicSymplecticBasics IteratedFiniteDifferences E2
variable {n : ℕ}
section el
variable {A : Type} [CommRing A] {i j : Fin n} (h : (j : ℕ) = i + 1)
include h in
theorem simpleRoot_index_ne : i ≠ j := fun e => by rw [e] at h; omega
def el (r : A) : GL (Fin n) A := ⟨transvection i j r, transvection i j (-r),
  by rw [transvection_mul_transvection_same _ _ (simpleRoot_index_ne h)]; simp,
  by rw [transvection_mul_transvection_same _ _ (simpleRoot_index_ne h)]; simp⟩
theorem elementary_val (r : A) : (el h r).val = 1 + single i j r := rfl
theorem elementary_inv (r : A) : (el h r)⁻¹ = el h (-r) := Units.ext rfl
theorem elementary_unitriangular (r : A) : UniT (el h r) := fun a b hab => by
  rw [elementary_val, Matrix.add_apply, single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩; rw [Fin.le_def] at hab; omega
theorem superdiagonal_elementary (r : A) : supA (el h r).val = r := by
  rw [superdiagonalSum_fin, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [h, elementary_val, simpleRoot_index_ne h]
  · intro b _ hb; rw [if_neg fun e => hb (Fin.ext (e.trans h.symm))]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with e
    · rw [elementary_val, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ (fun x => ha x.1.symm), one_apply_ne (simpleRoot_index_ne e), add_zero]
    · rfl
  · simp
theorem diagonal_mul_elementary (t : Fin n → Aˣ) (r : A) :
    dg t * el h r = el h ((t i).val * ((t j)⁻¹).val * r) * dg t := by
  rw [← mul_inv_eq_iff_eq_mul]
  ext a b
  rw [diagonalGL_conj_val, elementary_val, elementary_val, Matrix.add_apply, Matrix.add_apply, one_apply, single_apply, single_apply]
  split_ifs with e1 e2 e2
  · exact absurd (e2.1.trans (e1.trans e2.2.symm)) (simpleRoot_index_ne h)
  · subst e1; simp
  · obtain ⟨rfl, rfl⟩ := e2; ring
  · simp
theorem map_elementary₂ {B : Type} [CommRing B] (f : A →+* B) (r : A) :
    GeneralLinearGroup.map f (el h r) = el h (f r) := by
  ext a b
  change f ((el h r).val a b) = _
  simp only [elementary_val, Matrix.add_apply, one_apply, single_apply]
  split_ifs <;> simp
theorem elementary_zero₃ : el h (0 : A) = 1 := Units.ext (by simp [elementary_val])
theorem continuous_elementary₂ [TopologicalSpace A] [IsTopologicalRing A] : Continuous (el h : A → _) := by
  have (a b : Fin n) : Continuous fun r : A => (el h r).val a b := by
    simp only [elementary_val, Matrix.add_apply, single_apply]
    split_ifs <;> fun_prop
  exact cont_gl this fun a b => (this a b).comp continuous_neg
end el
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {ψ : GlobalAddCharacter F S0}
  {l : LeviMeasureData F S0 n} {V : AdelicGL F S0 (Fin n) → ℂ} [NeZero n]
theorem mem_leviUnipotentRadical_iff_unitriangular {u : AdelicGL F S0 (Fin n)} : u ∈ LeviUnipotentRadical F S0 n ↔ UniT u.1 ∧ UniT u.2 := by
  have : StrictAnti fun i : Fin n => -(i : ℤ) := fun a b h => by simpa using h
  rw [mem_adelicRadicalGL_iff, isUnitriangular_iff_radical this, isUnitriangular_iff_radical this]
theorem ψL_mul {u u' : AdelicGL F S0 (Fin n)} (h : u ∈ LeviUnipotentRadical F S0 n) (h' : u' ∈ LeviUnipotentRadical F S0 n) :
    ψL ψ (u * u') = ψL ψ u * ψL ψ u' := by
  rw [mem_leviUnipotentRadical_iff_unitriangular] at h h'
  simp only [ψL_eq, Prod.fst_mul, Prod.snd_mul, superdiagonalSum_mul h.1 h'.1, superdiagonalSum_mul h.2 h'.2, ψ.semilocalChar_add, ψ.finiteAdelicChar_add]
  ring
theorem ψL_Γ {γ : AdelicGL F S0 (Fin n)} (h : γ ∈ ΓL F S0 (Fin n)) : ψL ψ γ = 1 := by
  obtain ⟨γ, rfl⟩ := mem_ΓL.1 h
  rw [ψL_eq]
  exact (congrArg₂ (fun a b => ψ.rr a * ψ.af b) (superdiagonalSum_map₂ _ _) (superdiagonalSum_map₂ _ _)).trans (ψ.semilocalChar_mul_finiteAdelicChar_eq_one _)
theorem whittaker_unipotent_mul₂ (hΓ : ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, V (γ * a) = V a) {u} (hu : u ∈ LeviUnipotentRadical F S0 n) (a) :
    WL ψ l V (u * a) = ψL ψ u * WL ψ l V a := by
  have h0 : ψL ψ u ≠ 0 := norm_ne_zero_iff.1 (by rw [ψL_norm]; exact one_ne_zero)
  have := l.q.integral_mul_right (f := fun x => V (x.1 * a) * (ψL ψ x.1)⁻¹) (fun γ hγ x => by
    simp only [Subgroup.coe_mul]
    rw [mul_assoc, hΓ _ hγ, ψL_mul γ.2 x.2, ψL_Γ hγ, one_mul]) ⟨u, hu⟩
  rw [WL, WL, ← this, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Subgroup.coe_mul]
  rw [ψL_mul x.2 hu, mul_assoc]; field_simp
theorem norm_whittaker_le₂ {B : ℝ} (hB : ∀ a, ‖V a‖ ≤ B) (a) : ‖WL ψ l V a‖ ≤ B := by
  have := l.q.prob
  simpa [WL] using norm_integral_le_of_norm_le_const (μ := l.ν.restrict l.E) (C := B)
    (f := fun u => V (u.1 * a) * (ψL ψ u.1)⁻¹) (.of_forall fun u => by simp [ψL_norm, hB])
theorem integrable_whittaker_integrand (hV : Continuous V) (a) :
    Integrable (fun u : LeviUnipotentRadical F S0 n => V (u.1 * a) * (ψL ψ u.1)⁻¹) (l.ν.restrict l.E) :=
  l.q.integrableOn ((hV.comp (by fun_prop)).mul (((ψL_cont ψ).comp continuous_subtype_val).inv₀ fun u =>
    norm_ne_zero_iff.1 (by simp [ψL_norm])))
variable {i j : Fin n} (h : (j : ℕ) = i + 1)
theorem whittaker_diagonal_mul_el (hΓ : ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, V (γ * a) = V a) (t : Fin n → (RR F S0)ˣ) (r : RR F S0) :
    WL ψ l V ((dg t, 1) * (el h r, 1)) = ψ.rr ((t i).val * ((t j)⁻¹).val * r) * WL ψ l V (dg t, 1) := by
  have := whittaker_unipotent_mul₂ (ψ := ψ) (l := l) hΓ (u := (el h ((t i).val * ((t j)⁻¹).val * r), 1))
    (mem_leviUnipotentRadical_iff_unitriangular.2 ⟨elementary_unitriangular h _, UniT.one⟩) (dg t, 1)
  rw [Prod.mk_mul_mk, diagonal_mul_elementary, ← Prod.mk_mul_mk, this, ψL_eq, superdiagonal_elementary]; simp
theorem iteratedDiff_of_shift_eigen {f : ℝ → ℂ} {c : ℂ} {r : ℝ} (hf : ∀ x, f (x + r) = c * f x) (A : ℕ) (x : ℝ) :
    DD (List.replicate A r) f x = (c - 1) ^ A * f x := by
  induction A generalizing x with
  | zero => simp
  | succ A ih => rw [List.replicate_succ, iteratedDifference_cons, dl, ih, ih, hf]; ring
open Classical in
def rw1 (w : InfinitePlace F) : ℝ →+ RR F S0 := (AddMonoidHom.inl _ _).comp (AddMonoidHom.single (fun _ => ℝ) w)
open Classical in
theorem realPlaceSingle_eq (w : InfinitePlace F) (x : ℝ) : (rw1 w x : RR F S0) = (Pi.single w x, 0) := rfl
variable {μ : Measure (GL (Fin n) (RR F S0))} [μ.IsHaarMeasure] {η : GL (Fin n) (RR F S0) → ℂ}
theorem norm_iteratedDiff_testFunction_le (hη : Test η) (w : InfinitePlace F) (A : ℕ) : ∃ K, IsCompact K ∧ ∃ C, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ 1 → ∀ g,
    ‖DD (List.replicate A r) (fun x => η ((el h (rw1 w x))⁻¹ * g)) 0‖ ≤ K.indicator (fun _ => C * |r| ^ A) g := by
  classical
  obtain ⟨hc, hs, ⟨η₁, η₂, hη₁, hη⟩, -⟩ := hη
  let cI : Matrix (Fin n) (Fin n) (RR F S0) → InfinitePlaceRealMatrices F n := fun m w a b => (m a b).1 w
  have cc : Continuous fun x : ℝ => el h (rw1 (S0 := S0) w x) := (continuous_elementary₂ h).comp (by
    exact (continuous_single (A := fun _ => ℝ) w).prodMk continuous_const)
  have hK := ((isCompact_closedBall (0 : ℝ) A).image cc).mul hs
  refine ⟨_, hK, ?_⟩
  set K := (fun x : ℝ => el h (rw1 (S0 := S0) w x)) '' Metric.closedBall 0 A * tsupport η
  by_cases h0 : ∃ g0, η g0 ≠ 0
  swap
  · refine ⟨0, le_rfl, fun r _ g => ?_⟩
    rw [iteratedDifference_eq_zero_of_ball (ε := |r|) _ (by simp) 0 (fun x _ => not_not.1 (not_exists.1 h0 _)) 0 (by simp)]; simp
  obtain ⟨g0, h0⟩ := h0
  obtain ⟨C3, hC3⟩ := hs.exists_bound_of_continuous hc
  have h1 : η₁ (cI g0.val) ≠ 0 := fun e => h0 (by rw [hη]; exact mul_eq_zero_of_left e _)
  have b3 (g : GL (Fin n) (RR F S0)) : ‖η₂ fun v a b => (g.val a b).2 v‖ ≤ C3 / ‖η₁ (cI g0.val)‖ := by
    obtain ⟨g', g1, g2⟩ := exists_mix g0 g
    have := hC3 g'
    rw [hη, norm_mul] at this
    simp only [g1, g2] at this
    rw [le_div_iff₀ (norm_pos_iff.2 h1), mul_comm]; exact this
  let L : GL (Fin n) (RR F S0) → ℝ →+ InfinitePlaceRealMatrices F n := fun g => AddMonoidHom.mk'
    (fun x => cI (single i j (-rw1 w x) * g.val)) fun x y => by
      rw [map_add, neg_add, single_add, add_mul]; rfl
  have Lx (g x) : L g x = x • L g 1 := by
    funext w' a b
    simp only [L, cI, AddMonoidHom.mk'_apply, Pi.smul_apply, smul_eq_mul]
    by_cases e : a = i
    · subst e; simp only [single_mul_apply_same, realPlaceSingle_eq, Prod.fst_mul, Prod.fst_neg, Pi.mul_apply, Pi.neg_apply,
        Pi.single_apply]; split_ifs <;> ring
    · simp [single_mul_apply_of_ne _ _ _ _ _ e]
  have cI_c : Continuous cI := by fun_prop
  obtain ⟨R1, hR1⟩ := hK.exists_bound_of_continuousOn (f := fun g => cI g.val)
    (cI_c.comp Units.continuous_val).continuousOn
  obtain ⟨R2, hR2⟩ := hK.exists_bound_of_continuousOn (f := fun g => L g 1)
    (cI_c.comp (continuous_const.matrix_mul Units.continuous_val)).continuousOn
  set R := max (max R1 R2) 0
  have R0 : 0 ≤ R := le_max_right _ _
  obtain ⟨C, hC, hD⟩ := norm_iteratedDifference_le A ℂ η₁ hη₁ R
  refine ⟨C * R ^ A * (C3 / ‖η₁ (cI g0.val)‖), by
    have := (norm_nonneg _).trans (b3 1); positivity, fun r hr g => ?_⟩
  by_cases hg : g ∈ K
  · rw [Set.indicator_of_mem hg]
    have e2 : (fun x => η ((el h (rw1 w x))⁻¹ * g)) = fun x =>
        AddMonoidHom.mulRight (η₂ fun v a b => (g.val a b).2 v) (η₁ (cI g.val + L g x)) := by
      funext x
      rw [hη, elementary_inv, Units.val_mul, elementary_val, add_mul, one_mul]
      congr 2
      funext v a b
      by_cases e : a = i
      · subst e; simp [realPlaceSingle_eq]
      · simp [single_mul_apply_of_ne _ _ _ _ _ e]
    rw [e2, iteratedDifference_comp₂, map_zero, add_zero, AddMonoidHom.mulRight_apply, norm_mul]
    have := hD (|r| * R) ((List.replicate A r).map (L g)) (cI g.val) (by positivity)
      (mul_le_of_le_one_left R0 hr) (by simp) (fun Y hY => by
        obtain ⟨-, rfl⟩ : _ ∧ Y = L g r := by simpa using hY
        rw [Lx, norm_smul]
        exact mul_le_mul_of_nonneg_left ((hR2 g hg).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (abs_nonneg _)) ((hR1 g hg).trans ((le_max_left _ _).trans (le_max_left _ _)))
    refine (mul_le_mul this (b3 g) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [Set.indicator_of_notMem hg, iteratedDifference_eq_zero_of_ball (ε := 1) _ (by simpa using fun _ => hr) 0 (fun x hx => ?_) 0 (by simp),
      norm_zero]
    refine image_eq_zero_of_notMem_tsupport fun e => hg ⟨_, ⟨x, by simpa using hx, rfl⟩, _, e, by simp⟩
theorem norm_iteratedDiff_smoothedForm_le (hV : Continuous V) {B : ℝ} (hB : ∀ a, ‖V a‖ ≤ B) (hη : Test η) (hc : conv μ V η = V)
    (w : InfinitePlace F) (A : ℕ) : ∃ C, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ 1 → ∀ g,
    ‖DD (List.replicate A r) (fun x => V (g * (el h (rw1 w x), 1))) 0‖ ≤ C * |r| ^ A := by
  obtain ⟨K, hK, C, hC, hD⟩ := norm_iteratedDiff_testFunction_le h hη w A
  have B0 := (norm_nonneg _).trans (hB 1)
  refine ⟨B * C * μ.real K, by positivity, fun r hr g => ?_⟩
  have e1 : (fun x => V (g * (el h (rw1 w x), 1))) =
      fun x => ∫ y, V (g * (y, 1)) * η ((el h (rw1 w x))⁻¹ * y) ∂μ := by
    funext x; rw [← conv_shift, hc]
  have hint (x : ℝ) : Integrable (fun y => V (g * (y, 1)) * η ((el h (rw1 w x))⁻¹ * y)) μ :=
    ((hV.comp (continuous_const.mul (continuous_id.prodMk continuous_const))).mul
      (hη.1.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (hη.2.1.comp_homeomorph (Homeomorph.mulLeft _)).mul_left
  rw [e1, (iteratedDifference_integral₂ hint _ 0).2]
  refine (norm_integral_le_of_norm_le (g := K.indicator fun _ => B * (C * |r| ^ A))
    ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
    (.of_forall fun y => ?_)).trans_eq (by rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul]; ring)
  have := iteratedDifference_comp₂ (AddMonoidHom.id ℝ) 0 (AddMonoidHom.mulLeft (V (g * (y, 1))))
    (fun x => η ((el h (rw1 w x))⁻¹ * y)) (List.replicate A r) 0
  simp only [AddMonoidHom.id_apply, zero_add, AddMonoidHom.coe_mulLeft, List.map_replicate] at this
  rw [this, norm_mul]
  refine (mul_le_mul (hB _) (hD r hr y) (norm_nonneg _) B0).trans_eq ?_
  by_cases hy : y ∈ K <;> simp [hy]
theorem semilocalChar_mul_rw1 (w : InfinitePlace F) (a : RR F S0) (x : ℝ) : ψ.rr (a * rw1 w x) = ψ.re w (a.1 w * x) := by
  classical
  rw [GlobalAddCharacter.rr, realPlaceSingle_eq, Finset.prod_eq_single w fun b _ hb => by simp [hb]] <;> simp
include h in
theorem decay_re (hV : Continuous V) (hΓ : ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, V (γ * a) = V a) {B : ℝ}
    (hB : ∀ a, ‖V a‖ ≤ B) (hη : Test η) (hc : conv μ V η = V) (w : InfinitePlace F) (A : ℕ) :
    ∃ C, ∀ t : Fin n → (RR F S0)ˣ, ‖WL ψ l V (dg t, 1)‖ * |((t i).val * ((t j)⁻¹).val).1 w| ^ A ≤ C := by
  obtain ⟨C, hC, hD⟩ := norm_iteratedDiff_smoothedForm_le h hV hB hη hc w A
  have B0 := (norm_nonneg _).trans (hB 1)
  set m := |(2 * ψ.α w)⁻¹|
  refine ⟨(B + C) * m ^ A, fun t => ?_⟩
  set a := (t i).val * ((t j)⁻¹).val
  rcases le_or_gt |a.1 w| m with ha | ha
  · exact mul_le_mul ((norm_whittaker_le₂ hB _).trans (by linarith)) (by gcongr) (by positivity) (by positivity)
  have a0 : a.1 w ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt ha)
  set r := (2 * ψ.α w)⁻¹ / a.1 w
  have hr : |r| * |a.1 w| = m := by rw [← abs_mul, div_mul_cancel₀ _ a0]
  have hr1 : |r| ≤ 1 := by rw [abs_div]; exact div_le_one_of_le₀ ha.le (abs_nonneg _)
  have f (x : ℝ) : WL ψ l V ((dg t, 1) * (el h (rw1 w x), 1)) = ψ.re w (a.1 w * x) * WL ψ l V (dg t, 1) := by
    rw [whittaker_diagonal_mul_el h hΓ, semilocalChar_mul_rw1]
  have c : ψ.re w (a.1 w * r) = -1 := by
    rw [GlobalAddCharacter.re, mul_div_cancel₀ _ a0, ← Complex.exp_pi_mul_I]
    congr 1
    have : (ψ.α w : ℂ) ≠ 0 := by exact_mod_cast ψ.neR w
    push_cast; field_simp
  have e := iteratedDiff_of_shift_eigen (f := fun x => WL ψ l V ((dg t, 1) * (el h (rw1 w x), 1))) (c := -1) (r := r)
    (fun x => by rw [f, f, mul_add, ψ.re_add, c]; ring) A 0
  have := l.q.prob
  have b : ‖DD (List.replicate A r) (fun x => WL ψ l V ((dg t, 1) * (el h (rw1 w x), 1))) 0‖ ≤ C * |r| ^ A := by
    simp only [WL]
    rw [(iteratedDifference_integral₂ (fun x => integrable_whittaker_integrand hV _) _ 0).2]
    refine (norm_integral_le_of_norm_le_const (C := C * |r| ^ A) (.of_forall fun u => ?_)).trans_eq (by simp)
    have := iteratedDifference_comp₂ (AddMonoidHom.id ℝ) 0 (AddMonoidHom.mulRight (ψL ψ u.1)⁻¹)
      (fun x => V (u.1 * (dg t, 1) * (el h (rw1 w x), 1))) (List.replicate A r) 0
    simp only [AddMonoidHom.id_apply, zero_add, AddMonoidHom.mulRight_apply, List.map_replicate] at this
    simp only [← mul_assoc]
    rw [this, norm_mul, norm_inv, ψL_norm, inv_one, mul_one]
    exact hD r hr1 _
  rw [e, f, mul_zero, ψ.re_zero, one_mul, norm_mul, norm_pow] at b
  have : ‖WL ψ l V (dg t, 1)‖ ≤ C * |r| ^ A := le_trans (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by norm_num))) b
  calc _ ≤ C * |r| ^ A * |a.1 w| ^ A := by gcongr
    _ = C * m ^ A := by rw [mul_assoc, ← mul_pow, hr]
    _ ≤ _ := by gcongr; linarith
include h in
theorem decay_fin (hΓ : ∀ γ ∈ ΓL F S0 (Fin n), ∀ a, V (γ * a) = V a) {B : ℝ} (hs : FinSmooth V)
    (hB : ∀ a, ‖V a‖ ≤ B) (hη : Test η) (hc : conv μ V η = V) (v : S0) (A : ℕ) :
    ∃ C, ∀ t : Fin n → (RR F S0)ˣ, ‖WL ψ l V (dg t, 1)‖ * ‖((t i).val * ((t j)⁻¹).val).2 v‖ ^ A ≤ C := by
  classical
  have B0 := (norm_nonneg _).trans (hB 1)
  have h1 := conv_fin (μ := μ) hs hη
  rw [hc] at h1
  let e : Fv F v.1 → AdelicGL F S0 (Fin n) := fun x => (el h (0, Pi.single v x), 1)
  have ec : Continuous e :=
    ((continuous_elementary₂ (A := RR F S0) h).comp (continuous_const.prodMk
      (continuous_single (A := fun v : S0 => Fv F v.1) v))).prodMk continuous_const
  have e0 : e 0 = 1 := by simp only [e, Pi.single_zero]; exact Prod.ext (elementary_zero₃ h) rfl
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 ((ec.tendsto' 0 1 e0).eventually h1)
  obtain ⟨x0, hx0⟩ : ∃ x, ψ.ψS v x ≠ 1 := by
    by_contra! k; exact ψ.neS v (AddChar.ext _ _ k)
  refine ⟨B * (‖x0‖ / δ) ^ A, fun t => ?_⟩
  set a := (t i).val * ((t j)⁻¹).val
  rcases le_or_gt ‖a.2 v‖ (‖x0‖ / δ) with ha | ha
  · exact mul_le_mul (norm_whittaker_le₂ hB _) (by gcongr) (by positivity) B0
  have a0 : a.2 v ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) ha)
  have h3 := h2 (y := x0 / a.2 v) (by
    rw [dist_zero_right, norm_div, div_lt_iff₀ (norm_pos_iff.2 a0), mul_comm, ← div_lt_iff₀ hδ]; exact ha)
    ((map_elementary₂ h _ _).trans (elementary_zero₃ h))
  have h4 : WL ψ l V ((dg t, 1) * e (x0 / a.2 v)) = WL ψ l V (dg t, 1) := by
    simp only [WL, ← mul_assoc, h3]
  rw [whittaker_diagonal_mul_el h hΓ, GlobalAddCharacter.rr, Finset.prod_eq_single v (fun b _ hb => by simp [hb]) (by simp)] at h4
  simp only [Prod.fst_mul, mul_zero, Pi.zero_apply, ψ.re_zero, Finset.prod_const_one, one_mul, Prod.snd_mul,
    Pi.mul_apply, Pi.single_eq_same] at h4
  have h5 : WL ψ l V (dg t, 1) = 0 := by
    by_contra k
    have := mul_right_cancel₀ k (h4.trans (one_mul _).symm)
    erw [mul_div_cancel₀ _ a0] at this
    exact hx0 (Circle.ext this)
  rw [h5]; simp; positivity
end SymplecticTransfer.LatticeCoverIntegrals
