import Gln.GaussianModel.AllRanks.Limit.TameClasses
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section

namespace Grand.Limit

open Filter Topology

variable {n : ℕ} {P : Type} [Classes n P] {ι : Type*} {R : ι → ℝ}

theorem continuous_of_root_bound {E : Type*} [SeminormedAddCommGroup E] (f : E →+ Class P) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ (root P : ℝ)⁻¹) :
    Continuous f := continuous_of_continuousAt_zero f <| by
  rw [ContinuousAt, map_zero]
  exact squeeze_zero_norm h (((continuous_norm.rpow_const fun _ => .inr (inv_root_pos P).le).const_mul C).tendsto' _ _ (by simp [(root_pos P).ne']))

variable (P) in
structure Banach where
  Index : Type
  gen : Index → Class P
  summable : Summable fun j => ‖gen j‖

namespace Banach

variable (B B' : Banach P)

abbrev Coeff := lp (fun _ : B.Index => ℂ) 1

def mass : ℝ := ∑' j, ‖B.gen j‖

theorem mass_nonneg : 0 ≤ B.mass := tsum_nonneg fun _ => norm_nonneg _

private theorem norm_term_le (c : B.Coeff) (j) : ‖c j • B.gen j‖ ≤ ‖B.gen j‖ * ‖c‖ ^ (root P : ℝ)⁻¹ := by
  rw [norm_smul_class, mul_comm]; gcongr; exact lp.norm_apply_le_norm one_ne_zero c j

theorem summable_smul (c : B.Coeff) : Summable fun j => c j • B.gen j := (B.summable.mul_right _).of_norm_bounded (B.norm_term_le c)

private def totalₗ : B.Coeff →ₗ[ℂ] Class P where
  toFun c := ∑' j, c j • B.gen j
  map_add' c d := ((B.summable_smul c).tsum_add (B.summable_smul d)) ▸ tsum_congr fun j => add_smul (c j) (d j) _
  map_smul' a c := ((B.summable_smul c).tsum_const_smul a) ▸ tsum_congr fun j => mul_smul a (c j) _

def total : B.Coeff →L[ℂ] Class P :=
  ⟨B.totalₗ, continuous_of_root_bound B.totalₗ.toAddMonoidHom B.mass fun c => tsum_of_norm_bounded (B.summable.hasSum.mul_right _) (B.norm_term_le c)⟩

theorem hasSum_total (c : B.Coeff) : HasSum (fun j => c j • B.gen j) (B.total c) := (B.summable_smul c).hasSum

theorem hasSum_norm (c : B.Coeff) : HasSum (fun j => ‖c j‖) ‖c‖ := by simpa using lp.hasSum_norm (by simp) c

instance : IsClosed (B.total.ker : Set B.Coeff) := B.total.isClosed_ker

@[coe] def Space : Type := B.Coeff ⧸ B.total.ker

instance : CoeSort (Banach P) Type := ⟨Space⟩
instance : NormedAddCommGroup B := inferInstanceAs (NormedAddCommGroup (B.Coeff ⧸ B.total.ker))
instance : NormedSpace ℂ B := inferInstanceAs (NormedSpace ℂ (B.Coeff ⧸ B.total.ker))
instance : CompleteSpace B := inferInstanceAs (CompleteSpace (B.Coeff ⧸ B.total.ker))

private def proj : B.Coeff →L[ℂ] B := ⟨B.total.ker.mkQ, continuous_quot_mk⟩

private theorem norm_proj_le (c) : ‖B.proj c‖ ≤ ‖c‖ := Submodule.Quotient.norm_mk_le _ c

def incl : B →L[ℂ] Class P := ⟨B.total.ker.liftQ B.total le_rfl, continuous_quot_lift _ B.total.continuous⟩

theorem incl_injective : Function.Injective B.incl := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

variable {B} in
theorem exists_hasSum {y : B} {r : ℝ} (h : ‖y‖ < r) :
    ∃ c : B.Index → ℂ, Summable (fun j => ‖c j‖) ∧ ∑' j, ‖c j‖ < r ∧ HasSum (fun j => c j • B.gen j) (B.incl y) := by
  obtain ⟨c, rfl, hc⟩ := (QuotientAddGroup.norm_lt_iff (S := B.total.ker.toAddSubgroup) (x := y)).1 h
  exact ⟨c, (B.hasSum_norm c).summable, (B.hasSum_norm c).tsum_eq.trans_lt hc, B.hasSum_total c⟩

theorem exists_vec (j : B.Index) : ∃ y : B, B.incl y = B.gen j ∧ ‖y‖ ≤ 1 := by
  classical
  refine ⟨B.proj (lp.single 1 j 1), ?_, (B.norm_proj_le _).trans (by simp [lp.norm_single])⟩
  exact (tsum_eq_single j fun i h => by simp [h]).trans (by simp)

def vec (j : B.Index) : B := (B.exists_vec j).choose

@[simp] theorem incl_vec (j) : B.incl (B.vec j) = B.gen j := (B.exists_vec j).choose_spec.1
theorem norm_vec_le (j) : ‖B.vec j‖ ≤ 1 := (B.exists_vec j).choose_spec.2

attribute [irreducible] incl

theorem norm_incl_le (y : B) : ‖B.incl y‖ ≤ B.mass * ‖y‖ ^ (root P : ℝ)⁻¹ := by
  have c : Continuous fun r : ℝ => B.mass * r ^ (root P : ℝ)⁻¹ := (Real.continuous_rpow_const (inv_root_pos P).le).const_mul _
  refine ge_of_tendsto (c.continuousWithinAt (s := Set.Ioi ‖y‖)) (eventually_nhdsWithin_of_forall fun r hr => ?_)
  obtain ⟨c, s, l, e⟩ := exists_hasSum hr
  refine e.norm_le_of_bounded (B.summable.hasSum.mul_right _) fun j => ?_
  rw [norm_smul_class, mul_comm]; gcongr; exact (s.le_tsum j fun _ _ => norm_nonneg _).trans l.le

theorem bounded_incl {y : ι → B} (h : Bounded R y) : Bounded R fun i => B.incl (y i) :=
  ((Bounded.const _).mul (h.norm.rpow (inv_root_pos P).le)).of_le fun _ => B.norm_incl_le _

theorem negligible_incl {y : ι → B} (h : Negligible R y) : Negligible R fun i => B.incl (y i) :=
  ((Bounded.const _).mul_negligible (h.norm.rpow (inv_root_pos P))).of_le fun _ => B.norm_incl_le _

theorem exists_lift (T : Class P →L[ℂ] Class P) {M : ℝ} (hM : 0 < M) (h : ∀ j, ∃ y : B', B'.incl y = T (B.gen j) ∧ ‖y‖ ≤ M) :
    ∃ f : B →L[ℂ] B', ‖f‖ ≤ M ∧ ∀ y, B'.incl (f y) = T (B.incl y) := by
  choose v hv nv using h
  have key (y : B) (r) (hr : ‖y‖ < r) : ∃ x : B', B'.incl x = T (B.incl y) ∧ ‖x‖ ≤ M * r := by
    obtain ⟨c, s, l, e⟩ := exists_hasSum hr
    have b (j) : ‖c j • v j‖ ≤ M * ‖c j‖ := by rw [norm_smul, mul_comm]; gcongr; exact nv j
    refine ⟨∑' j, c j • v j, (B'.incl.hasSum ((s.mul_left M).of_norm_bounded b).hasSum).unique ?_,
      (tsum_of_norm_bounded (s.hasSum.mul_left M) b).trans (by gcongr)⟩
    simpa only [map_smul, hv] using T.hasSum e
  choose f hf _ using fun y => key y _ (lt_add_one _)
  let F : B →ₗ[ℂ] B' := ⟨⟨f, fun _ _ => B'.incl_injective (by simp [hf])⟩, fun _ _ => B'.incl_injective (by simp [hf])⟩
  refine ⟨F.mkContinuous M fun y => (div_le_iff₀' hM).1 (le_of_forall_gt_imp_ge_of_dense fun r hr => ?_), F.mkContinuous_norm_le hM.le _, hf⟩
  obtain ⟨x, e, b⟩ := key y r hr
  obtain rfl := B'.incl_injective (e.trans (hf y).symm)
  exact (div_le_iff₀' hM).2 b

def sum : Banach P := ⟨B.Index ⊕ B'.Index, Sum.elim B.gen B'.gen, Summable.sum _ B.summable B'.summable⟩

theorem exists_inl : ∃ f : B →L[ℂ] B.sum B', ‖f‖ ≤ 1 ∧ ∀ y, (B.sum B').incl (f y) = B.incl y :=
  exists_lift _ _ (.id _ _) one_pos fun j => (B.sum B').exists_vec (.inl j)

theorem exists_inr : ∃ f : B' →L[ℂ] B.sum B', ‖f‖ ≤ 1 ∧ ∀ y, (B.sum B').incl (f y) = B'.incl y :=
  exists_lift _ _ (.id _ _) one_pos fun j => (B.sum B').exists_vec (.inr j)

def mulLeft (x : Class P) : Banach P :=
  ⟨B.Index, fun j => x * B.gen j, (B.summable.mul_left ‖x‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_mul_le _ _⟩

theorem exists_mulLeft (x : Class P) : ∃ f : B →L[ℂ] B.mulLeft x, ‖f‖ ≤ 1 ∧ ∀ y, (B.mulLeft x).incl (f y) = x * B.incl y :=
  exists_lift _ _ ⟨.mulLeft ℂ x, continuous_const_mul x⟩ one_pos (B.mulLeft x).exists_vec

end Banach

theorem Counted.exists_banach {J : Type} {S : J → ℝ} (h : Counted S) (x : J → Class P) :
    ∃ (B : Banach P) (y : J → B) (C : ℕ), ∀ j, B.incl (y j) = x j ∧ ‖y j‖ ≤ big (S j) ^ C * ‖x j‖ ^ root P := by
  obtain ⟨C, hC⟩ := h
  let w j : ℝ := big (S j) ^ C * ‖x j‖
  have w0 (j) : 0 ≤ w j := mul_nonneg (pow_pos (big_pos _) _).le (norm_nonneg _)
  have nw (j) : ‖(w j : ℂ) ^ root P‖ = w j ^ root P := by rw [norm_pow, Complex.norm_of_nonneg (w0 j)]
  let B : Banach P := ⟨J, fun j => ((w j : ℂ) ^ root P)⁻¹ • x j, hC.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
    rw [norm_smul_class, norm_inv, nw, ← inv_pow, Real.pow_rpow_inv_natCast (inv_nonneg.2 (w0 j)) (root_pos P).ne', mul_inv, mul_assoc]
    exact mul_le_of_le_one_right (inv_big_pow_pos _ _).le inv_mul_le_one⟩
  refine ⟨B, fun j => (w j : ℂ) ^ root P • B.vec j, C * root P, fun j => ⟨?_, ?_⟩⟩
  · rw [map_smul, B.incl_vec]
    rcases eq_or_ne (x j) 0 with e | e
    · simp [B, e]
    · exact smul_inv_smul₀ (by simp [w, e, (big_pos _).ne']) _
  · rw [norm_smul, nw, pow_mul, ← mul_pow]; exact mul_le_of_le_one_right (pow_nonneg (w0 j) _) (B.norm_vec_le j)

end Grand.Limit
