import Gln.GaussianModel.AllRanks.Heights.RationalPowers
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame

namespace Grand.FarCycle
open GaussianFoundations Maass RankTwoForms.Planes Filter Topology Real NumberField
open Weil (logs abv infty)
open GaussianFoundations.Motives (Qbar)

noncomputable section
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) {x y : K} {δ : ℝ}

def hgt (x : K) : ℝ := Weil.deg (logs x ⊔ 0)

theorem deg_abs_logs (x : K) : Weil.deg |logs x| = 2 * hgt x := by simp [Weil.deg_abs, hgt]

theorem height_nonneg₂ (x : K) : 0 ≤ hgt x := Weil.deg_nonneg le_sup_right

@[simp] theorem hgt_zero : hgt (0 : K) = 0 := by simp [hgt]

@[simp] theorem height_neg₂ (x : K) : hgt (-x) = hgt x := by simp [hgt]

@[simp] theorem height_inv₂ (x : K) : hgt x⁻¹ = hgt x := by
  have := deg_abs_logs x⁻¹
  rw [Weil.logs_inv, abs_neg, deg_abs_logs] at this; linarith

theorem height_mul_le₂ (x y : K) : hgt (x * y) ≤ hgt x + hgt y := by
  by_cases! z : x = 0 ∨ y = 0
  · simpa [mul_eq_zero.2 z] using add_nonneg (height_nonneg₂ x) (height_nonneg₂ y)
  have := Weil.deg_abs_add (logs x) (logs y)
  simp only [← Weil.logs_mul z.1 z.2, deg_abs_logs] at this; linarith

theorem height_le_deg {D : Weil.Divisor K} (p : 0 ≤ D) (h : ∀ v, abv v x ≤ exp (D v)) : hgt x ≤ Weil.deg D := Weil.deg_mono <| sup_le (fun v => by
  obtain rfl | z := eq_or_ne x 0
  exacts [by simpa using p v, Weil.abv_le_exp.1 (h v) z]) p

theorem height_add_le₃ (x y : K) : hgt (x + y) ≤ hgt x + hgt y + log 2 := by
  refine (height_le_deg (D := log 2 • infty K + ((logs x ⊔ 0) + (logs y ⊔ 0)))
    (add_nonneg (smul_nonneg (log_nonneg one_le_two) Weil.infty_nonneg) (add_nonneg le_sup_right le_sup_right)) fun v => ?_).trans_eq (by simp [hgt]; ring)
  simpa [mul_comm] using Weil.abv_sum_le (s := .univ) (y := ![x, y]) (v := v) (c := log 2) (d := max (logs x v) 0 + max (logs y v) 0) (by simp [exp_log])
    (by simp [Weil.abv_le_exp]; grind)

theorem height_le_of_house_le (h : IsIntegral ℤ x) {c : ℝ} (p : 0 ≤ c) (l : house x ≤ exp c) : hgt x ≤ c := by
  refine (height_le_deg (smul_nonneg p Weil.infty_nonneg) ?_).trans (by simp)
  rintro (σ | 𝔭)
  · simpa using (norm_embedding_le_house x σ).trans l
  · simpa [Weil.abv_inr, FinitePlace.norm_embedding] using! FinitePlace.norm_le_one K 𝔭 (⟨_, h⟩ : 𝓞 K)

theorem height_int_le (z : ℤ) : hgt (z : K) ≤ log z :=
  height_le_of_house_le (isIntegral_intCast z) (log_intCast_nonneg z) (by simpa using le_exp_log |(z : ℝ)|)

theorem height_le_log_add_height_smul {N : ℤ} (z : N ≠ 0) (x : K) : hgt x ≤ log N + hgt (N • x) := by
  grw [← height_int_le (K := K), ← height_inv₂ (N : K), ← height_mul_le₂]; simp [z]

instance instIsAlgebraicInt : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩

theorem exists_height_map_le (x : K) : ∃ c, ∀ {E : Type} [Field E] [NumberField E] (f : K →+* E), hgt (f x) ≤ c := by
  obtain ⟨N, z, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ {x}
  refine ⟨log N + house (N • x), fun f => (height_le_log_add_height_smul z _).trans (add_le_add le_rfl ?_)⟩
  rw [← map_zsmul]
  exact height_le_of_house_le ((h x (by simp)).map f.toIntAlgHom) (house_nonneg _) <|
    ((canonicalEmbedding.norm_le_iff ..).2 fun σ => norm_embedding_le_house _ (σ.comp f)).trans (by linarith [add_one_le_exp (house (N • x))])

theorem ddeg_taylorSize_le_finrank_mul_height (x : K) : ddeg (taylorSize W (e x)) ≤ (Module.finrank ℚ K + 1) * hgt x + log 2 := by
  suffices ddeg (W.size (e x) ⊔ 0) ≤ (Module.finrank ℚ K + 1) * hgt x by simpa [taylorSize]
  obtain rfl | z := eq_or_ne x 0
  · simp
  have d : (0 : ℝ) < Module.finrank ℚ K := mod_cast Module.finrank_pos
  have h0 := height_nonneg₂ x
  obtain ⟨D, p, le, eq⟩ : ∃ D, 0 ≤ D ∧ logs x ≤ D ∧ Weil.deg D = hgt x := ⟨_, le_sup_right, le_sup_left, rfl⟩
  rw [Weil.deg_eq_sum (s := Finset.univ.disjSum D.support.toRight) (by simp), div_eq_iff d.ne', Finset.sum_disjSum] at eq
  have a := Finset.sum_nonneg (s := .univ) fun σ _ => p (.inl σ)
  have b := Finset.sum_nonneg (s := D.support.toRight) fun 𝔭 _ => p (.inr 𝔭)
  refine (divisor_degree_mono (sup_le (c := (W.wide e).divisor (Weil.mergeInfinitePlaces D (hgt x * Module.finrank ℚ K))) ?_ (Wide.divisor_nonneg _ ?_))).trans ?_
  · rw [W.size_eq]; refine (W.wide e).divisor_mono ?_
    rintro (_ | 𝔭)
    · rw [Logs.logs_apply, Weil.mergeInfinitePlaces_none, log_le_iff_le_exp (Logs.abs_pos _ z)]
      exact Weil.abs_none_le fun σ => Weil.abv_le_exp.2 fun _ => (le _).trans <|
        (Finset.single_le_sum (f := fun σ => D (.inl σ)) (fun σ _ => p (.inl σ)) (Finset.mem_univ σ)).trans (by linarith)
    · simpa using! le (.inr 𝔭)
  · rintro (_ | 𝔭) <;> simp; exacts [by positivity, p _]
  rw [Wide.divisorDegree_divisor_eq_sum_mul_unit, W.unit_wide, Finsupp.sum_of_support_subset (s := D.support.toRight.insertNone) _ (by rintro (_ | _) <;> simp) _ (by simp)]
  simp [mul_inv_le_iff₀ d]; linarith

variable (τ) in
open Classical in
def powAt (x : K) (δ : ℝ) (i : τ) : Qbar := if x = 0 then 1 else e x ^ rounding τ δ i

theorem hasLogs_powAt (x : K) (δ : ℝ) : HasLogs e (δ • logs x) (powAt τ e x δ) := by
  unfold powAt; split_ifs with h
  · simpa [h] using .one
  · exact .zpow h (tendsto_rounding δ)

def numAt (x : K) (δ : ℝ) : Auto L := number W (powAt τ e x δ)

theorem on_numAt (x δ) : On ∅ (numAt W e x δ).1.graph := (hasLogs_powAt e x δ).on_number

theorem numAt_int (z : ℤ) (δ) : numAt W e z δ = numPow W z δ := congrArg (number W) (by ext; simp [powAt, powSeq])

theorem numAt_mul (h : x ≠ 0) (k : y ≠ 0) (δ) : numAt W e (x * y) δ = numAt W e x δ * numAt W e y δ := by
  rw [numAt, numAt, numAt, ← (hasLogs_powAt e x δ).number_mul (hasLogs_powAt _ y δ)]
  exact congrArg (number W) (by ext; simp [powAt, h, k, mul_zpow])

variable {W e} in
theorem val_numAt (z : x ≠ 0) (p : 0 < δ) {Q} (F : RankTwoForms.Planes.Frame W Q) : (numAt W e x δ).1 = F.act fun i => e x ^ (rounding τ δ i).toNat • 1 :=
  have h := hasLogs_powAt (τ := τ) e x δ
  (h.val_eq F).trans (F.act_congr (.scalar h.poles.adm) ((eventually_rounding_pos p).mono fun i h => by simp [powAt, z, ← zpow_natCast, h.le]))

theorem hasSize_numAt (x : K) (p : 0 < δ) : HasSize (numAt W e x δ).1.graph (δ * hgt x) 0 := by
  refine (hasLogs_powAt e x δ).hasSize.mono ?_ le_rfl
  rw [hgt, ← smul_eq_mul, ← map_smul]
  exact Weil.deg_mono (sup_le (smul_le_smul_of_nonneg_left le_sup_left p.le) (smul_nonneg p.le le_sup_right))

end
end Grand.FarCycle
