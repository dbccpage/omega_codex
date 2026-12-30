import Gln.GaussianModel.AllRanks.Heights.FarHeight.Dilation

noncomputable section

namespace Grand.FarHeight
open GaussianFoundations Maass Filter Topology 𝔸 Far Scalar Real Finset MeasureTheory FarCycle
open scoped Matrix

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] (H : FarHeight W n) {φ : Test (Fin n) ℝ}

theorem site_mult : ∀ᶠ k in H.𝒰, ∀ c t, H.e k ((H.dir k).site (mult n c *ᵥ t)) = embeddingInAlgebraicClosure₂ n c * H.e k ((H.dir k).site t) := H.isLinear.mono fun k l c t => by
  have e := congrFun (mem_linearAt.1 l.mem c)
  simp only [H.lattice_eq, multAt_shrink, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e
  simp only [← site_eq, FarPoint.site, mul_sum, mul_left_comm (embeddingInAlgebraicClosure₂ n c), ← e, Matrix.mulVec, dotProduct, Rat.cast_sum, sum_mul]
  rw [sum_comm]; congr! 2; simp; ring

theorem exists_factor (a : (Fld n)ˣ) : ∃ c, ∀ᶠ k in H.𝒰, ∃ b ≠ 0, hgt b ≤ c ∧ ∀ t, (H.dir k).site (mult n a.1 *ᵥ t) = b * (H.dir k).site t := by
  obtain ⟨c, h⟩ := exists_height_map_le a.1
  refine ⟨max c 0, H.site_mult.mono fun k e => ?_⟩
  by_cases! z : ∀ t, (H.dir k).site t = 0
  · exact ⟨1, by simp [hgt, z]⟩
  obtain ⟨t, z⟩ := z
  choose f eq using fun c => show ∃ b, H.e k b = embeddingInAlgebraicClosure₂ n c from ⟨(H.dir k).site (mult n c *ᵥ t) / (H.dir k).site t, by simp [e, z]⟩
  have i := (H.e k).injective
  let F : Fld n →+* H.K k := ⟨⟨⟨f, i (by simp [eq])⟩, fun _ _ => i (by simp [eq])⟩, i (by simp [eq]), fun _ _ => i (by simp [eq])⟩
  exact ⟨F a, by simp, le_max_of_le_left (h F), fun t => i (by simp [e, F, eq])⟩

theorem addr_mult (a : (Fld n)ˣ) (k t) : addr (H.side k) (mult n a.1 *ᵥ t) = (multGL n a).1 *ᵥ addr (H.side k) t := by
  simpa only [← H.address_eq, H.lattice_eq, val_multGL, multAt_shrink] using (isStable_shrink (H.side k)).address_multAt a.1 t

theorem size_multGL (a : (Fld n)ˣ) (h : ∫ x, φ x = 0) : (H.rho 0 (multGL n a • φ) / H.rho 0 φ).Size 0 0 := by
  classical
  obtain ⟨c, factor⟩ := H.exists_factor a
  have inv (a : (Fld n)ˣ) t : mult n a.1 *ᵥ (mult n a⁻¹.1 *ᵥ t) = t := by rw [Matrix.mulVec_mulVec, ← map_mul]; simp
  let T k := H.window k ∪ (H.window k).image (mult n a⁻¹.1 *ᵥ ·)
  have v : ∀ᶠ k in H.𝒰, Covers (H.side k) (T k) φ := (H.eventually_covers φ).mono fun k h t a b => mem_union_left _ (h t a b)
  have v' : ∀ᶠ k in H.𝒰, Covers (H.side k) ((T k).image (mult n a.1 *ᵥ ·)) ⇑(multGL n a • φ) := (H.eventually_covers _).mono fun k h t l b =>
    mem_image.2 ⟨_, mem_union_right _ (mem_image_of_mem _ (h t l b)), inv a t⟩
  have x := H.origin.isNumber φ v fun _ => hasLogs_powers ..
  have y := H.origin.isNumber _ v' fun _ => hasLogs_powers ..
  have near := (H.origin.size_number_div _ v' y.logs).inv
  rw [inv_div] at near
  refine ((near.trans (y.size_div x (s := 0) fun ε p => ?_)).trans (H.origin.size_number_div φ v x.logs)).mono (by simp) (by simp)
  have zero := (tendsto_pow_atTop (HasField.pos n).ne').comp H.tendsto_side |>.const_div_atTop
  have := HasField.neZero n
  have t := (((tendsto_sum φ H.tendsto_side v).sub (H.tendsto_sum_zero φ T)).sub ((zero (φ 0)).if' (p := (0 ∈ T ·)) (zero 0))).abs.mul_const (2 * c)
  filter_upwards [t.eventually_le_const (u := 0 + ε) (by simpa [h]), factor] with k l ⟨b, z, small, e⟩
  have pos := pow_pos (H.side_pos k) n
  simp only [Function.comp, ← ite_div, ← sub_div, sub_sub, sub_add_cancel] at l
  rw [abs_div, abs_of_pos pos, div_mul_eq_mul_div, div_le_iff₀ pos] at l
  grw [← H.le_unit, ← l, ← small, ← deg_abs_logs, ← Weil.deg_abs_smul]
  refine le_of_eq ?_
  congr 2
  rw [SmallDir.scalar, SmallDir.scalar, sum_image (Function.LeftInverse.injective (inv_inv a ▸ inv a⁻¹)).injOn, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib, sum_smul]
  refine sum_congr rfl fun t _ => ?_
  rw [H.addr_mult, Test.act_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, e]
  split_ifs with s <;> simp [Weil.logs_mul, z, s]

theorem rhoHt_multGL (a : (Fld n)ˣ) (h : ∫ x, φ x = 0) : H.rhoHt 0 (multGL n a • φ - φ) = 0 :=
  (H.origin.rhoHt_nonneg _).antisymm' ((H.origin.rhoHt_le_iff _).2 (H.origin.rho_sub .. ▸ H.size_multGL a h))

end Grand.FarHeight
