import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.BoundedData
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence

section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_fin (b : Dat K) (v : RamanujanSelberg.Pl F) (m : ℕ) : ind F b v m =
    ∑ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset, if fd F w ∣ m then (fd F w : ℂ) * b w (m / fd F w) else 0 := by
  rw [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v)]; rfl

theorem ind_add (a b : Dat K) : ind F (a + b) = ind F a + ind F b := by
  funext v m
  simp only [Pi.add_apply, ind_fin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

theorem ind_smul (c : ℂ) (a : Dat K) : ind F (c • a) = c • ind F a := by
  funext v m
  simp only [Pi.smul_apply, smul_eq_mul, ind_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

theorem ind_zero : ind F (0 : Dat K) = 0 := by
  funext v m; simp [ind_fin]

theorem ind_sub (a b : Dat K) : ind F (a - b) = ind F a - ind F b := by
  funext v m
  simp only [Pi.sub_apply, ind_fin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

theorem ind_star (b : Dat K) : ind F (star b) = star (ind F b) := by
  funext v m
  simp only [Pi.star_apply, ind_fin, star_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [star_mul']

variable (F K) in
def inductionAddMonoidHom : Dat K →+ Dat F where
  toFun := ind F
  map_zero' := ind_zero
  map_add' := ind_add

theorem ind_list_sum (l : List (Dat K)) : ind F l.sum = (l.map (ind F)).sum :=
  map_list_sum (inductionAddMonoidHom F K) l

theorem ind_bdd {C : ℝ} {b : Dat K} (hC : 0 ≤ C) (hb : Bdd C b) : Bdd (Module.finrank F K * C) (ind F b) := by
  intro v m
  rw [ind_fin]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · rw [norm_mul, Complex.norm_natCast]
    have he : (fd F w : ℝ) ≤ ((w.asIdeal.ramificationIdx (𝓞 F) * fd F w : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
    have := hb w (m / fd F w)
    have h0 : (0 : ℝ) ≤ fd F w := Nat.cast_nonneg _
    nlinarith [norm_nonneg (b w (m / fd F w))]
  · simp only [norm_zero]; positivity

theorem ind_Bd {ϑ : ℝ} {b : Dat K} (hb : Bd ϑ b) : Bd ϑ (ind F b) := by
  obtain ⟨C, hC0, hC⟩ := bd_pos hb
  refine ⟨Module.finrank F K * C, fun v m hm => ?_⟩
  rw [ind_fin]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun w hw => ?_
  have hwv := ArtinGaloisProofs.WeakTransferDataEquality.under_eq hw
  have hq0 : (0 : ℝ) ≤ RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * (m : ℝ)) := Real.rpow_nonneg (qpos v).le _
  have hC' : 0 ≤ C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * (m : ℝ)) := mul_nonneg hC0 hq0
  split_ifs with hd
  · obtain ⟨j, hj⟩ := hd
    have hf := fd_pos (F := F) w
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · omega
      · exact h
    have hmj : m / fd F w = j := by rw [hj, Nat.mul_div_cancel_left _ hf]
    rw [norm_mul, Complex.norm_natCast, hmj]
    have key : RamanujanSelberg.q w ^ ((1 / 2 - ϑ) * (j : ℝ)) = RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * (m : ℝ)) := by
      rw [q_under (F := F), hwv, ← Real.rpow_natCast, ← Real.rpow_mul (qpos _).le, hj]
      push_cast; ring_nf
    have h1 := hC w j hj0
    rw [key] at h1
    have he : (fd F w : ℝ) ≤ ((w.asIdeal.ramificationIdx (𝓞 F) * fd F w : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
    have h0 : (0 : ℝ) ≤ fd F w := Nat.cast_nonneg _
    calc (fd F w : ℝ) * ‖b w j‖ ≤ fd F w * (C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right he hC'
  · simp only [norm_zero]; rw [mul_assoc]; positivity

theorem res_Bd {ϑ : ℝ} {a : Dat F} (ha : Bd ϑ a) : Bd ϑ (res K a) := by
  obtain ⟨C, hC0, hC⟩ := bd_pos ha
  refine ⟨C, fun w m hm => ?_⟩
  have hf := fd_pos (F := F) w
  refine (hC _ _ (Nat.mul_pos hf hm)).trans (le_of_eq ?_)
  rw [q_under (F := F) w, ← Real.rpow_natCast, ← Real.rpow_mul (qpos _).le]
  congr 2; push_cast; ring

theorem res_bdd {C : ℝ} {a : Dat F} (ha : Bdd C a) : Bdd C (res K a) := fun _ _ => ha _ _

theorem ind_AE {b b' : Dat K} (h : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (ind F b) (ind F b') := by
  have h2 : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → ∀ m, 0 < m → b w m = b' w m :=
    RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ h
  filter_upwards [h2] with v hv m hm
  rw [ind_fin, ind_fin]
  refine Finset.sum_congr rfl fun w hw => ?_
  split_ifs with hd
  · rw [hv w (ArtinGaloisProofs.WeakTransferDataEquality.under_eq hw) _ (Nat.div_pos (Nat.le_of_dvd hm hd) (fd_pos w))]
  · rfl

theorem res_AE {a a' : Dat F} (h : EqAtAlmostAllPlaces a a') : EqAtAlmostAllPlaces (res K a) (res K a') := by
  have h2 := ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) h
  filter_upwards [h2] with w hw m hm
  exact hw _ (Nat.mul_pos (fd_pos (F := F) w) hm)

theorem res_mul (a a' : Dat F) : res K (a * a') = res K a * res K a' := rfl
theorem res_star (a : Dat F) : res K (star a) = star (res K a) := rfl
theorem res_add (a a' : Dat F) : res K (a + a') = res K a + res K a' := rfl
theorem res_sub (a a' : Dat F) : res K (a - a') = res K a - res K a' := rfl
theorem res_smul (c : ℂ) (a : Dat F) : res K (c • a) = c • res K a := rfl

end two

section chars
variable {F : Type} [Field F] [NumberField F]

theorem char_bdd (hR1 : ArtinGalois.EL.R1) {χ : RamanujanSelberg.Form F} (hχ : χ.n = 1) : Bdd 1 (cuspFormDatum χ) := by
  intro v m
  unfold cuspFormDatum sat
  split_ifs with h
  · have ha := h.choose_spec
    have hcard : h.choose.card = 1 := ha.1.trans hχ
    obtain ⟨α, hα⟩ := Multiset.card_eq_one.1 hcard
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.WeakTransferDataEquality.exists_unif v
    have e1 := ha.2.2 ϖ hϖ χ.n le_rfl 1
    rw [ArtinGaloisProofs.WeakTransferDataEquality.hecke_top ha.2.1, one_mul, Nat.sub_self, mul_zero, pow_zero, one_mul] at e1
    have hloc := ((hR1 F F).1 χ v hχ).2.2.1 ϖ
    unfold ArtinGalois.EL.loc at hloc
    rw [e1] at hloc
    have h1 : χ.φ 1 ≠ 0 := by
      intro h0; rw [h0] at hloc; simp at hloc
    rw [mul_div_assoc, div_self h1, mul_one, hα, hχ] at hloc
    have hα1 : ‖α‖ = 1 := by simpa [Multiset.esymm, Multiset.powersetCard_one] using hloc
    rw [hα]; simp [ps, norm_pow, hα1]
  · simp [ps]

end chars
end ArtinGaloisProofs.e_core
