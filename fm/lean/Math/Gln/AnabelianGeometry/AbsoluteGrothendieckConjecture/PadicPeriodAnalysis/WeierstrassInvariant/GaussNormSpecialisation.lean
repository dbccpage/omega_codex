import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.PolynomialNormAttained
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem exists_integral_point_norm_tsum_eq (S : W4Base p Cp G) {e : ℕ} (b : (Fin e →₀ ℕ) → Cp)
    (hb : Tendsto b cofinite (𝓝 0)) {B : ℝ} (hB : ∀ J, ‖b J‖ ≤ B) (J0 : Fin e →₀ ℕ)
    (hJ0 : ‖b J0‖ = B) (hBpos : 0 < B) :
    ∃ w : Fin e → Cp, (∀ l, w l ∈ S.K' ∧ ‖w l‖ ≤ 1) ∧ ‖∑' J, b J * ∏ l, w l ^ J l‖ = B := by
  classical
  have hb0 : b J0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hJ0; linarith
  set c : (Fin e →₀ ℕ) → Cp := fun J => (b J0)⁻¹ * b J with hcdef
  have hcn : ∀ J, ‖c J‖ = ‖b J‖ / B := by
    intro J; rw [hcdef, norm_mul, norm_inv, hJ0]; ring
  have hc1 : ∀ J, ‖c J‖ ≤ 1 := by
    intro J; rw [hcn, div_le_one hBpos]; exact hB J
  have hcJ0 : ‖c J0‖ = 1 := by rw [hcn, hJ0, div_self hBpos.ne']
  have hct : Tendsto (fun J => ‖c J‖) cofinite (𝓝 0) := by
    have := (hb.const_mul (b J0)⁻¹).norm
    simpa [hcdef] using this
  have hD : {J | ¬ ‖c J‖ < 1 / 2}.Finite :=
    Filter.eventually_cofinite.mp (hct.eventually (gt_mem_nhds (by norm_num)))
  set Ds := hD.toFinset with hDs
  have hmemD : ∀ J, J ∈ Ds ↔ ¬ ‖c J‖ < 1 / 2 := by
    intro J; rw [hDs, Set.Finite.mem_toFinset]; rfl
  set P : MvPolynomial (Fin e) Cp := ∑ J ∈ Ds, MvPolynomial.monomial J (c J) with hPdef
  have hPc : ∀ I, P.coeff I = if I ∈ Ds then c I else 0 := by
    intro I
    rw [hPdef, CompatibilityTheory.MvPolynomial.coeff_sum]
    simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hJ0D : J0 ∈ Ds := by rw [hmemD, hcJ0]; norm_num
  obtain ⟨w, hw, hwP⟩ := exists_norm_mvPolynomial_eval_eq_one S e P (fun I => by
      rw [hPc]; split_ifs
      · exact hc1 I
      · simp) J0 (by rw [hPc, if_pos hJ0D]; exact hcJ0)
  refine ⟨w, hw, ?_⟩
  set f : (Fin e →₀ ℕ) → Cp := fun J => c J * ∏ l, w l ^ J l with hfdef
  have hprod : ∀ J : Fin e →₀ ℕ, ‖∏ l, w l ^ J l‖ ≤ 1 := by
    intro J
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw l).2
  have hevP : MvPolynomial.eval w P = ∑ J ∈ Ds, f J := by
    rw [hPdef, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  set f1 : (Fin e →₀ ℕ) → Cp := fun J => if J ∈ Ds then f J else 0 with hf1
  set f2 : (Fin e →₀ ℕ) → Cp := fun J => if J ∈ Ds then 0 else f J with hf2
  have hsplit : ∀ J, f J = f1 J + f2 J := by
    intro J; simp only [hf1, hf2]; split_ifs <;> simp
  have hs1 : Summable f1 := summable_of_ne_finset_zero (s := Ds) fun J hJ => by
    simp only [hf1]; rw [if_neg hJ]
  have hf2le : ∀ J, ‖f2 J‖ ≤ ‖c J‖ := by
    intro J; simp only [hf2]; split_ifs
    · simp
    · rw [hfdef, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hprod J)
  have hs2 : Summable f2 :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (squeeze_zero_norm hf2le hct)
  have ht1 : ∑' J, f1 J = ∑ J ∈ Ds, f J := by
    rw [tsum_eq_sum (s := Ds) fun J hJ => by simp only [hf1]; rw [if_neg hJ]]
    exact Finset.sum_congr rfl fun J hJ => by simp only [hf1]; rw [if_pos hJ]
  have ht2 : ‖∑' J, f2 J‖ ≤ 1 / 2 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by norm_num) fun J => ?_
    simp only [hf2]; split_ifs with hJ
    · simp
    · rw [hmemD, not_not] at hJ
      rw [hfdef, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hprod J)).trans hJ.le
  have htot : ‖∑' J, f J‖ = 1 := by
    rw [tsum_congr hsplit, hs1.tsum_add hs2, ht1, ← hevP]
    have hne : ‖MvPolynomial.eval w P‖ ≠ ‖∑' J, f2 J‖ := by
      rw [hwP]; intro h; rw [← h] at ht2; norm_num at ht2
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hwP]
    exact max_eq_left (ht2.trans (by norm_num))
  have hbf : ∀ J, b J * ∏ l, w l ^ J l = b J0 * f J := by
    intro J; rw [hfdef, hcdef]; field_simp
  rw [tsum_congr hbf, tsum_mul_left, norm_mul, htot, hJ0, mul_one]

theorem existsNormPreservingPoint_thm (S : W4Base p Cp G) : existsNormPreservingPoint S := by
  intro F _ _ g hg hg0
  obtain ⟨hr, _⟩ := mem_OP hg
  obtain ⟨I1, hI1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.exists_norm_coeff_mul_eq_polyradiusGaussNorm (polydisc_rad_pos S) hr hg0
  set n := I1 0 with hn
  set J0 := Finsupp.tail I1 with hJ0
  have hI1c : consIndex S.e n J0 = I1 := by rw [consIndex_eq_finsupp_cons]; exact Finsupp.cons_tail I1
  have hMpos : 0 < S.gauss g := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_pos (polydisc_rad_pos S) hr hg0
  have hvr : 0 < ‖S.vr‖ ^ n := pow_pos (norm_pos_iff.mpr S.baseElementNeZero) n
  have hle' : ∀ l, ‖S.vr' l‖ ≤ ‖S.vr' l‖ := fun l => le_rfl
  have hbB : ∀ J, ‖specializationTerm S S.vr' g n J‖ ≤ S.gauss g / ‖S.vr‖ ^ n := by
    intro J
    rw [le_div_iff₀ hvr, mul_comm]
    exact (specializationTerm_le S hle' g n J).trans (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hr _)
  have hbJ0 : ‖specializationTerm S S.vr' g n J0‖ = S.gauss g / ‖S.vr‖ ^ n := by
    rw [eq_div_iff hvr.ne']
    show _ = polyradiusGaussNorm S.rad g
    rw [← hI1, ← hI1c, radPow_cons]
    unfold specializationTerm
    rw [norm_mul, norm_prod]
    simp only [norm_pow]
    ring
  obtain ⟨w, hw, hwn⟩ := exists_integral_point_norm_tsum_eq S (specializationTerm S S.vr' g n) (specializationTerm_tendsto S hle' hr n)
    hbB J0 hbJ0 (div_pos hMpos hvr)
  set u0 : Fin S.e → Cp := fun l => S.vr' l * w l with hu0
  have hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖ := fun l => by
    rw [hu0, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hw l).2
  refine ⟨u0, ⟨fun l => mul_mem (S.vr'_mem l) (hw l).1, hu⟩, ?_⟩
  refine le_antisymm (unitGaussNormOneVar_specializeSeries_le S hu hr) ?_
  have hrest := ev_restr S hu hr
  have hcf := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hrest (Finsupp.single 0 n)
  simp only [finsupp_prod_one_pow_eq_one₂, mul_one] at hcf
  rw [coeff_specializeSeries] at hcf
  simp only [Finsupp.single_eq_same] at hcf
  have heq : ∀ J, specializationTerm S u0 g n J = specializationTerm S S.vr' g n J * ∏ l, w l ^ J l := by
    intro J
    simp only [specializationTerm, hu0, mul_pow, Finset.prod_mul_distrib]
    ring
  rw [tsum_congr heq, norm_mul, norm_pow, hwn, mul_div_cancel₀ _ hvr.ne'] at hcf
  exact hcf

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
