import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Restrictions.UniformBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TranslationOnLeaf

namespace AbsoluteGrothendieck.DiscClassDeformation.NearComponentRestrictions
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
open AbsoluteGrothendieck.L0 (shift)

theorem on_trans [CompleteSpace CC] (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) {k : ℕ}
    (hk : ∀ i a, r i * ‖β i ((p : ℤ_[p]) ^ k • a)‖ < expConvergenceRadius p) (f : padicComplexPowerSeries p h) (hf : Tate f) :
    ∃ (T : Finset (Fin (m + 1) → Fin h → ℤ_[p])) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC),
      (∀ a ∈ T, MvPowerSeries.IsRestricted r (g a)) ∧ onL io β f = ∑ a ∈ T, br β a * g a ∧
      ∀ (χ : AddChar (Fin h → ℤ_[p]) CC) (ζ : Fin h → ℂ_[p]), (∀ a, r 0 * ‖β 0 a‖ < expConvergenceRadius p → χ a = 1) →
        (∀ l, χ (Pi.single l 1) = io (ζ l)) →
        onL io β (shift p ζ f) = ∑ a ∈ T, MvPowerSeries.C (χ (a 0)) * (br β a * g a) := by
  obtain ⟨K, T, g, e, hg⟩ := onL_mem S.hio S.lin S.pos f hf
  refine ⟨T, g, fun a ha => (hg a ha).1, e, fun χ ζ hχ hζ => ?_⟩
  let χ' : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC :=
    { toFun := fun a => χ (a 0)
      map_zero_eq_one' := χ.map_zero_eq_one
      map_add_eq_mul' := fun a b => χ.map_add_eq_mul _ _ }
  obtain ⟨τ, hτ⟩ := exists_characterTranslation S hG χ' fun a ha => hχ _ (ha 0)
  have ht : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1 := ⟨k, fun l => io.injective (by
    rw [map_pow, map_one, ← hζ, ← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    exact hχ _ (hk 0 _))⟩
  rw [← Tr_onL S hτ ζ ht hζ f hf, e, characterTranslation_sum hτ T (fun a => a) g fun a ha => (hg a ha).1]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem on_cont [CompleteSpace CC] (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (f : padicComplexPowerSeries p h) (hf : Tate f) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC, Lin io β1 →
      (∀ i a, ‖β1 i a - β i a‖ ≤ η) → HasNearComponents β β1 r K ε (onL io β f) (onL io β1 f) := by
  classical
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hr := Set_nn S
  obtain ⟨k, hk⟩ := exists_norm_prime_pow_nsmul_le (extendsPadicNorm_of_thickLeaf S) hr (fun (l : Fin h) i => β i (Pi.single l 1))
    (c := 1 / 2 * expConvergenceRadius p) (by positivity)
  have hl := W71.Fn.fn_lim (K := h * p ^ k + 1) (Nat.succ_pos _) f hf
  set b : (Fin h →₀ ℕ) → ℝ := fun d => ‖MvPowerSeries.coeff d f‖ * ((1 : ℝ) / 2) ^ (d.degree / (h * p ^ k + 1))
    with hbd
  obtain ⟨B, hB⟩ := hl.bddAbove_range_of_cofinite
  have hb0 : ∀ d, 0 ≤ b d := fun d => by positivity
  have hB0 : 0 ≤ B := (hb0 0).trans (hB ⟨0, rfl⟩)
  suffices H : ∀ ε : ℝ, 0 < ε → ε ≤ B + 1 → ∃ η : ℝ, 0 < η ∧ ∀ β1 : Fin (m + 1) → (Fin h → ℤ_[p]) → CC,
      Lin io β1 → (∀ i a, ‖β1 i a - β i a‖ ≤ η) → HasNearComponents β β1 r (B + 1) ε (onL io β f) (onL io β1 f) by
    refine ⟨B + 1, fun ε hε => ?_⟩
    obtain ⟨η, h0, H'⟩ := H (min ε 1) (lt_min hε one_pos) ((min_le_right _ _).trans (by linarith))
    refine ⟨η, h0, fun β1 h1 h2 => ?_⟩
    obtain ⟨T, g, g', e0, e1, hg⟩ := H' β1 h1 h2
    exact ⟨T, g, g', e0, e1, fun a ha => ⟨(hg a ha).1, gaussLe_mono (hg a ha).2 (min_le_left _ _)⟩⟩
  intro ε hε hεB
  have hfin : {d | ¬ b d < ε}.Finite := eventually_cofinite.mp ((tendsto_order.mp hl).2 _ hε)
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin h) ℂ_[p], ∀ d, MvPowerSeries.coeff d (P : padicComplexPowerSeries p h) =
      if d ∈ hfin.toFinset then MvPowerSeries.coeff d f else 0 :=
    ⟨∑ d ∈ hfin.toFinset, MvPolynomial.monomial d (MvPowerSeries.coeff d f), fun d => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']⟩
  have hP1 : ∀ d : Fin h →₀ ℕ, ‖MvPowerSeries.coeff d (P : padicComplexPowerSeries p h)‖ *
      ((1 : ℝ) / 2) ^ (d.degree / (h * p ^ k + 1)) ≤ b d := fun d => by
    rw [hP]; split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_mul]; exact hb0 d
  have hP2 : ∀ d : Fin h →₀ ℕ, ‖MvPowerSeries.coeff d (f - (P : padicComplexPowerSeries p h))‖ *
      ((1 : ℝ) / 2) ^ (d.degree / (h * p ^ k + 1)) ≤ min (b d) ε := fun d => by
    rw [map_sub, hP]; split_ifs with hd
    · rw [sub_self, norm_zero, zero_mul]; exact le_min (hb0 d) hε.le
    · rw [sub_zero]
      exact le_min le_rfl (not_not.mp fun h' => hd (hfin.mem_toFinset.mpr h')).le
  obtain ⟨ι, _, a, c, e⟩ := on_Pol_poly io m P
  have hC : 0 ≤ ∑ x, ‖c x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => S.pos i) Finset.univ_nonempty
  obtain ⟨Q, hQ0, hQ1, hQ2⟩ : ∃ Q : ℝ, 0 < Q ∧ Q ≤ 1 / 2 ∧ Q * (∑ x, ‖c x‖ + 1) ≤ ε :=
    ⟨min (1 / 2) (ε / (∑ x, ‖c x‖ + 1)), lt_min (by norm_num) (by positivity), min_le_left _ _,
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩
  refine ⟨Q * expConvergenceRadius p / ∑ i, r i, by positivity, fun β1 h1 h2 => ?_⟩
  have hβ : ∀ i a, r i * ‖β1 i a - β i a‖ ≤ Q * expConvergenceRadius p := fun i a => by
    have h3 := (le_div_iff₀ hR).mp (h2 i a)
    have h4 : r i ≤ ∑ i, r i := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
    nlinarith [norm_nonneg (β1 i a - β i a)]
  obtain ⟨Ξ1, S1⟩ := Set_exists S.hio h1 S.pos
  have hY0 := fun l => on_Y_pow S l (hk l)
  have hY1 : ∀ l, HLe β1 r (basisExpSubOne β1 l ^ p ^ k) (1 / 2) := fun l => on_Y_pow S1 l fun i => by
    have h3 := hk l i
    rw [Pi.smul_apply, nsmul_eq_mul] at h3 ⊢
    have h4 : ‖((p ^ k : ℕ) : CC) * (β1 i (Pi.single l 1) - β i (Pi.single l 1))‖ ≤
        ‖β1 i (Pi.single l 1) - β i (Pi.single l 1)‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one CC _)
    have h5 := IsUltrametricDist.norm_add_le_max (((p ^ k : ℕ) : CC) * β i (Pi.single l 1))
      (((p ^ k : ℕ) : CC) * (β1 i (Pi.single l 1) - β i (Pi.single l 1)))
    rw [← mul_add, add_sub_cancel] at h5
    refine (mul_le_mul_of_nonneg_left h5 (hr i)).trans ?_
    rw [mul_max_of_nonneg _ _ (hr i)]
    exact max_le h3 (((mul_le_mul_of_nonneg_left h4 (hr i)).trans (hβ i _)).trans
      (mul_le_mul_of_nonneg_right hQ1 hom.le))
  have c1 := on_Cl_pol S hG (Set_add S1) a c (K := B + 1) (by linarith) hε.le hQ0.le (by linarith) hβ
    (fun x => le_trans (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun x => ‖c x‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ x)).trans (by linarith)) hQ0.le) hQ2)
    (e β (Set_add S) ▸ on_le S hY0 _ b hl hP1 fun d => (hP1 d).trans ((hB ⟨d, rfl⟩).trans (by linarith)))
  rw [← e β (Set_add S), ← e β1 (Set_add S1)] at c1
  have c2 := on_Cl_small hr hε.le hεB
    (on_le S hY0 _ b hl (fun d => (hP2 d).trans (min_le_left _ _)) fun d => (hP2 d).trans (min_le_right _ _))
    (on_le S1 hY1 _ b hl (fun d => (hP2 d).trans (min_le_left _ _)) fun d => (hP2 d).trans (min_le_right _ _))
  have c3 := on_Cl_add hr (by linarith) hε.le c1 c2
  rwa [← GaussPointLeaf.onL_add, ← GaussPointLeaf.onL_add, add_sub_cancel] at c3

theorem restriction_translation_and_continuity (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.PolydiscRestrictionOfUniqueness p := by
  intro hU CC _ _ _ _ _ io m h β r f hio hL hR hf
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hU CC m h β r hR
  obtain ⟨Ξ, S⟩ := Set_exists hio hL fun i => (hR.gen i).1
  exact ⟨on_trans S hR.gen hk f hf, on_cont S hR.gen f hf⟩
end
end AbsoluteGrothendieck.DiscClassDeformation.NearComponentRestrictions
