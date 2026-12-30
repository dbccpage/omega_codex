import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IsogenyGerm

open MvPowerSeries Matrix Filter Complex
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.W
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {io : ℂ →+* ℂ_[p]} {Z : Lin n g} {z w w' : Fin n → ℂ}

abbrev BB (io : ℂ →+* ℂ_[p]) (n : ℕ) : Subring (Fn n) := GermsWithSeriesIn io (S.BoundedPowerSeries ℂ_[p] n).toSubring
def IsSmallOnDisc₃ (io : ℂ →+* ℂ_[p]) (r : ℝ) (F : Fn n) : Prop := AnalyticAt ℂ F 0 ∧ ∀ d ≠ 0, ‖coeff d (T io F)‖ ≤ r
theorem IsSmallOnDisc₃.congr {r} {F G : Fn n} (a : IsSmallOnDisc₃ io r F) (h : F =ᶠ[nhds 0] G) : IsSmallOnDisc₃ io r G := ⟨a.1.congr h, T_congr io h ▸ a.2⟩
theorem IsSmallOnDisc₃.le {r} {F : Fn n} (a : IsSmallOnDisc₃ io r F) (d) : ‖coeff d (T io F)‖ ≤ max r ‖io (F 0)‖ := by
  by_cases h : d = 0
  · rw [h, T_zero]; exact le_max_right _ _
  · exact le_max_of_le_left (a.2 d h)
theorem IsSmallOnDisc₃.mem {r} {F : Fn n} (a : IsSmallOnDisc₃ io r F) : F ∈ BB io n := ⟨a.1, _, a.le⟩

theorem eventually_isSmallOnDisc_comp_smul {F : Fn n} (h : F ∈ GermsWithSeriesIn io (Cv n p)) {r : ℝ} (r0 : 0 < r) : ∀ᶠ k : ℕ in atTop, IsSmallOnDisc₃ io r (F ∘ (((p : ℂ) ^ k) • ·)) := by
  obtain ⟨c, c1, b⟩ := ((eventually_ge_atTop 1).and (eventually_coeff_bound_of_convergent h.2)).exists
  filter_upwards [small io c, small io (c * c / r)] with k a a'
  refine ⟨h.1.comp_of_eq (analyticAt_const_smul_id _ 0) (smul_zero _), fun d hd => ?_⟩
  rw [scale io _ d F h.1, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (b d) (by positivity)).trans ?_
  rw [pow_succ, ← mul_assoc, ← mul_pow]
  rw [← mul_div_assoc, div_le_one r0, ← mul_assoc] at a'
  exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) a (by rwa [Ne, Finsupp.degree_eq_zero_iff])) (by positivity)).trans a'

theorem pull (f : Φ.Fam l) (hz : z ∈ Φ.T) {τ : (Fin n → ℂ) → Fin n → ℂ} (a : AnalyticAt ℂ τ 0) (t0 : τ 0 = z) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (hu : ∀ i, IsSmallOnDisc₃ io r fun ξ => Φ.y (τ ξ) i - Φ.y z i) {ξ : Fin n → ℂ_[p]} (hξ : ‖ξ‖ < 1) : ∃ x : Fin n → ℂ_[p],
      (∀ i, x i - io (Φ.y z i) = S.ev ξ (T io fun ξ => Φ.y (τ ξ) i - Φ.y z i) ∧ ‖x i - io (Φ.y z i)‖ ≤ r) ∧
      ∀ G ∈ Φ.SlowGrowthSubring io z, G ∘ τ ∈ BB io n ∧ S.ev ξ (T io (G ∘ τ)) = Φ.val io z x G := by
  let β : Fin n → S.BoundedPowerSeries ℂ_[p] n := fun i => ⟨_, (hu i).mem.2⟩
  have b : ∀ i, ‖β i‖ ≤ r := fun i => S.norm_le fun d => ((hu i).le d).trans (by simp [t0, r0])
  have hβ : ‖β‖ < 1 := ((pi_norm_le_iff_of_nonneg r0).2 b).trans_lt r1
  refine ⟨fun i => io (Φ.y z i) + S.ev ξ (β i).1, fun i => ?_, fun G hG => ?_⟩
  · simp only [add_sub_cancel_left]
    exact ⟨rfl, S.ev_le hξ fun d => (S.le_norm _ d).trans (b i)⟩
  obtain ⟨g1, g2⟩ : AnalyticAt ℂ (G ∘ Φ.sec z) 0 ∧ HasPolynomialGrowthCoeff (T io (G ∘ Φ.sec z)) := mem_admissible_iff.1 hG
  have au : AnalyticAt ℂ (fun ξ => Φ.y (τ ξ) - Φ.y z) 0 := ((f.chart.1 z hz).comp_of_eq a t0).sub (analyticAt_const (v := Φ.y z))
  have u0 : (fun ξ => Φ.y (τ ξ) - Φ.y z) 0 = 0 := by simp [t0]
  have e : (G ∘ Φ.sec z) ∘ (fun ξ => Φ.y (τ ξ) - Φ.y z) =ᶠ[nhds 0] G ∘ τ :=
    ((tend a t0).eventually (eventually_section_coordinate_sub f hz)).mono fun ξ k => congrArg G k
  have k := (MvPowerSeries.ext fun d => subst io au u0 β (fun _ => rfl) hβ d _ g1 g2).trans (T_congr io e)
  refine ⟨⟨(g1.comp_of_eq au u0).congr e, k ▸ (S.ev β _).2⟩, ?_⟩
  rw [← k, ev_ev hξ hβ g2, Raw.val_eq]
  simp only [add_sub_cancel_left]
  rfl

theorem family (f : Φ.Fam l) (hS : Std Φ Z 0) (hw : w ∈ Φ.T) (hw' : w' ∈ Φ.T) (h : Φ.Good io w) (h' : Φ.Good io w') {φ : Mx g ℤ} {μ : ℕ} (μ0 : μ ≠ 0)
    (hφ : φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g) (ho : Hom Φ w w' φ) {Δ : Fn n} (hΔ : Δ ∈ Φ.SlowGrowthSubring io w) (Δ0 : Δ w ≠ 0) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    ∀ᶠ x in nhds (io ∘ Φ.y w), ∃ (x' : Fin n → ℂ_[p]) (τ τ' : (Fin n → ℂ) → Fin n → ℂ) (B : Subring (Fn n)) (ψ : B →+* ℂ_[p]),
      (∀ i, ‖x' i - io (Φ.y w' i)‖ ≤ r) ∧ (∀ u, τ u ∈ Φ.T ∧ τ' u ∈ Φ.T ∧ Hom Φ (τ u) (τ' u) φ ∧ Δ (τ u) ≠ 0) ∧
      (∀ G ∈ Φ.SlowGrowthSubring io w, ∃ k : G ∘ τ ∈ B, ψ ⟨_, k⟩ = Φ.val io w x G) ∧ (∀ G ∈ Φ.SlowGrowthSubring io w', ∃ k : G ∘ τ' ∈ B, ψ ⟨_, k⟩ = Φ.val io w' x' G) ∧
      (fun u => (Δ (τ u))⁻¹) ∈ B ∧ ∀ i j, (fun u => (Φ.per (τ u))⁻¹ i j) ∈ B := by
  classical
  obtain ⟨H, aH, H0, eH, cH⟩ := germ f hS hw hw' h h' μ0 hφ ho
  obtain ⟨as, s0, es⟩ := f.chart.2 w hw
  have c1 : ∀ i, (fun ξ : Fin n → ℂ => ξ i) ∈ GermsWithSeriesIn io (Cv n p) := fun i =>
    ⟨analyticAt_pi_iff.1 analyticAt_id i, by rw [T_X]; exact mem_convergentSeries_of_polynomialGrowth (hasPolynomialGrowthCoeff_X i)⟩
  have c2 := inv_entry_mem_convergent_germs (M := fun ξ => of fun _ _ : Fin 1 => Δ (Φ.sec w ξ)) (fun _ _ => comp_section_mem_convergent_of_admissible hΔ) (by simpa [s0]) 0 0
  have c3 := inv_entry_mem_convergent_germs (M := fun ξ => Φ.per (Φ.sec w ξ)) (fun i j => comp_section_mem_convergent_of_admissible (fullPeriodMatrix_entry_mem_admissible f hw h i j)) (by simpa only [s0] using (f.per_unit hw).ne_zero)
  obtain ⟨k, ⟨k0, k1⟩, k2, k3⟩ := (((eventually_all.2 fun i => eventually_isSmallOnDisc_comp_smul (cH i) r0).and (eventually_all.2 fun i => eventually_isSmallOnDisc_comp_smul (c1 i) r0)).and
    ((eventually_isSmallOnDisc_comp_smul c2 r0).and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_isSmallOnDisc_comp_smul (c3 i j) r0))).exists
  have q0 := pk0 io k
  generalize (p : ℂ) ^ k = q at *
  let N : (Fin n → ℂ) → Prop := fun ξ => Φ.sec w ξ ∈ Φ.T ∧ H ξ ∈ Φ.T ∧ Hom Φ (Φ.sec w ξ) (H ξ) φ ∧ Δ (Φ.sec w ξ) ≠ 0
  have eN : ∀ᶠ ξ in nhds 0, N ξ := by
    filter_upwards [f.sec_mem hw, eH, (comp_section_mem_convergent_of_admissible hΔ).1.continuousAt.eventually_ne (y := 0) (by simpa [s0])] with ξ a b c using ⟨a, b.1, b.2, c⟩
  obtain ⟨v, vN, ev⟩ : ∃ v : (Fin n → ℂ) → Fin n → ℂ, (∀ u, N (v u)) ∧ (q • ·) =ᶠ[nhds 0] v := by
    refine ⟨fun u => if N (q • u) then q • u else 0, fun u => ?_, ?_⟩
    · simp only
      split_ifs with h
      exacts [h, eN.self_of_nhds]
    · exact ((tend (analyticAt_const_smul_id q 0) (smul_zero q)).eventually eN).mono fun ξ k => (if_pos k).symm
  have av := (analyticAt_const_smul_id q 0).congr ev
  have v0 : v 0 = 0 := ev.self_of_nhds.symm.trans (smul_zero q)
  have e1 : ∀ i, (fun ξ => q * ξ i) =ᶠ[nhds 0] fun ξ => Φ.y (Φ.sec w (v ξ)) i - Φ.y w i := fun i => by
    filter_upwards [ev, (tend av v0).eventually es] with ξ a b
    rw [b, ← a]; simp
  filter_upwards [Metric.ball_mem_nhds _ (norm_pos_iff.2 q0)] with x hx
  have hξ : ‖(io q)⁻¹ • (x - io ∘ Φ.y w)‖ < 1 := by
    rwa [norm_smul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 q0), ← mem_ball_iff_norm]
  obtain ⟨x₁, a1, b1⟩ := pull f hw (as.comp_of_eq av v0) (by simp [v0, s0]) r0.le r1 (fun i => (k1 i).congr (e1 i)) hξ
  obtain ⟨x', a2, b2⟩ := pull f hw' (aH.comp_of_eq av v0) (by simp [v0, H0]) r0.le r1 (fun i => (k0 i).congr (ev.fun_comp _)) hξ
  obtain rfl : x₁ = x := funext fun i => by
    have := (a1 i).1.trans (congrArg _ (T_congr io (e1 i)).symm)
    rw [T_cm io q (c1 i).1, T_X, S.ev_mul hξ (hasPolynomialGrowthCoeff_C _) (hasPolynomialGrowthCoeff_X _), S.ev_C, S.ev_X] at this
    simpa [q0] using this
  refine ⟨x', _, _, BB io n, (S.evB (F := ℂ_[p]) hξ).toRingHom.comp (GermTaylorHom io _), fun i => (a2 i).2, vN, fun G k => ⟨(b1 G k).1, (b1 G k).2⟩,
    fun G k => ⟨(b2 G k).1, (b2 G k).2⟩, (k2.congr (ev.mono fun ξ a => ?_)).mem, fun i j => ((k3 i j).congr (ev.fun_comp _)).mem⟩
  simp [← a, inv_subsingleton]

end MumfordTateTateForms.LG.LevelRing.W
