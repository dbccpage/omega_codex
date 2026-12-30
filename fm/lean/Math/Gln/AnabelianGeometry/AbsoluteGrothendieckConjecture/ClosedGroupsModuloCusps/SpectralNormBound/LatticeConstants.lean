import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.SublatticeComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.PadicExponents

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ} {io : ℂ_[p] →+* CC}
  {β : Fin 2 → (Fin h → ℤ_[p]) → CC}

theorem bd_smul (hl : DiscClassDeformation.Lin io β) (i : Fin 2) (c : ℤ_[p]) (a : Fin h → ℤ_[p]) :
    β i (c • a) = io (GaussFieldAbelConverse.zc p c) * β i a := by
  rw [hl i (c • a), hl i a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by simp [mul_assoc]

theorem bd_lip (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖β 0 a‖ ≤ B * ‖a‖ := by
  refine ⟨∑ l, ‖β 0 (Pi.single l 1)‖, by positivity, fun a => ?_⟩
  rw [hl 0 a, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul, hio, De.norm_zc_eq_norm, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a l) (norm_nonneg _)

theorem bd_delta (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (XX : Finset CC)
    (hX : ∀ y ∈ XX, ∀ y' ∈ XX, Eqv (β 0) y y' → y = y') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ XX, ∀ y' ∈ XX, y ≠ y' → ∀ a, δ ≤ ‖β 0 a + (y' - y)‖ := by
  obtain ⟨B, -, hB⟩ := bd_lip hio hl
  have hβ := beta_add_of_lin io hl
  have hc : Continuous (β 0) := AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' (β 0) (hβ 0)) B hB
  have h1 : ∀ z : CC × CC, ∃ δ : ℝ, 0 < δ ∧ (z ∈ XX ×ˢ XX → z.1 ≠ z.2 → ∀ a, δ ≤ ‖β 0 a + (z.2 - z.1)‖) := fun z => by
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn (f := fun a => ‖β 0 a + (z.2 - z.1)‖) Set.univ_nonempty
      (by fun_prop)
    by_cases h0 : β 0 a + (z.2 - z.1) = 0
    · refine ⟨1, one_pos, fun hz hne => absurd ?_ hne⟩
      rw [Finset.mem_product] at hz
      exact (hX _ hz.2 _ hz.1 ⟨a, by linear_combination -h0⟩).symm
    · exact ⟨_, norm_pos_iff.2 h0, fun _ _ a' => ha (Set.mem_univ a')⟩
  choose δ h2 h3 using h1
  by_cases hne : (XX ×ˢ XX).Nonempty
  · obtain ⟨z, -, hz⟩ := (XX ×ˢ XX).exists_min_image δ hne
    exact ⟨δ z, h2 z, fun y hy y' hy' hn a => (hz (y, y') (Finset.mk_mem_product hy hy')).trans
      (h3 (y, y') (Finset.mk_mem_product hy hy') hn a)⟩
  · exact ⟨1, one_pos, fun y hy y' hy' => absurd ⟨(y, y'), Finset.mk_mem_product hy hy'⟩ hne⟩

theorem bd_lat (p : ℕ) [Fact p.Prime] (h j : ℕ) : ∃ (T : AddSubgroup (Fin h → ℤ_[p])) (Ξ : Finset (Fin h → ℤ_[p])),
    (∀ a, a ∈ T ↔ ∃ a', (p : ℤ_[p]) ^ j • a' = a) ∧ (∀ a, ‖a‖ ≤ ((p : ℝ)⁻¹) ^ j → a ∈ T) ∧
    ∀ a, ∃! ξ, ξ ∈ Ξ ∧ a - ξ ∈ T := by
  classical
  let T : AddSubgroup (Fin h → ℤ_[p]) := (DistribSMul.toAddMonoidHom (Fin h → ℤ_[p]) ((p : ℤ_[p]) ^ j)).range
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ∀ a, ‖a‖ ≤ ((p : ℝ)⁻¹) ^ j → a ∈ T := fun a ha => by
    have : ∀ l, ∃ c, a l = (p : ℤ_[p]) ^ j * c := fun l => Ideal.mem_span_singleton.1
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (by
        rw [zpow_neg, zpow_natCast, ← inv_pow]; exact (norm_le_pi_norm a l).trans ha))
    choose c hc using this
    exact ⟨c, funext fun l => (hc l).symm⟩
  have ho : IsOpen (T : Set (Fin h → ℤ_[p])) := T.isOpen_of_mem_nhds (g := 0)
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (by positivity : 0 < ((p : ℝ)⁻¹) ^ j))
      fun a ha => h1 a (by simpa using ha))
  have := T.quotient_finite_of_isOpen ho
  have := Fintype.ofFinite ((Fin h → ℤ_[p]) ⧸ T)
  refine ⟨T, Finset.univ.image Quotient.out, fun _ => Iff.rfl, h1, fun a => ⟨(QuotientAddGroup.mk a : _ ⧸ T).out,
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), QuotientAddGroup.eq_iff_sub_mem.1 (by simp)⟩, ?_⟩⟩
  rintro ξ ⟨h2, h3⟩
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h2
  rw [QuotientAddGroup.eq_iff_sub_mem.2 h3]; simp

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
