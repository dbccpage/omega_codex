import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

section shift

variable {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  (B : polydiscConnectionBundle p C' g act d)

theorem sectionsOfGrowthLe_shift (hp : 0 < p) {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r)
    {x y : C'} {t : ℝ} (ht : 0 ≤ t) (hxy : ‖x - y‖ ≤ t) {w : Fin B.n → MvPowerSeries (Fin g) C'}
    (hw : w ∈ sectionsOfGrowthLe B x t r) : w ∈ sectionsOfGrowthLe B y t r := by
  have hr := pos_of_mem_admissibleNormRadii hp hrad
  set W : bundleSectionSpace B hr := normedSections.mk hr w hw.1 with hWdef
  have hWv : W.vec = w := rfl
  have h1 := (sectionsOfGrowthLe_iff B hr hrad hd x t W).1 (by rw [hWv]; exact hw)
  rw [← hWv]
  refine (sectionsOfGrowthLe_iff B hr hrad hd y t W).2 fun s hs => ?_
  obtain ⟨K, hK⟩ := h1 s hs
  have hs0 : 0 < s := lt_of_le_of_lt ht hs
  refine ⟨max K 0, fun k => ?_⟩
  set A := shiftedConnectionOperator B hr hrad hd x with hAdef
  have hA : shiftedConnectionOperator B hr hrad hd y = A + (x - y) • (1 : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) := by
    simp only [hAdef, shiftedConnectionOperator, sub_smul]
    abel
  have hc : Commute A ((x - y) • (1 : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr)) :=
    (Commute.one_right A).smul_right (x - y)
  let ev : (bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr) →+ bundleSectionSpace B hr :=
    { toFun := fun T => T W, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : ∀ T, ev T = T W := fun _ => rfl
  rw [hA, hc.add_pow', ← hev, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (le_max_right _ _) (pow_nonneg hs0.le k)) fun m hm => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
  rw [map_nsmul]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  rw [hev, smul_pow, one_pow, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, map_smul, norm_smul, norm_pow]
  have hKm : ‖(A ^ m.1) W‖ ≤ max K 0 * s ^ m.1 :=
    (hK m.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs0.le _))
  calc ‖x - y‖ ^ m.2 * ‖(A ^ m.1) W‖ ≤ s ^ m.2 * (max K 0 * s ^ m.1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hxy.trans hs.le) _) hKm (norm_nonneg _)
          (pow_nonneg hs0.le _)
    _ = max K 0 * s ^ k := by rw [← hm, pow_add]; ring

end shift

section rho

variable {actC : G →* RingAut C'} {act : G →* RingAut (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d)

theorem v_norm (hp : 1 < p) (hSB : isAdmissibleBundleFactor B) (σ : G) : ‖B.v σ‖ = 1 := by
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have h1 := hSB.2.2 σ
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (B.v σ - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (h1.trans hp1.le) le_rfl)
  · by_contra hlt
    push_neg at hlt
    have h3 := IsUltrametricDist.norm_add_le_max (B.v σ) (1 - B.v σ)
    rw [add_sub_cancel, norm_one, norm_sub_rev] at h3
    have h2 : max ‖B.v σ‖ ‖B.v σ - 1‖ < 1 := max_lt hlt (h1.trans_lt hp1)
    linarith

theorem act_C1 (hS : isPolydiscActionSetting p actC act d) (σ : G) (a : C') :
    act σ (MvPowerSeries.C a) = MvPowerSeries.C (actC σ a) := by
  have h := hS.2.2.1 σ a 1
  rwa [mul_one, map_one, mul_one] at h

theorem shiftedConnection_mem_idempotentBundleSections {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p) (x : C')
    {u : Fin B.n → MvPowerSeries (Fin g) C'} (hu : u ∈ idempotentBundleSections (B.e r) r) :
    shiftedConnection B x u ∈ idempotentBundleSections (B.e r) r :=
  sec_sub_mem (B.connectionMem r hrad u hu) (sec_Csmul_mem x hu)

theorem shift_iter_mem {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p) (x : C') (k : ℕ)
    {u : Fin B.n → MvPowerSeries (Fin g) C'} (hu : u ∈ idempotentBundleSections (B.e r) r) :
    (shiftedConnection B x)^[k] u ∈ idempotentBundleSections (B.e r) r := by
  induction k generalizing u with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (shiftedConnection_mem_idempotentBundleSections B hrad x hu)

theorem shift_Csmul {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p) (x c : C')
    {u : Fin B.n → MvPowerSeries (Fin g) C'} (hu : u ∈ idempotentBundleSections (B.e r) r) :
    shiftedConnection B x ((MvPowerSeries.C c : MvPowerSeries (Fin g) C') • u) =
      (MvPowerSeries.C c : MvPowerSeries (Fin g) C') • shiftedConnection B x u := by
  unfold shiftedConnection
  rw [B.nabla_leibniz r hrad _ (C_mem_tateAlgebraEqualRadius₇ r c) u hu, derivation_powerSeries_C_eq_zero, zero_smul, zero_add, smul_sub,
    smul_smul, smul_smul, mul_comm]

theorem shift_iter_Csmul {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p) (x c : C') (k : ℕ)
    {u : Fin B.n → MvPowerSeries (Fin g) C'} (hu : u ∈ idempotentBundleSections (B.e r) r) :
    (shiftedConnection B x)^[k] ((MvPowerSeries.C c : MvPowerSeries (Fin g) C') • u) =
      (MvPowerSeries.C c : MvPowerSeries (Fin g) C') • (shiftedConnection B x)^[k] u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shift_Csmul B hrad x c hu,
      ih (shiftedConnection_mem_idempotentBundleSections B hrad x hu)]

theorem sectionActionHom_shift (hS : isPolydiscActionSetting p actC act d) {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p)
    (σ : G) (hv : B.v σ ≠ 0) (x : C') {u : Fin B.n → MvPowerSeries (Fin g) C'}
    (hu : u ∈ idempotentBundleSections (B.e r) r) :
    B.ρ σ (shiftedConnection B x u) = (MvPowerSeries.C (B.v σ) : MvPowerSeries (Fin g) C') •
      shiftedConnection B ((B.v σ)⁻¹ * actC σ x) (B.ρ σ u) := by
  unfold shiftedConnection
  rw [map_sub, B.rho_nabla r hrad σ u hu, B.ρ_semi r hrad σ _ (C_mem_tateAlgebraEqualRadius₇ r x) u hu, smul_sub,
    smul_smul, ← map_mul, mul_inv_cancel_left₀ hv]
  simp only [act_C1 hS]

theorem sectionActionHom_shift_iter (hS : isPolydiscActionSetting p actC act d) {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p)
    (σ : G) (hv : B.v σ ≠ 0) (x : C') (k : ℕ) {u : Fin B.n → MvPowerSeries (Fin g) C'}
    (hu : u ∈ idempotentBundleSections (B.e r) r) :
    B.ρ σ ((shiftedConnection B x)^[k] u) = (MvPowerSeries.C (B.v σ ^ k) : MvPowerSeries (Fin g) C') •
      (shiftedConnection B ((B.v σ)⁻¹ * actC σ x))^[k] (B.ρ σ u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (shiftedConnection_mem_idempotentBundleSections B hrad x hu),
      sectionActionHom_shift B hS hrad σ hv x hu,
      shift_iter_Csmul B hrad _ _ k (shiftedConnection_mem_idempotentBundleSections B hrad _ (B.ρ_mem r hrad σ u hu)),
      Function.iterate_succ_apply, smul_smul, ← map_mul, pow_succ]

theorem sectionActionHom_growth (hp : 1 < p) (hS : isPolydiscActionSetting p actC act d) (hSB : isAdmissibleBundleFactor B)
    (σ : G) {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p) {x : C'} {t : ℝ}
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x t r) :
    B.ρ σ w ∈ sectionsOfGrowthLe B ((B.v σ)⁻¹ * actC σ x) t r := by
  have hv1 := v_norm B hp hSB σ
  have hv : B.v σ ≠ 0 := by rw [← norm_ne_zero_iff, hv1]; exact one_ne_zero
  refine ⟨B.ρ_mem r hrad σ w hw.1, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hw.2 s hs
  obtain ⟨Kρ, hKρ⟩ := B.ρ_bdd r hrad σ
  refine ⟨max Kρ 0 * K, fun k => ?_⟩
  have hmem := shift_iter_mem B hrad x k hw.1
  have heq := sectionActionHom_shift_iter B hS hrad σ hv x k hw.1
  have hn : vectorGaussNorm r ((shiftedConnection B ((B.v σ)⁻¹ * actC σ x))^[k] (B.ρ σ w)) =
      vectorGaussNorm r (B.ρ σ ((shiftedConnection B x)^[k] w)) := by
    rw [heq, vectorGaussNorm_C_smul_eq_norm_mul, norm_pow, hv1, one_pow, one_mul]
  rw [hn]
  have h0 := vectorGaussNorm_nonneg₄ r ((shiftedConnection B x)^[k] w)
  calc vectorGaussNorm r (B.ρ σ ((shiftedConnection B x)^[k] w))
      ≤ Kρ * vectorGaussNorm r ((shiftedConnection B x)^[k] w) := hKρ _ hmem
    _ ≤ max Kρ 0 * vectorGaussNorm r ((shiftedConnection B x)^[k] w) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max Kρ 0 * (K * s ^ k) := mul_le_mul_of_nonneg_left (hK k) (le_max_right _ _)
    _ = max Kρ 0 * K * s ^ k := by ring

theorem exists_open_subgroup_stable_sectionsOfGrowthLe [IsTopologicalGroup G] (hp : 1 < p) (hS : isPolydiscActionSetting p actC act d)
    (hSB : isAdmissibleBundleFactor B) (X : Finset C') {t : ℝ} (ht : 0 < t) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ σ ∈ H, ∀ x ∈ X, ∀ r ∈ admissibleNormRadii C' p,
      ∀ w ∈ sectionsOfGrowthLe B x t r, B.ρ σ w ∈ sectionsOfGrowthLe B x t r := by
  classical
  let H : Subgroup G :=
    { carrier := {σ | ∀ x ∈ X, ∀ r ∈ admissibleNormRadii C' p, ∀ w ∈ sectionsOfGrowthLe B x t r,
        B.ρ σ w ∈ sectionsOfGrowthLe B x t r ∧ B.ρ σ⁻¹ w ∈ sectionsOfGrowthLe B x t r}
      one_mem' := by
        intro x _ r hrad w hw
        rw [inv_one, B.ρ_one r hrad w hw.1]
        exact ⟨hw, hw⟩
      mul_mem' := by
        intro σ τ hσ hτ x hx r hrad w hw
        refine ⟨?_, ?_⟩
        · rw [B.ρ_mul r hrad σ τ w hw.1]
          exact (hσ x hx r hrad _ (hτ x hx r hrad w hw).1).1
        · rw [mul_inv_rev, B.ρ_mul r hrad τ⁻¹ σ⁻¹ w hw.1]
          exact (hτ x hx r hrad _ (hσ x hx r hrad w hw).2).2
      inv_mem' := by
        intro σ hσ x hx r hrad w hw
        rw [inv_inv]
        exact ⟨(hσ x hx r hrad w hw).2, (hσ x hx r hrad w hw).1⟩ }
  refine ⟨H, ?_, fun σ hσ x hx r hrad w hw => (hσ x hx r hrad w hw).1⟩
  have hv0 : ∀ σ, B.v σ ≠ 0 := fun σ => by
    rw [← norm_ne_zero_iff, v_norm B hp hSB σ]; exact one_ne_zero
  have hpos : 0 < p := by omega
  have hf : ∀ x : C', Continuous fun σ : G => (B.v σ)⁻¹ * actC σ x - x := fun x =>
    ((hSB.1.inv₀ hv0).mul (hS.2.1 x)).sub continuous_const
  have hf1 : ∀ x : C', (B.v 1)⁻¹ * actC 1 x - x = 0 := fun x => by
    rw [hSB.2.1, inv_one, one_mul, map_one]
    exact sub_self x
  have hnear : ∀ x : C', ∀ᶠ σ in 𝓝 (1 : G), ‖(B.v σ)⁻¹ * actC σ x - x‖ ≤ t ∧
      ‖(B.v σ⁻¹)⁻¹ * actC σ⁻¹ x - x‖ ≤ t := by
    intro x
    have h1 : Tendsto (fun σ : G => (B.v σ)⁻¹ * actC σ x - x) (𝓝 1) (𝓝 0) := by
      have := (hf x).tendsto 1
      rwa [hf1 x] at this
    have h2 : Tendsto (fun σ : G => (B.v σ⁻¹)⁻¹ * actC σ⁻¹ x - x) (𝓝 1) (𝓝 0) := by
      have := ((hf x).comp continuous_inv).tendsto 1
      simp only [Function.comp_def, inv_one] at this
      rwa [hf1 x] at this
    filter_upwards [h1.eventually (Metric.closedBall_mem_nhds 0 ht),
      h2.eventually (Metric.closedBall_mem_nhds 0 ht)] with σ hσ1 hσ2
    exact ⟨mem_closedBall_zero_iff.mp hσ1, mem_closedBall_zero_iff.mp hσ2⟩
  have hall : ∀ᶠ σ in 𝓝 (1 : G), ∀ x ∈ X, ‖(B.v σ)⁻¹ * actC σ x - x‖ ≤ t ∧
      ‖(B.v σ⁻¹)⁻¹ * actC σ⁻¹ x - x‖ ≤ t :=
    (Filter.eventually_all_finset X).2 fun x _ => hnear x
  refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
  filter_upwards [hall] with σ hσ
  intro x hx r hrad w hw
  have hd : derivationBoundAtRadius d r := derivationBoundAtRadius_of_star hS hrad
  exact ⟨sectionsOfGrowthLe_shift B hpos hrad hd ht.le (hσ x hx).1
      (sectionActionHom_growth B hp hS hSB σ hrad hw),
    sectionsOfGrowthLe_shift B hpos hrad hd ht.le (hσ x hx).2
      (sectionActionHom_growth B hp hS hSB σ⁻¹ hrad hw)⟩

end rho

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
