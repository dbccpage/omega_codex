import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.UniversalCocycleAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.GermSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TaylorPolynomial.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Pointwise
theorem symplecticDual_apply_self {K : Type} [CommRing K] {h : ℕ} (i : Ix h) : (standardSymplecticMatrix₃ i i : K) = 0 := by
  rcases i with i | i <;> simp [standardSymplecticMatrix₃]
theorem y1_alg {K : Type} [Field K] {h : ℕ} {a w : Ix h → K} {i} (o : a i ≠ 0) (s : sy a w = 0) (H : ∀ j, (standardSymplecticMatrix₃ i j : K) = 0 → w j = 0) : w = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b : K, w = b • standardSymplecticMatrix₃ i := by
    rcases i with i | i
    · refine ⟨w (.inr i), funext fun j => ?_⟩
      by_cases e : j = .inr i
      · simp [standardSymplecticMatrix₃, e]
      · simpa [standardSymplecticMatrix₃, e] using H j (by simp [standardSymplecticMatrix₃, e])
    · refine ⟨-w (.inl i), funext fun j => ?_⟩
      by_cases e : j = .inl i
      · simp [standardSymplecticMatrix₃, e]
      · simpa [standardSymplecticMatrix₃, e] using H j (by simp [standardSymplecticMatrix₃, e])
  rw [symplecticForm_smul_right₂, symplecticForm_dualVector] at s
  rw [(mul_eq_zero.1 s).resolve_right o, zero_smul]
section
variable {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
include hp
theorem y1_ex {u : ℂ_[p]} (hu : ‖u‖ ≤ 1) : ∃ e g, HasSeriesValuesNearZero e g ∧ g 0 = u ∧ ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → exp (z * u) - 1 = z * g z := by
  have a := (rw_ex mp_holds hp hu).sub mp_holds hp (rw_C 1)
  obtain ⟨e, he⟩ : X ∣ ex u - C 1 := by rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, a.zero]; simp
  have b : HasSeriesValuesNearZero e (sv e) := ⟨a.1.elim fun M m => ⟨_, series_bounded_of_X_pow_mul (by have := rw_p1 (p := p); positivity) 1 (by rwa [pow_one, ← he])⟩, fun _ _ => rfl⟩
  refine ⟨e, _, b, ?_, fun z hz => (a.2 z hz).symm.trans (he ▸ (rw_X.mul mp_holds hp b).2 z hz)⟩
  rw [seriesValue_zero_eq_coeff_zero, ← coeff_succ_X_mul, ← he]
  simp [coeff_expSeries₂, coeff_one]
theorem y1_sq {f : ℂ_[p]⟦X⟧} {g} (H : HasSeriesValuesNearZero f g) {c : ℝ} (b : ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → ‖g z‖ ≤ ‖z‖ * (‖z‖ * c)) (c0 : 0 ≤ c) : coeff 1 f = 0 := by
  obtain ⟨⟨M, m⟩, e⟩ := H
  by_contra n
  have := norm_pos_iff.2 n
  have := rw_p1 (p := p)
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := min (p : ℝ)⁻¹ (‖coeff 1 f‖ / (c + 1))) (by positivity)
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at r1
  have := (mp_holds p f _ _ hp m).1 r (‖r‖ * (‖r‖ * c)) r1.1 (fun z hz => by
    rw [e z (hz.trans_lt r1.1)]
    exact (b z (hz.trans_lt r1.1)).trans (by gcongr)) 1
  rw [pow_one, mul_comm] at this
  nlinarith [le_of_mul_le_mul_left this r0]
theorem y1_ps {h : ℕ} {a : ℂ_[p]⟦X⟧} {α} {f b : Ix h → ℂ_[p]⟦X⟧} {φ β : ℂ_[p] → Ix h → ℂ_[p]} (ha : HasSeriesValuesNearZero a α) (hf : ∀ k, HasSeriesValuesNearZero (f k) (φ · k)) (hb : ∀ k, HasSeriesValuesNearZero (b k) (β · k))
    (a0 : α 0 ≠ 0) (f0 : φ 0 = 0) (H : ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → z ≠ 0 → α z ≠ 0 → sy (φ z) (β z) = 0) : sy (fun k => coeff 1 (f k)) (β 0) = 0 := by
  have := (rw_X.mul mp_holds hp (ha.mul mp_holds hp (hasSeriesValuesNearZero_symplecticForm mp_holds hp hf hb))).eq mp_holds hp (rw_C 0) fun z hz => by
    by_cases u : z = 0
    · simp [u]
    by_cases v : α z = 0
    · simp [v]
    simp [H z hz u v]
  rw [map_zero, mul_eq_zero, mul_eq_zero] at this
  have q := congrArg (coeff 1) ((this.resolve_left X_ne_zero).resolve_left fun o => a0 (by rw [← ha.zero, o, map_zero]))
  simpa only [sy, map_sum, map_sub, map_zero, coeff_one_mul, ← coeff_zero_eq_constantCoeff_apply, fun k => (hf k).zero, fun k => (hb k).zero, f0, Pi.zero_apply, mul_zero, add_zero] using q
theorem isExponentialOnLine_zero_and_norm_sub_one_le {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (hb : IsBoundedHom O l) {y : ℂ_[p]} (hy : ‖y‖ < (p : ℝ)⁻¹) {ψ : CharacterSpace₂ p O}
    (e : ∀ u ∈ O, ψ.1 u = exp (y * l u)) : IsExponentialOnLine l 0 y ψ ∧ ∀ u ∈ O, ‖ψ.1 u - 1‖ ≤ ‖y‖ := by
  have m : ∀ u ∈ O, ‖y * l u‖ ≤ ‖y‖ := fun u hu => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb.2 u hu)
  refine ⟨⟨by simpa using hy.le.trans (inv_le_one_of_one_le₀ rw_p1.le), fun u hu => ?_⟩, fun u hu => ?_⟩
  · rw [e u hu, ← zpow_natCast, ← exp_mul_intCast_eq_zpow ex_holds₂ hp ((m u hu).trans hy.le)]
    congr 1
    push_cast
    ring
  · have := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ 0 ((m u hu).trans hy.le) (by simp)).2.1
    rw [exp_zero, sub_zero] at this
    rw [e u hu, this]
    exact m u hu
end
section
variable (qe : CharacterDiscOfFreeGroup) {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O)
include hx in
theorem norm_cocycle_sub_hom_le {ψ c m : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O 1 m) (e : c ∘ x = m ∘ x) {a b : ℝ} (H : ∀ u ∈ O, ‖ψ u - 1‖ ≤ a ∧ ‖c u‖ ≤ b) {u} (hu : u ∈ O) :
    ‖c u - m u‖ ≤ a * b := by
  have k : ∀ u ∈ O, ∀ v ∈ O, ‖(ψ u - 1) * c v‖ ≤ a * b := fun u hu v hv => by
    rw [norm_mul]
    exact mul_le_mul (H u hu).1 (H v hv).2 (norm_nonneg _) ((norm_nonneg _).trans (H u hu).1)
  have k0 : 0 ≤ a * b := (norm_nonneg _).trans (k u hu u hu)
  have ad : ∀ {s t : ℂ_[p]}, ‖s‖ ≤ a * b → ‖t‖ ≤ a * b → ‖s + t‖ ≤ a * b := fun s t => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s t)
  obtain ⟨o, y, ey, s⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  refine (dense_closure_of_isProPSurfaceGroup y (exists_index_eq_prime_pow_of_isOpen Y O o) s).induction (P := fun w : O => ‖c w - m w‖ ≤ a * b) (fun w hw => ?_)
    (isClosed_le (z.2.1.sub z'.2.1).domRestrict.norm continuous_const) ⟨u, hu⟩
  induction hw using Subgroup.closure_induction with
  | mem _ n => obtain ⟨i, rfl⟩ := n; rw [← ey, show c (x i) = m (x i) from congrFun e i]; simpa using k0
  | one => simpa [twistedCocycle_one_eq_zero z, twistedCocycle_one_eq_zero z'] using k0
  | mul s t _ _ i j =>
    convert ad (ad i j) (k s s.2 t t.2) using 2
    rw [Subgroup.coe_mul, (z.2.2.2 s s.2 t t.2).2, (z'.2.2.2 s s.2 t t.2).2, Pi.one_apply]; ring
  | inv s _ i =>
    refine le_of_eq_of_le ((norm_neg _).symm.trans (congrArg _ ?_)) (ad i (k _ s⁻¹.2 s s.2))
    rw [Subgroup.coe_inv, (cocycle_inv₂ z s.2).2, (cocycle_inv₂ z' s.2).2, Pi.one_apply]; ring
include hx in
theorem y1_eta {y} (hy : y ∈ O) : ∃ η, ∀ m : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → m y = sy η (m ∘ x) := by
  obtain ⟨n, q⟩ := ((systemsCocyclesSecondHomology_holds p Y O).2 h x hx).2.2.2 y hy
  exact ⟨_, fun m z => (q m z).trans (symplecticForm_linearMap_dualVector (dotProductBilin ℂ_[p] ℂ_[p] fun i => zC p (n i)) (m ∘ x)).symm⟩
include qe S hx ch
theorem symplectic_cocycle_eq_sub_one_mul {ψ c : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (i) {u} (hu : u ∈ O) : sy (fun k => kc O x i ψ k u) (c ∘ x) = (ψ (x i) - 1) * c u := by
  choose! C a d _ using fun w => ((qe p Y S O h x hx ch).2.2 ψ w (twistedCocycle_zero z)).2
  obtain ⟨Z, hZ⟩ := rw_ext (ψ ∘ x - 1) (fun w => C w u) fun k v w hv hw => by
    have hs : sy (ψ ∘ x - 1) (k • v + w) = 0 := by rw [symplecticForm_add_right₂, symplecticForm_smul_right₂, hv, hw]; simp
    exact twisted_cocycle_eqOn_of_comp_eq hx (a _ hs) (twistedCocycle_smul_add (a v hv) (a w hw) k) (by rw [d _ hs]; ext i; simp [← congrFun (d v hv) i, ← congrFun (d w hw) i]) hu
  have k : ∀ c', NodalCurveWithGroup.IsCharacterCocyclePair O ψ c' → c' u = sy Z (c' ∘ x) ∧ sy (ψ ∘ x - 1) (c' ∘ x) = 0 := fun c' z => by
    have hs : sy (ψ ∘ x - 1) (c' ∘ x) = 0 := by
      obtain ⟨o, y, e, s⟩ := id hx
      obtain ⟨F, hF⟩ := exists_affineHom_of_zc z
      rw [← rel_c_eq_sy (F ∘ y) _ _ (fun i => by simp [hF, e]) (fun i => by simp [hF, e])]
      exact (congrArg kzG.c (map_surface_relator₃ F (y ∘ .inl) (y ∘ .inr)).symm).trans (by rw [s.2.1, (hF 1).2]; exact twistedCocycle_one_eq_zero z)
    exact ⟨by rw [← hZ _ hs, twisted_cocycle_eqOn_of_comp_eq hx z (a _ hs) (d _ hs).symm hu], hs⟩
  have q := kc_cocycle_and_comp_eq_kv qe S hx ch (twistedCocycle_zero z) i
  have := symplecticForm_row 1 (ψ ∘ x - 1) Z (c ∘ x) i
  simp only [one_mul, (k c z).2, mul_zero, sub_zero] at this
  simp only [fun d => (k _ (q d).1).1, fun d => (q d).2, symplecticForm_koszulVector, this, (k c z).1]; rfl
theorem y1_one {l : Y.Q → ℂ_[p]} (hb : IsBoundedHom O l) {ξ : ℂ_[p] → CharacterSpace₂ p O} (e : ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, (ξ z).1 u = exp (z * l u)) {y} (hy : y ∈ O) {η}
    (hη : ∀ m : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O 1 m → m y = sy η (m ∘ x)) (i k) {f} (hf : HasSeriesValuesNearZero f fun z => kc O x i (ξ z).1 k y) : coeff 1 f = l (x i) * η k - l (x k) * η i := by
  have r := fun j k => ((rw_ex mp_holds Y.odd (hb.2 _ (generator_mem_subgroup₄ hx j))).sub mp_holds Y.odd (rw_C 1)).mul mp_holds Y.odd (rw_C (η k))
  have := y1_sq Y.odd (hf.sub mp_holds Y.odd ((r i k).sub mp_holds Y.odd (r k i))) (c := ‖(standardSymplecticMatrix₃ k : Ix h → ℂ_[p])‖ + ‖(standardSymplecticMatrix₃ i : Ix h → ℂ_[p])‖) (fun z hz => ?_) (by positivity)
  · simpa [coeff_expSeries₂, coeff_one, sub_eq_zero] using this
  have o := (isExponentialOnLine_zero_and_norm_sub_one_le Y.odd hb hz (e z hz)).2
  have q := kc_cocycle_and_comp_eq_kv qe S hx ch (ξ z).2.1 i k
  obtain ⟨c, a, b, d⟩ := ((qe p Y S O h x hx ch).2.2 _ (kv i k ((ξ z).1 ∘ x - 1)) (ξ z).2.1).2 (by rw [symplecticForm_koszulVector]; ring)
  have m := Zc_hm_and_hm_comp₂ hx (kv i k ((ξ z).1 ∘ x - 1))
  have := norm_cocycle_sub_hom_le hx a m.1 (b.trans m.2.symm) (b := ‖z‖ * (‖(standardSymplecticMatrix₃ k : Ix h → ℂ_[p])‖ + ‖(standardSymplecticMatrix₃ i : Ix h → ℂ_[p])‖)) (fun u hu => ⟨o u hu, (d u hu).trans ((norm_sub_le _ _).trans (by
    rw [norm_smul, norm_smul]
    exact (add_le_add (mul_le_mul_of_nonneg_right (o _ (generator_mem_subgroup₄ hx i)) (norm_nonneg _)) (mul_le_mul_of_nonneg_right (o _ (generator_mem_subgroup₄ hx k)) (norm_nonneg _))).trans_eq (mul_add _ _ _).symm))⟩) hy
  rw [hη _ m.1, m.2, symplecticForm_koszulVector, ← twisted_cocycle_eqOn_of_comp_eq hx q.1 a (q.2.trans b.symm) hy] at this
  simp only [← e z hz _ (generator_mem_subgroup₄ hx _)]
  exact this
end
end ProPGrothendieck.HyperbolicCurves
