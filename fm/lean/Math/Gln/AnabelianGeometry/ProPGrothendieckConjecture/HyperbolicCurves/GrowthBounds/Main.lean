import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.ConjugationInvariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime]
theorem pow_appr_eq_of_toZModPow_eq {ζ : ℂ_[p]} {m a : ℕ} (h : ζ ^ p ^ m = 1) {z : ℤ_[p]} (e : PadicInt.toZModPow m z = a) : ζ ^ z.appr m = ζ ^ a :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 e) h
theorem pow_appr_add₂ {ζ : ℂ_[p]} {m : ℕ} (h : ζ ^ p ^ m = 1) (z w : ℤ_[p]) : ζ ^ (z + w).appr m = ζ ^ z.appr m * ζ ^ w.appr m := by
  rw [← pow_add]
  exact pow_appr_eq_of_toZModPow_eq h (by rw [map_add, Nat.cast_add]; rfl)
theorem continuous_pow_appr {ζ : ℂ_[p]} {m : ℕ} (h : ζ ^ p ^ m = 1) : Continuous fun z : ℤ_[p] => ζ ^ z.appr m := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_)
  have : (0 : ℝ) < (p : ℝ) ^ (-m : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.closedBall_mem_nhds z this] with w hw
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hw
  exact pow_appr_eq_of_toZModPow_eq h hw
variable {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q}
theorem Zc_zero_of_character {ψ : Y.Q → ℂ_[p]} (a : ContinuousOn ψ O) (b : ψ 1 = 1) (c : ∀ u ∈ O, ∀ v ∈ O, ψ (u * v) = ψ u * ψ v) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 :=
  ⟨a, continuousOn_const, b, fun u hu v hv => ⟨c u hu v hv, by simp⟩⟩
theorem Zc_hm_and_hm_comp₂ (hs : Y.IsSurfaceSystemOf O x) (α : Ix h → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (NodalCurveWithGroup.hm O x α) ∧ NodalCurveWithGroup.hm O x α ∘ x = α := by
  obtain ⟨-, s1, s2, -⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x hs
  obtain ⟨ψ, c, z, e, f⟩ := (s1 1 0 (by simp) α).1 (by simp [sy])
  have := (s2 ψ c 1 0 z (Zc_zero_of_character continuousOn_const rfl (by simp)) e).1
  exact Classical.epsilon_spec (p := fun l => NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ l ∘ x = α) ⟨c, ⟨continuousOn_const, z.2.1, rfl, fun a ha b hb => ⟨by simp, by rw [(z.2.2.2 a ha b hb).2, this ha]⟩⟩, f⟩
theorem character_eq_prod_pow_appr (hs : Y.IsSurfaceSystemOf O x) {ψ c : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {m : ℕ} (hz : ∀ i, ψ (x i) ^ p ^ m = 1) : (∀ u ∈ O, ψ u ^ p ^ m = 1) ∧
    ∀ u ∈ O, ∀ n : Ix h → ℤ_[p], (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n i) * l (x i)) → ψ u = ∏ i, ψ (x i) ^ (n i).appr m := by
  classical
  obtain ⟨-, -, s2, s3⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x hs
  refine ⟨fun u hu => (s2 (fun u => ψ u ^ p ^ m) 0 1 0 (Zc_zero_of_character (z.1.pow _) (by simp [z.2.2.1]) fun u hu v hv => by rw [(z.2.2.2 u hu v hv).1, mul_pow])
    (Zc_zero_of_character continuousOn_const rfl (by simp)) (funext hz)).1 hu, fun u hu n hn => ?_⟩
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, w, e, -⟩ := hs; rw [e]; exact (w i).2
  have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ norm_zC₂
  let L := fun i => NodalCurveWithGroup.hm O x (Pi.single i (1 : ℂ_[p]))
  have Lx : ∀ i j, L i (x j) = (Pi.single i (1 : ℂ_[p]) : Ix h → _) j := fun i j => congrFun (Zc_hm_and_hm_comp₂ hs _).2 j
  have k : ∀ {u} {n : Ix h → ℤ_[p]}, (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n i) * l (x i)) → ∀ i, zC p (n i) = L i u := fun hn i => by
    rw [hn (L i) (Zc_hm_and_hm_comp₂ hs _).1]; simp [Lx, Pi.single_apply, -Fintype.sum_sum_type]
  choose! ν hν using s3
  have k' := fun u hu => k (hν u hu)
  have ad : ∀ u ∈ O, ∀ v ∈ O, ∀ i, ν (u * v) i = ν u i + ν v i := fun u hu v hv i => iso.injective (by
    rw [map_add, k' _ hu, k' _ hv, k' _ (mul_mem hu hv)]; simpa using ((Zc_hm_and_hm_comp₂ hs _).1.2.2.2 u hu v hv).2)
  have := (s2 ψ c (fun u => ∏ i, ψ (x i) ^ (ν u i).appr m) 0 z (Zc_zero_of_character (continuousOn_finsetProd _ fun i _ => (continuous_pow_appr (hz i)).comp_continuousOn
    (iso.isEmbedding.isInducing.continuousOn_iff.2 ((Zc_hm_and_hm_comp₂ hs _).1.2.1.congr fun u hu => k' u hu i))) (Finset.prod_eq_one fun i _ => ?_)
    fun u hu v hv => by simp only [ad u hu v hv, pow_appr_add₂ (hz _), Finset.prod_mul_distrib]) (funext fun j => ?_)).1 hu
  · rw [this]
    exact Finset.prod_congr rfl fun i _ => by rw [iso.injective ((k' u hu i).trans (k hn i).symm)]
  · have := ad 1 O.one_mem 1 O.one_mem i
    rw [mul_one, left_eq_add] at this
    rw [this, pow_appr_eq_of_toZModPow_eq (a := 0) (hz i) (by simp), pow_zero]
  · have e : ∀ i, ψ (x i) ^ (ν (x j) i).appr m = if i = j then ψ (x i) else 1 := fun i => by
      have := (k' _ (xO j) i).trans (Lx i j)
      split_ifs with c
      · subst c
        rw [Pi.single_eq_same, ← map_one (zC p)] at this
        rw [iso.injective this, pow_appr_eq_of_toZModPow_eq (a := 1) (hz i) (by simp), pow_one]
      · rw [Pi.single_eq_of_ne' c, ← map_zero (zC p)] at this
        rw [iso.injective this, pow_appr_eq_of_toZModPow_eq (a := 0) (hz i) (by simp), pow_zero]
    simp [e, -Fintype.prod_sum_type]
end
theorem exists_mem_ker_not_parallel {C : Type} [Field C] {h : ℕ} (h2 : 2 ≤ h) (φ : Module.Dual C (Ix h → C)) {y : Ix h → C} (hy : y ≠ 0) : ∃ α ∈ LinearMap.ker φ, ¬ SeriesGrowthTranscendence.AreParallel α y := by
  by_contra n
  push Not at n
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
  have le : LinearMap.ker φ ≤ Submodule.span C {y} := fun α a => Submodule.mem_span_singleton.2 ⟨α k / y k, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, n α a k i, mul_div_cancel_right₀ _ hk]⟩
  have a := Submodule.finrank_mono le
  have b := φ.finrank_range_add_finrank_ker
  have c := (LinearMap.range φ).finrank_le
  rw [finrank_span_singleton hy] at a
  simp at b c
  omega
theorem growthBound_of_formMatrix_of_orderOfZero (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) (zc : ProPGrothendieck.HyperbolicCurves.ExistsFormMatrix) (zo : ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms) (rw : ProPGrothendieck.HyperbolicCurves.UnramifiedMapRows) (va : ProPGrothendieck.HyperbolicCurves.RowVanishingOffWalls) : ProPGrothendieck.HyperbolicCurves.LayerElementsStatement := by
  intro p _ _ X t B J Y S π mp O h x hs hπ s q hq H V
  obtain ⟨-, s1, s2, s3⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).2 h x hs
  obtain ⟨d, G, A, -, lg, bm⟩ := zc p X t B J Y S π mp O h x hs hπ
  obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ Y.odd mp.rc.1
  have C := (co p X Y.odd t B J Y.Q π mp O.toOpenSubgroup).2 1
  let φ : Module.Dual ℂ_[p] (Ix h → ℂ_[p]) := (Fintype.linearCombination ℂ_[p] fun i => (X.ev V (G i) : ℂ_[p])) ∘ₗ A.mulVecLin
  have φe : ∀ α, φ α = CocycleForm X t B π 1 (NodalCurveWithGroup.hm O.toSubgroup x α) V := fun α => by rw [bm]; rfl
  have φl : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → CocycleForm X t B π 1 l V = φ (l ∘ x) := fun l z => by
    rw [φe, (C l z).1 1 _ (fun _ _ => rfl) ((s2 1 l 1 _ z (Zc_hm_and_hm_comp₂ hs _).1 rfl).2 (Zc_hm_and_hm_comp₂ hs _).2.symm)]
  obtain ⟨y, hy⟩ := exists_sy_eq_of_linear φ fun u a b => by simp
  choose n hn using fun j => s3 _ (hq j).1
  let μ : Fin s → Module.Dual ℂ_[p] (Ix h → ℂ_[p]) := fun j => Fintype.linearCombination ℂ_[p] fun i => zC p (n j i)
  have μe : ∀ j α, μ j α = ∑ i, zC p (n j i) * α i := fun j α => by simp [μ, Fintype.linearCombination_apply, mul_comm]
  have μl : ∀ j l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → l (q j) = μ j (l ∘ x) := fun j l z => by rw [μe, hn j l z]; rfl
  by_cases y0 : y = 0
  · exact .inl fun l z => by rw [φl l z, ← hy, y0]; simp [sy]
  refine .inr ?_
  by_contra N
  have ex : ∀ j, ∃ α ∈ LinearMap.ker φ, μ j α ≠ 0 := fun j => by
    by_contra k
    push Not at k
    obtain ⟨l₀, z₀, h₀⟩ := (hq j).2
    rw [μl j l₀ z₀] at h₀
    refine N ⟨j, fun l z => ?_⟩
    rw [φl l z, μl j l z]
    refine ⟨k _, fun e => ?_⟩
    have := k (φ (l₀ ∘ x) • (l ∘ x) - φ (l ∘ x) • (l₀ ∘ x)) (by simp [mul_comm])
    simpa [e, h₀] using this
  obtain ⟨α₀, a₀, np⟩ := exists_mem_ker_not_parallel hs.2.choose_spec.2.1 φ y0
  simp only [SeriesGrowthTranscendence.AreParallel, not_forall] at np
  obtain ⟨i₀, k₀, np⟩ := np
  obtain ⟨β, b, hb⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (LinearMap.ker φ)
    (fun o : Option (Fin s) => o.elim (y k₀ • LinearMap.proj i₀ - y i₀ • LinearMap.proj k₀) μ) (by
      rintro (_ | j)
      · exact ⟨α₀, a₀, by simpa [sub_eq_zero, mul_comm] using np⟩
      · exact ex j)
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (‖β‖ + 1)⁻¹) (by positivity)
  have c0' : c ≠ 0 := norm_pos_iff.1 c0
  have n1 : ‖c • β‖ ≤ 1 := by
    rw [norm_smul]
    calc _ ≤ (‖β‖ + 1)⁻¹ * (‖β‖ + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h0 := hb none
  have b0 : c • β ≠ 0 := smul_ne_zero c0' fun e => h0 (by rw [e, map_zero])
  have jb : ∀ W : X.PP t Bᶜ, jt D G (A *ᵥ (c • β)) W 0 = CocycleForm X t B π 1 (NodalCurveWithGroup.hm O.toSubgroup x (c • β)) W := fun W => by rw [bm]; rfl
  obtain ⟨ρ, e, sh, bd⟩ := zo p X Y.odd t B J Y.Q π mp d G (A *ᵥ (c • β)) D 1 hD lg V V.2 fun j hj => by
    obtain rfl : j = 0 := by omega
    rw [jb, ← φe, map_smul, b, smul_zero]
  obtain ⟨r, F, R⟩ := rw p X t B J Y S π mp O h x hs hπ V ρ e (c • β) y 1 sh n1 b0 one_pos (fun β => by rw [hy, φe]) fun W hW => by rw [← jb]; exact bd W hW
  have := va p h s (c • β) y _ _ r F n Y.odd n1 (by norm_num) R (fun j => by rw [← μe, map_smul]; exact smul_ne_zero c0' (hb (some j))) (fun m ζ hζ ne v hv => by
    obtain ⟨ψ, c, z, e, f⟩ := (s1 (algebraMap _ _ ∘ ζ) m (fun i => by rw [Function.comp, ← map_pow, hζ i, map_one]) v).1 hv
    have e' : ∀ i, ψ (x i) = algebraMap _ _ (ζ i) := congrFun e
    obtain ⟨k1, k2⟩ := character_eq_prod_pow_appr hs z (m := m) fun i => by rw [e', ← map_pow, hζ i, map_one]
    refine Submodule.subset_span ⟨ψ, c, z, e, f, H ψ c m z k1 fun j k => ne j ((algebraMap SeriesGrowthTranscendence.Ab ℂ_[p]).injective ?_)⟩
    rw [k2 _ (hq j).1 _ (hn j)] at k
    simpa [e'] using k) i₀ k₀
  refine h0 ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_right_inj' c0'] at this
  simpa [sub_eq_zero, mul_comm] using this
end ProPGrothendieck.HyperbolicCurves
