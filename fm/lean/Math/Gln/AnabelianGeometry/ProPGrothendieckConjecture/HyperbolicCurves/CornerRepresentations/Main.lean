import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CornerRepresentations.CornerAlongLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise Topology
theorem rw_of (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) (ra : ProPGrothendieck.HyperbolicCurves.PullbackFamilyExists) : ProPGrothendieck.HyperbolicCurves.UnramifiedMapRows := by
  intro p _ _ X t B J Y S π mπ O h x sy' hJO V ρ b α y e ok hα h0 he hy hb
  have hp := Y.odd
  have w0 := padicSimpson_w0
  have mp := lp_MP w0
  have rg := row_fibre_sums_of_base w0 mp
  obtain ⟨hR, lk⟩ := layerRepresentationCorner_of_hypothesis co p X t B J Y S π mπ O h x sy' hJO
  replace ra := ra p X t B J Y S π mπ O h x sy' hJO
  have cz := (co p X hp t B J Y.Q π mπ O.toOpenSubgroup).2
  have h3 := ((systemsCocyclesSecondHomology_holds p Y _).2 h x sy').1
  obtain ⟨-, x, ex', h2⟩ := sy'
  obtain rfl := funext ex'
  obtain ⟨_, hm⟩ := homomorphismsWithGivenValues_of_cocycles w0 kz_holds₂ p hp; obtain ⟨_, ks⟩ := seriesCocycleProperties_of_cocyclesWithGivenValues w0 kz_holds₂ p hp; obtain ⟨_, kf⟩ := lp_KF w0 mp kz_holds₂ p hp
  replace hm := hm Y.Q _ h S O x Y.pro h2 h3; replace ks := ks Y.Q _ h S O x Y.pro h2 h3; replace kf := kf Y.Q _ h S O x Y.pro h2 h3
  clear ex'
  generalize (fun i => (x i : Y.Q)) = x at *
  have pp : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ X.PP t Bᶜ := fun W hW => ⟨hW.1.1, hW.1.2.1, (ok.2.2.2.1 _ hW.1.2.2).1⟩
  have cr := corner_entry_of_base_of_fieldNaturality w0 fieldNaturality_holds p X hp t B J _ V.2
  have r2 := fun ψ c (H : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c) => hR 2 _ (twistedCocycle_upperTriangular_rep H)
  have uq : ∀ ψ c ψ' c', NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ' c' → ψ ∘ x = ψ' ∘ x → c ∘ x = c' ∘ x → CocycleForm X t B π ψ c V = CocycleForm X t B π ψ' c' V := fun ψ c ψ' c' a b d e =>
    congrFun ((cz ψ c a).1 ψ' c' (fun s hs => (hm.2.1 _ _ _ _ a b d e _ hs).1) fun s hs => (hm.2.1 _ _ _ _ a b d e _ hs).2) V
  have same : ∀ ψ c ψ' c', NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ' c' → ψ ∘ x = ψ' ∘ x → ∀ a ∈ O.toSubgroup, ψ a = ψ' a := fun ψ c ψ' c' a b d γ hγ =>
    (hm.2.1 _ _ _ _ (twistedCocycle_character_sub_one a) (twistedCocycle_character_sub_one b) d (funext fun i => by simpa using congrFun d i) γ hγ).1
  have ex3 : ∀ u w, ‖u - 1‖ < 1 → sy (u - 1) w = 0 → ∃ ψ c : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c ∧ ψ ∘ x = u ∧ c ∘ x = w ∧ ∀ a ∈ O.toSubgroup, ‖c a‖ ≤ ‖w‖ := fun u w a b => by
    obtain ⟨ψ, c, d, e, f, k⟩ := hm.2.2.1 _ _ a b
    exact ⟨ψ, c, d, by rw [e, sub_add_cancel], f, fun a ha => (k a ha).2⟩
  have hZ : ∀ u, ∃ Z, ‖u - 1‖ < 1 → ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → ψ ∘ x = u → CocycleForm X t B π ψ c V = sy Z (c ∘ x) := fun u => by
    by_cases hu : ‖u - 1‖ < 1
    swap
    · exact ⟨0, fun k => absurd k hu⟩
    choose! ψ c a b d _ using ex3 u
    obtain ⟨Z, hZ⟩ := rw_ext (u - 1) (fun w => CocycleForm X t B π (ψ w) (c w) V) fun k v w hv hw => by
      have hs : sy (u - 1) (k • v + w) = 0 := by rw [symplecticForm_add_right₂, symplecticForm_smul_right₂, hv, hw]; simp
      have z := twistedCocycle_of_character_eq (a v hu hv) (a w hu hw) (same _ _ _ _ (a w hu hw) (a v hu hv) (by rw [b v hu hv, b w hu hw]))
      rw [uq _ _ _ _ (a _ hu hs) (twistedCocycle_smul_add (a v hu hv) z k) (by rw [b _ hu hs, b v hu hv]) (by rw [d _ hu hs, ← d v hu hv, ← d w hu hw, d v hu hv, d w hu hw]; ext i; simp [← congrFun (d v hu hv) i, ← congrFun (d w hu hw) i]),
        uq _ _ _ _ (a w hu hw) z (by rw [b v hu hv, b w hu hw]) rfl]
      exact congrFun ((cz _ _ (a v hu hv)).2.1 k _ z) V
    refine ⟨Z, fun _ ψ' c' z k => ?_⟩
    have hs := k ▸ ks.2.1 _ _ z
    rw [← hZ _ hs, uq _ _ _ _ z (a _ hu hs) (by rw [k, b _ hu hs]) (d _ hu hs).symm]
  choose Z hZ using hZ
  have sk : ∀ i j (d : Ix h → ℂ_[p]), sy d (kv i j d) = 0 := fun i j d => by rw [symplecticForm_koszulVector]; ring
  have hl := (hm.1 α).1
  have t1 : ∀ n z ψ c, IsExponentialRootPoint α n z (ψ ∘ x) → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → ∀ W : X.PP t Bᶜ,
      th X t (fun s => !![ψ (π s)]) W 0 0 = CocycleForm X t B π 1 (NodalCurveWithGroup.hm O.toSubgroup x α) W * z := fun n z ψ c ov a W => by
    obtain ⟨i, -⟩ := Function.ne_iff.1 h0
    obtain ⟨c0, k⟩ := kf α i i hα
    obtain ⟨N, hN, -, k⟩ := k n
    have z0 : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ 0 := by simpa using twistedCocycle_smul_add a a (-1)
    rw [(fieldNaturality_holds p X hp _ _ _ _ _ (hR 1 _ (twistedCocycle_character_rep a)) W W.2).2.2 _ !![z] (r2 _ _ hl) (automorphismCondition_mono (mπ.con N.toOpenSubgroup) fun s hs => by
      rw [((k _ hs).2.2.2 z ψ 0 ov z0 (by simp [kv])).1, rw_exp1])]
    rfl
  have r0 : 0 < ‖ρ‖ := norm_pos_iff.2 ok.1
  have c0 : CocycleForm X t B π 1 (NodalCurveWithGroup.hm O.toSubgroup x α) V = 0 := by
    have := hb _ ok.2.1
    rw [sub_self, norm_zero, zero_pow he.ne'] at this
    exact norm_le_zero_iff.1 (le_of_mul_le_mul_right (this.trans_eq (zero_mul _).symm) (by positivity))
  have gb : ∀ n z ψ c, IsExponentialRootPoint α n z (ψ ∘ x) → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → (∀ a ∈ O.toSubgroup, ‖c a‖ ≤ 1) → ‖ρ‖ * ‖CocycleForm X t B π ψ c V‖ ≤ p ^ 37 * p ^ ((n : ℝ) * (1 / (e + 1))) := fun n z ψ c ov a b => by
    have np : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p
    have nm : ‖(p : Qb p) ^ (n / (e + 1) + 25) * ρ‖ = (p : ℝ)⁻¹ ^ (n / (e + 1) + 25) * ‖ρ‖ := by rw [norm_mul, norm_pow, np]
    have p0 := zero_lt_one.trans (rw_p1 (p := p))
    have le : ‖(p : Qb p) ^ (n / (e + 1) + 25) * ρ‖ ≤ ‖ρ‖ := nm ▸ mul_le_of_le_one_left r0.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ rw_p1.le))
    have sh := (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ ok _ ok.2.1 _ (norm_pos_iff.1 (nm ▸ by positivity)) le
    refine mul_le_pow_mul_rpow_of_inv_pow_mul_le n e rw_p1 (nm ▸ gg_holds₂ p X hp _ _ J _ _ _ _ _ sh mπ.ft (r2 _ _ a) (fun s hs => b _ (hJO s hs)) (fun W hW => ?_) _ sh.2.1)
    have hW' : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ _ := ⟨⟨hW.1.1, hW.1.2.1, Metric.closedBall_subset_closedBall le hW.1.2.2⟩, hW.2⟩
    rw [t1 n z ψ c ov a ⟨W, pp W hW'⟩, norm_mul _ z, nm]
    exact rw_num n e rw_p1 r0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ov.1 (nm ▸ mem_closedBall_iff_norm.1 hW.1.2.2)
      ((hb ⟨W, pp W hW'⟩ hW').trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ rw_p1.le)))
  choose F φ hA hφ using fun i j => ra α i j V hα
  have lt := fun n z u => norm_sub_one_lt_one_of_liesOver (n := n) (z := z) (u := u) w0.1 hp hα
  have ov := fun m ζ hζ z hz => exponentialLinePoint_liesOver (m := m) (ζ := ζ) w0.1 hp hα hζ (z := z) hz
  have z0 : ‖(0 : ℂ_[p])‖ < (p : ℝ)⁻¹ := by simpa using zero_lt_one.trans (rw_p1 (p := p))
  have hF : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ∀ i j, HasSeriesValuesNearZero (F i j ζ) fun z => sy (Z (exponentialLinePoint α ζ z)) (kv i j (exponentialLinePoint α ζ z - 1)) := fun m ζ hζ i j => by
    refine HasSeriesValuesNearZero.congr ((rg p h α _ _ hp hα (hA i j)).2 m ζ hζ) fun z hz => ?_
    obtain ⟨ψ, c, a, b, d, -⟩ := ex3 _ _ (lt _ _ _ (ov m ζ hζ z hz)) (sk i j _)
    rw [← d, ← hZ _ (lt _ _ _ (ov m ζ hζ z hz)) ψ c a b, ← hφ i j ψ c a (by rw [b, d]), b]; rfl
  have o1 : (1 : Ix h → SeriesGrowthTranscendence.Ab) ∈ PrimePowerTorsionTuples p 0 := fun _ => one_pow _
  refine ⟨p ^ 37 / ‖ρ‖, F, rw_rows mp hp hα hF (fun i j n => ?_) (fun m ζ hζ z hz => ?_) (fun m ζ hζ v hv => ?_) (fun w => ?_) fun w a b => ?_⟩
  · refine (rg p h α _ _ hp hα (hA i j)).1 n _ fun z u o => ?_
    obtain ⟨ψ, c, a, rfl, d, k⟩ := ex3 _ _ (lt _ _ _ o) (sk i j _)
    rw [hφ i j ψ c a d, div_mul_eq_mul_div, le_div_iff₀' r0]
    exact gb n z ψ c o a fun γ hγ => (k γ hγ).trans (norm_koszulVector_le_one i j (lt _ _ _ o).le)
  · obtain ⟨ψ, c, a, b, -, -⟩ := ex3 _ _ (lt _ _ _ (ov m ζ hζ z hz)) (symplecticForm_self₃ _)
    have := hZ _ (lt _ _ _ (ov m ζ hζ z hz)) ψ _ (twistedCocycle_character_sub_one a) b
    have k := ((cr.2 _ _ _).1 (r2 _ _ a) (r2 _ _ a)).1.trans (t1 m z ψ c (b ▸ ov m ζ hζ z hz) a V)
    rw [c0, zero_mul] at k
    rw [show CocycleForm X t B π ψ (ψ - 1) V = 0 from k] at this
    rw [this, ← b]; rfl
  · induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨ψ, c, a, b, rfl, d⟩ := hw
      have b' : ψ ∘ x = exponentialLinePoint α ζ 0 := b.trans (funext fun i => by simp [exponentialLinePoint])
      exact ⟨b' ▸ ks.2.1 _ _ a, by rw [← hZ _ (lt _ _ _ (ov m ζ hζ 0 z0)) ψ c a b', d]; rfl⟩
    | zero => simp [sy]
    | add _ _ _ _ a b => simp [symplecticForm_add_right₂, a, b]
    | smul _ _ _ a => simp [symplecticForm_smul_right₂, a]
  · rw [hy w, hZ _ (lt _ _ _ (ov 0 1 o1 0 z0)) _ _ (hm.1 w).1 (funext fun i => by simp [exponentialLinePoint]), (hm.1 w).2.1]
  · obtain ⟨M, hM⟩ := rw_unif a
    obtain ⟨E, d, f⟩ := lk α V w M hα hM b
    refine ⟨E, d, fun z hz => ?_⟩
    have s0 := (hasSeriesValuesNearZero_symplecticForm mp hp (g := fun z => exponentialLinePoint α 1 z - 1) (g' := fun z i => sv (w i) z) (hasSeriesValuesNearZero_mul_exp_sub_one mp hp hα 1) a).2 z hz
    obtain ⟨ψ, c, a, b', d, -⟩ := ex3 _ _ (lt _ _ _ (ov 0 1 o1 z hz)) (s0.symm.trans (by simp [b, sv]))
    rw [← f z hz ψ c a fun i => ⟨by simpa [exponentialLinePoint] using congrFun b' i, congrFun d i⟩, hZ _ (lt _ _ _ (ov 0 1 o1 z hz)) ψ c a b', d]
end ProPGrothendieck.HyperbolicCurves
