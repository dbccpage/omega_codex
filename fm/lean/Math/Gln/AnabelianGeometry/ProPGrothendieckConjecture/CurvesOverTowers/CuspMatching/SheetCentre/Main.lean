import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.SheetCentre.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
variable {Y : ClosedProPSurfaceGroup p} {A : HyperbolicCurves.Cu X Y.Q} {D D₂ : CurveWithCusps X} {b : X.Ω} {V : X.ValuationRings} {ρ : Qb p}
theorem exists_classes_spanning_cocycles (lv : LevelsRanksParameters) (c : IsProPGroupOfCompletion A D) (l : D.IsCoveringWithSameCusps D₂) (K : OpenSubgroup Y.Q) (j : ∀ s, s ∈ D₂.J ↔ s ∈ A.LayerAutomorphismSet K.toSubgroup) :
    ∃ (h : ℕ) (x : Ix h → Y.Q) (e : Ix h → X.Au → ℤ_[p]), (∀ i, (∃ f, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 f ∧ ∀ s ∈ D₂.J, f (A.π s) = zC p (e i s)) ∧ D₂.IsPadicClass p (e i) ∧ ∀ s, A.π s = 1 → e i s = 0) ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c → ∀ s ∈ D₂.J, c (A.π s) = ∑ i, c (x i) * zC p (e i s) := by
  classical
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y K).1 K.isOpen
  obtain ⟨-, s2, s3, s4⟩ := (systemsCocyclesSecondHomology_holds p Y K).2 h x sx
  choose! n hn using s4
  have zi : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have d : ∀ i, ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 l ∧ ∀ u ∈ K, l u = zC p (n u i) := fun i => by
    obtain ⟨ψ, l, a, b, e⟩ := (s2 1 0 (by simp) (Pi.single i 1)).1 (by simp [sy])
    have z := d1_mono le_rfl a (s3 1 0 ψ l (cocycle_one_zero _) a b.symm).1
    exact ⟨l, z, fun u m => by simp [hn u m l z, show ∀ k, l (x k) = _ from congrFun e, Pi.single_apply]⟩
  refine ⟨h, x, fun i => Set.indicator D₂.J fun s => n (A.π s) i, fun i => ?_, fun c z s m => by simp [hn _ ((j s).1 m).2 c z, m, mul_comm]⟩
  obtain ⟨f, z, e⟩ := d i
  refine ⟨⟨f, z, fun s m => by simp [m, e _ ((j s).1 m).2]⟩, ⟨fun s a s' b => zi ?_, fun s a => Set.indicator_of_notMem a _, fun W w => ?_⟩, fun s o => Set.indicator_apply_eq_zero.2 fun _ => zi (by rw [o, ← e 1 (one_mem _), twistedCocycle_one_eq_zero z, map_zero])⟩
  · have a' := (j s).1 a
    have b' := (j s').1 b
    beta_reduce
    rw [Set.indicator_of_mem (mul_mem a b), Set.indicator_of_mem a, Set.indicator_of_mem b, map_add, A.mp.mul _ a'.1 _ b'.1, ← e _ (mul_mem a'.2 b'.2), ← e _ a'.2, ← e _ b'.2, (z.2.2.2 _ a'.2 _ b'.2).2]; simp
  obtain ⟨ε, e0, e1⟩ := Metric.mem_nhds_iff.1 w
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (z.2.1.isOpen_inter_preimage K.isOpen (Metric.isOpen_ball (x := 0) (ε := ε))) ⟨one_mem _, by simpa [twistedCocycle_one_eq_zero z] using e0⟩
  obtain ⟨H, o, r⟩ := go_op c N.toOpenSubgroup
  have le : H ≤ D₂.J := fun s m => (j s).2 ⟨((r s).1 m).1, (hN ((r s).1 m).2).1⟩
  refine ⟨H, (((lv p X Y.odd D).2.1 D₂ l).2.2.2.2 H).2 ⟨o, le⟩, fun s m => e1 ?_⟩
  have := hN ((r s).1 m).2
  simpa [le m, e _ this.1, norm_zC₂] using this.2
theorem tendsto_form_sum_values (lv : LevelsRanksParameters) (br : LocalExpansionComparison) (c : IsProPGroupOfCompletion A D) (l : D.IsCoveringWithSameCusps D₂) (K : OpenSubgroup Y.Q) (j : ∀ s, s ∈ D₂.J ↔ s ∈ A.LayerAutomorphismSet K.toSubgroup) (b0 : 0 ∈ A.B) (al : D₂.AllClassesExpandOnSheet A.t V ρ b) {f} (z : NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 f) :
    ∃ (k : ℕ) (e : Fin k → X.Au → ℤ_[p]) (a w : Fin k → ℂ_[p]), (∀ s ∈ D₂.J, f (A.π s) = ∑ i, w i * zC p (e i s)) ∧ (∀ i, D₂.HasValueAtPlace₅ A.t V (e i) (a i)) ∧ Tendsto (A.bz 1 f) (nbF A.t b V ρ A.B) (𝓝 (∑ i, w i * a i)) := by
  have hp := Y.odd
  obtain ⟨h, x, e, e1, e2⟩ := exists_classes_spanning_cocycles lv c l K j
  have gm := (go_geo D₂).2
  have : ∀ i, ∃ g a, NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 g ∧ (∀ s ∈ D₂.J, g (A.π s) = zC p (e i s)) ∧ D₂.HasValueAtPlace₅ A.t V (e i) a ∧ Tendsto (A.bz 1 g) (nbF A.t b V ρ A.B) (𝓝 a) := fun i => by
    obtain ⟨⟨g, g1, g2⟩, g3, g4⟩ := e1 i
    obtain ⟨r, φ, lo⟩ := al.2 _ g3
    obtain rfl := (l1_z X.ep lo.2).1.2 fun s m o => g4 s (by_contra fun n => c.2.1 V ⟨al.1.2.2.2.1.2.1.1.1, s, ((j s).1 m).1, o, n⟩)
    refine ⟨g, φ 1, g1, g2, ⟨ρ, b, φ, lo, rfl⟩, ?_⟩
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := (show co_sub A.mp K.toSubgroup = D₂.J from Subgroup.ext fun s => (j s).symm) ▸ affine_matrix_cocycle_comp_openSubgroup A.mp K g1
    have q : ∀ s ∈ D₂.J, !![1, zC p (e i s); 0, 1] = !![((1 : Y.Q → ℂ_[p]) ∘ A.π) s, (g ∘ A.π) s; 0, 1] := fun s m => by rw [← g2 s m]; rfl
    have := br p X hp D₂ A.t 0 V ρ b (e i) 0 φ A.B (by simpa using lo) ⟨r1, r2, r3, (q 1 (one_mem _)).trans r4, fun s m s' m' => by
      beta_reduce; rw [q _ m, q _ m', q _ (mul_mem m m')]; exact r5 s m s' m', fun ε o => (r6 ε o).imp fun S u => ⟨u.1, fun s m => ⟨(u.2 s m).1, by beta_reduce; rw [q _ (u.2 s m).1]; exact (u.2 s m).2⟩⟩,
      fun W w s m o => ⟨(r7 W w s m o).1, (q _ (r7 W w s m o).1).trans (r7 W w s m o).2⟩⟩
    simp only [map_zero, sub_zero, zero_add] at this
    have r0 := norm_pos_iff.2 al.1.2.2.2.1.1
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun W : A.P => ‖X.ev W A.t‖ / ‖ρ‖ ^ 2) ((eventually_mem_sheet_of_eventually_nhds_zero (eventually_norm_lt_norm_of_ne_zero ρ)).mono fun W ⟨w, o⟩ => ?_)
      (by simpa using ((tendsto_comap.mono_left inf_le_left : Tendsto _ (nbF A.t b V ρ A.B) _).norm.div_const (‖ρ‖ ^ 2))))
    have z0 := norm_pos_iff.2 fun o : X.ev W A.t = 0 => W.2.2.2 (o ▸ b0)
    have u := norm_series_sub_linear_term_le r0 lo.1 (z := X.ev W A.t) (by simpa using o al.1.2.2.2.1.1)
    rw [← (this W w W.2.2.2).1, mul_comm (φ 1), ← mul_sub, norm_mul, PadicComplex.norm_extends, div_pow, sq ‖X.ev W A.t‖, mul_div_assoc, mul_le_mul_iff_right₀ z0] at u
    exact (congrArg (‖· - _‖) (cr_congr_germ (gm_mono_germ gm fun s m => ⟨rfl, g2 s m⟩))).trans_le u
  choose g a g1 g2 g3 g4 using this
  let ε := (Fintype.equivFin (Ix h)).symm
  refine ⟨_, e ∘ ε, a ∘ ε, (f ∘ x) ∘ ε, fun s m => (e2 f z s m).trans (ε.sum_comp _).symm, fun i => g3 _, ?_⟩
  rw [show ∑ i, ((f ∘ x) ∘ ε) i * (a ∘ ε) i = _ from ε.sum_comp fun i => f (x i) * a i]
  refine (tendsto_finsetSum _ fun i _ => (g4 i).const_mul _).congr fun W => ?_
  have := congrFun (cocycle_sum_smul_and_form_sum (A := A) hp K Finset.univ (f ∘ x) g1).2 W
  rw [Finset.sum_apply] at this
  exact this.symm.trans (cr_congr_germ (gm_mono_germ gm fun s m => ⟨rfl, by simp [e2 f z s m, g2 _ s m]⟩))
theorem geom_sum_eq_ite_of_pow_eq_one {K : Type} [Field K] [DecidableEq K] {x : K} {M : ℕ} (h : x ^ M = 1) : ∑ j ∈ Finset.range M, x ^ j = (if x = 1 then M else 0 : ℕ) := by
  split_ifs with o
  · simp [o]
  · simpa [h, sub_eq_zero, o] using geom_sum_mul x M
end
theorem sheetCentre_of : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetWeierstrassFactorization ∧ L1 ∧ L2 → LocalExpansionComparison → PointValueNonzeroOnFaithfulPart := by
  classical
  intro ⟨lv, _, sw, l1, _⟩ br p hp Y S O h x sy ch X A₀ tg nc D D₂ ζ t V ρ₀ b₀ aj le tr ⟨u, uO, u1⟩ j sh
  have p2 := Y.odd
  obtain ⟨B, b0, mp⟩ := exists_coordinate_of_transcendental p2 A₀ nc aj sh.1 sh.2.1
  let A : HyperbolicCurves.Cu X Y.Q := ⟨t, B, _, _, mp⟩
  have c : IsProPGroupOfCompletion A D := ⟨tg, nc, aj⟩
  have : O.Normal := ⟨fun u m q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 m⟩
  obtain ⟨K, hK⟩ := go_ker sy.1 tr
  obtain ⟨M, hM⟩ := tr
  obtain ⟨ζ, z, z0⟩ := ζ
  dsimp only at *
  replace j : ∀ s, s ∈ D₂.J ↔ s ∈ A.LayerAutomorphismSet K.toSubgroup := fun s => (j s).trans (and_assoc.trans (and_congr_right' (hK _).symm))
  have v := sh.2.2.2.1.2.1.1
  obtain ⟨ρ₁, b, s2⟩ := go_sh sw p2 sh le fun s m o => (j s).2 ⟨aj.ge m, (show A.π s = 1 from by_contra fun n => nc V ⟨v.1, s, aj.ge m, o, n⟩) ▸ one_mem _⟩
  have al := (l1 p X p2 D₂ t V ρ₁ b s2).1
  generalize p ^ 2 * ρ₁ = ρ at al
  let χ : O →* ℂ_[p] := ⟨⟨fun u => ζ u, z.2.2.1⟩, fun a b => (z.2.2.2 a a.2 b b.2).1⟩
  have su := (galoisActionAndLayers_holds p X p2 _ A tg).1
  by_contra! no
  obtain ⟨N, hN⟩ := d1_ker ⟨O, sy.1⟩ z hM
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨ι, _, ⟨i₀⟩, q, σ, hq, -, hσ⟩ := exists_transversal_perm_action O N.toSubgroup inferInstance
  choose s sJ sq using fun i => su (q i)
  obtain rfl : q = fun i => A.π (s i) := funext fun i => (sq i).symm
  have NK : N.toSubgroup ≤ K.toSubgroup := fun u m => (hK u).2 (hN u m)
  have va : ∀ g ∈ A.LayerAutomorphismSet O, ζ (A.π g) ^ p = 1 → ∀ G, A.Lw K.toSubgroup G → V.valuation G < 1 → V.valuation (g G) < 1 := fun g ⟨gJ, gO⟩ gp G lw l => by
    obtain ⟨-, n', -, l', H, -, w1, -, w3, -⟩ := weightsZeroAndOne_holds p X p2 _ A tg N
    have gH := fun j => (w1 (H j)).2 (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((w1 G).1 ⟨fun γ m => lw.1 γ ⟨m.1, NK m.2⟩, lw.2⟩)
    obtain ⟨s3, s4⟩ := cocycle_sum_smul_and_form_sum (A := A) p2 N.toOpenSubgroup Finset.univ (fun k => r k) fun i => (w3 i).1.1
    have k1 : ∀ W, A.bz 1 (∑ k, (r k : ℂ_[p]) • l' k) W = X.ev W G := fun W => by
      simp only [Algebra.smul_def, ← c_eq_algebraMap₂] at hr
      rw [s4, ← hr, eval_sum_const_mul W.2.1 _ fun j => (gH j).2.1 W]
      simp only [(w3 _).2, PadicComplex.coe_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have T : ∀ k : ℕ, Tendsto (fun W : A.P => (1 - (ζ (A.π g))⁻¹ ^ k) * ∑ i, ζ (A.π (s i)) ^ k * X.ev W (s i G)) (nbF t b V ρ B) (𝓝 0) := fun k => by
      by_cases o : p ∣ k
      · obtain ⟨k, rfl⟩ := o
        simpa [pow_mul, gp] using tendsto_const_nhds
      obtain ⟨f, zc, hc⟩ := exists_cocycle_twisted_transfer N (ψ := ζ ^ k) ⟨z.1.pow k, z.2.1, by simp [z.2.2.1], fun a m a' m' => ⟨by simp [(z.2.2.2 a m a' m').1, mul_pow], by simp⟩⟩ (fun u m => ⟨(hN u m).1, by simp [(hN u m).2]⟩) hq hσ s3
      obtain ⟨n, e, a, w, f1, f2, f3⟩ := tendsto_form_sum_values lv br c le K j b0 al (d1_mono (ψ' := 1) (fun u m => ((hK u).1 m).1) zc fun u m => by simp [((hK u).1 m).2])
      rw [no k n e a w f o zc f1 f2] at f3
      simpa only [bz_eq_sum_of_eq_sum_conj p2 N sJ _ s3 hc, k1, eval_translate_place _ _ lw.2, mul_zero, Pi.pow_apply] using f3.const_mul (1 - (ζ (A.π g))⁻¹ ^ k)
    have fx : ∀ γ ∈ A.LayerAutomorphismSet O, ζ (A.π γ) * (ζ (A.π g))⁻¹ = 1 → γ G = g G := fun γ m o => g.symm_apply_eq.1 (lw.1 (g⁻¹ * γ) ⟨mul_mem (inv_mem gJ) m.1, by
      rw [A.mp.mul _ (inv_mem gJ) _ m.1, co_inv A.mp gJ]
      exact (hK _).2 ⟨mul_mem (inv_mem gO) m.2, (map_mul χ ⟨_, gO⟩⁻¹ ⟨_, m.2⟩).trans (by rw [map_inv, mul_comm]; exact o)⟩⟩)
    have g0 : ζ (A.π g) ≠ 0 := fun o => by simp [o, hp.out.ne_zero] at gp
    obtain ⟨α, hα⟩ : ∃ α : ℕ, α = ∑ i, if ζ (A.π (s i)) = 1 then p ^ M else 0 := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = ∑ i, if ζ (A.π (s i)) * (ζ (A.π g))⁻¹ = 1 then p ^ M else 0 := ⟨_, rfl⟩
    have β0 : (β : Qb p) ≠ 0 := Nat.cast_ne_zero.2 fun o => by
      have m := (hσ _ (mul_mem gO (inv_mem (hq i₀))) i₀ _).1 rfl
      generalize σ _ i₀ = i at m
      rw [mul_assoc, inv_mul_cancel_right] at m
      have := (map_mul χ ⟨_, hq i⟩⁻¹ ⟨_, gO⟩).symm.trans (hN _ m).2
      rw [map_inv, ← inv_eq_one, mul_inv, inv_inv] at this
      exact pow_ne_zero M hp.out.ne_zero ((if_pos this).symm.trans (Finset.sum_eq_zero_iff.1 (hβ ▸ o) i (Finset.mem_univ _)))
    have key : V.valuation (X.c α * G - X.c β * g G) < 1 := by
      by_cases y0 : X.c α * G - X.c β * g G = 0
      · rw [y0, map_zero]
        exact zero_lt_one
      obtain ⟨n, n1, n2⟩ := exists_valuation_eq_zpow_pos_of_tendsto_zero sw p2 al.1 mp.rc.2.1 b0 (fun γ m => by
        have m := (j γ).1 m
        have m' := (hK _).1 m.2
        rw [map_sub, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast, lw.1 γ m, ← AlgEquiv.mul_apply, fx _ ⟨mul_mem m.1 gJ, A.mp.mul _ m.1 _ gJ ▸ mul_mem m'.1 gO⟩ (by
          rw [A.mp.mul _ m.1 _ gJ, (z.2.2.2 _ m'.1 _ gO).1, m'.2, one_mul, mul_inv_cancel₀ g0])]) y0
      rw [n1]
      refine zpow_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 fun o => sh.1 (o ▸ isAlgebraic_zero))) ((ev_eq_zero_iff_valuation_lt_one v.1 v.2.1).1 sh.2.2.1) (n2 ?_)
      have := (tendsto_finsetSum (Finset.range (p ^ M)) fun k _ => T k).norm
      rw [Finset.sum_const_zero, norm_zero] at this
      refine this.congr fun W => ?_
      have m := lw.2.1 W
      have m' := (simplePolesAtCusps_apply gJ lw.2).1 W
      rw [place_ev_sub W.2.1 (mul_mem (c_mem_valuationSubring W.2.1 _) m) (mul_mem (c_mem_valuationSubring W.2.1 _) m'), place_ev_c_mul W.2.1 _ m, place_ev_c_mul W.2.1 _ m', ← PadicComplex.norm_extends, hα, hβ]
      simp only [PadicComplex.coe_eq, map_sub, map_mul, map_natCast, Nat.cast_sum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      simp only [← mul_assoc, sub_mul, one_mul, ← mul_pow, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (ζ (A.π g))⁻¹]
      rw [geom_sum_eq_ite_of_pow_eq_one (hM _ (hq i)), geom_sum_eq_ite_of_pow_eq_one (by rw [mul_pow, inv_pow, hM _ (hq i), hM _ gO, inv_one, one_mul])]
      congr 1 <;> split_ifs with o
      · rw [lw.1 _ ⟨sJ i, (hK _).2 ⟨hq i, o⟩⟩]
      · simp
      · rw [fx _ ⟨sJ i, hq i⟩ o]
      · simp
    have := V.valuation.map_sub_lt ((map_mul ..).trans_lt (mul_lt_one_of_lt_of_le l ((V.valuation_le_one_iff _).2 (c_mem_valuationSubring v.1 α)))) key
    rwa [mul_comm G, sub_sub_cancel, map_mul, valuation_c_eq_one v.1 β0, one_mul] at this
  have ex : ∃ k, ζ u ^ p ^ k = 1 := ⟨M, hM u uO⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun o => u1 (by simpa [o] using Nat.find_spec ex) : Nat.find ex ≠ 0)
  obtain ⟨g, gJ, hg⟩ := su (u ^ p ^ k)
  have gO : A.π g ∈ O := hg ▸ pow_mem uO _
  have e : ζ (A.π g) = ζ u ^ p ^ k := hg ▸ map_pow χ ⟨u, uO⟩ _
  have g1 : ζ (A.π g) ≠ 1 := e ▸ Nat.find_min ex (by omega)
  have gp : ζ (A.π g) ^ p = 1 := by rw [e, ← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hk, Nat.find_spec ex]
  have g2 : ζ (A.π (g * g)) = ζ (A.π g) ^ 2 := by rw [A.mp.mul _ gJ _ gJ, (z.2.2.2 _ gO _ gO).1, pow_two]
  refine false_of_valuation_lt_one_of_no_cusps (A := A) tg nc sy K (fun u m => ((hK u).1 m).1) gJ (fun m => g1 ((hK _).1 m).2) (fun m => g1 ?_) ⟨v.1, v.2.1, sh.2.2.1⟩
    (fun f m o => (exists_valuation_eq_zpow_pos_of_tendsto_zero sw p2 al.1 mp.rc.2.1 b0 (fun γ i => m γ ((j γ).1 i)) o).imp fun _ => And.left)
    fun G a l => ⟨va g ⟨gJ, gO⟩ gp G a l, va _ ⟨mul_mem gJ gJ, A.mp.mul _ gJ _ gJ ▸ mul_mem gO gO⟩ (by rw [g2, pow_right_comm, gp, one_pow]) G a l⟩
  obtain ⟨i, hi⟩ := hp.out.odd_of_ne_two p2
  rwa [show ζ (A.π g) ^ p = _ from congrArg _ hi, pow_succ, pow_mul, ← g2, ((hK _).1 m).2, one_pow, one_mul] at gp
end ProPGrothendieck.CurvesOverTowers
