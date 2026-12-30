import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.ExponentialLogarithm

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q}
  (fr : IsOpen (O : Set Q) ∧ ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e)
include fr
theorem exists_norm_character_prime_pow_sub_one_lt {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {ε : ℝ} (h : 0 < ε) : ∃ e, ∀ u ∈ O, ‖ψ u ^ p ^ e - 1‖ < ε := by
  have o := z.1.isOpen_inter_preimage fr.1 (Metric.isOpen_ball (x := 1) (ε := ε))
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o ⟨O.one_mem, by simpa [z.2.2.1]⟩
  obtain ⟨e, he⟩ := fr.2 K.toOpenSubgroup
  refine ⟨e, fun u hu => ?_⟩
  have k : ∀ m : ℕ, ψ (u ^ m) = ψ u ^ m := fun m => by
    induction m with
    | zero => simp [z.2.2.1]
    | succ m ih => rw [pow_succ, pow_succ, (z.2.2.2 _ (pow_mem hu m) _ hu).1, ih]
  have := K.isNormal'
  have := (hK (K.toOpenSubgroup.toSubgroup.pow_index_mem u)).2
  rwa [he, Set.mem_preimage, k, mem_ball_iff_norm] at this
theorem norm_character_sub_one_lt_one_of_cocycle {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : ∀ u ∈ O, ‖ψ u - 1‖ < 1 := fun u hu => by
  obtain ⟨e, he⟩ := exists_norm_character_prime_pow_sub_one_lt fr z one_pos
  exact norm_sub_one_lt_one_of_pow_prime_pow₃ (he u hu)
theorem log_exists_isExponentialOnLine₂ (hp : p ≠ 2) (ψ : CharacterSpace₂ p O) : ∃ l m z, IsBoundedHom O l ∧ IsExponentialOnLine l m z ψ := by
  classical
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have p1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  obtain ⟨e, he⟩ := exists_norm_character_prime_pow_sub_one_lt fr ψ.2.1 (inv_pos.2 p0)
  obtain ⟨E, E'⟩ := ex_holds₂ p ℂ_[p] hp (by simp)
  choose! L L1 L2 using fun u hu => E' _ (he u hu).le
  refine ⟨L, e, ((p : ℂ_[p]) ^ e)⁻¹, ⟨⟨continuousOn_const, fun u hu => ?_, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩, fun u hu => (L1 u hu).trans p1⟩, ?_, fun u hu => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 ((ψ.2.1.1 u hu).pow (p ^ e))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [← (E _ _ (L1 v hv) (L1 u hu)).2.1, L2 v hv, L2 u hu]
    rfl
  · have := (E _ _ (L1 _ (mul_mem ha hb)) (ultrametric_norm_add_le₄ (L1 a ha) (L1 b hb))).2.1
    rw [(E _ _ (L1 a ha) (L1 b hb)).2.2 (Commute.all _ _), L2 a ha, L2 b hb, L2 _ (mul_mem ha hb), (ψ.2.1.2.2.2 a ha b hb).1, mul_pow, sub_self, norm_zero] at this
    simpa [sub_eq_zero] using this.symm
  · rw [norm_inv, norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p, inv_pow, inv_inv]
  · have q : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast p0.ne'
    rw [pow_add, pow_mul, ← L2 u hu, ← zpow_natCast, ← exp_mul_intCast_eq_zpow ex_holds₂ hp (L1 u hu)]
    congr 1
    push_cast
    field_simp
    ring
end
theorem exists_character_cocycle_with_values {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (sx : Y.IsSurfaceSystemOf O x) (d w : Ix h → ℂ_[p]) (hd : ∀ i, ‖d i - 1‖ < 1) (hs : sy (d - 1) w = 0) :
    ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ (∀ u ∉ O, ψ u = 0) ∧ ψ ∘ x = d ∧ c ∘ x = w ∧ ∀ u ∈ O, ‖c u‖ ≤ ‖w‖ := by
  classical
  obtain ⟨hO, z, hx, hz⟩ := sx
  obtain rfl : x = fun i => (z i : Y.Q) := funext hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO).isCompact
  replace hd : ‖d - 1‖ < 1 := (pi_norm_lt_iff one_pos).2 hd
  obtain ⟨-, ψ, c, h1, h2, h3, h4, h5⟩ := cocyclesWithGivenValues_holds p h O ℂ_[p] z _ w (exists_index_eq_prime_pow_of_isOpen Y O hO) hz (by simp) norm_p_padicComplex_lt_one hd hs
  have h6 : ψ 1 = 1 := by
    have h0 : ψ 1 ≠ 0 := fun e => by simpa [e] using (h5 1).1.trans_lt hd
    have := ((h5 1).2.2 1).1
    rw [mul_one] at this
    exact (mul_eq_left₀ h0).1 this.symm
  refine ⟨fun a => if ha : a ∈ O then ψ ⟨a, ha⟩ else 0, fun a => if ha : a ∈ O then c ⟨a, ha⟩ else 0,
    zc_of_extends_cocycle ψ c h1 h2 h6 (fun a => (h5 a).2.2) _ _ fun a => ⟨dif_pos a.2, dif_pos a.2⟩, fun u o => dif_neg o, funext fun i => ?_, funext fun i => ?_, fun u o => ?_⟩
  · simpa using congrFun h3 i
  · simpa using congrFun h4 i
  · simpa only [dif_pos o] using (h5 ⟨u, o⟩).2.1
theorem characterDiscOfFreeGroup_holds : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup := by
  intro p _ Y _ O h x sx _
  have fr := And.intro sx.1 Y.pro
  have xO : ∀ i, x i ∈ O := fun i => sx.2.elim fun z o => o.1 i ▸ (z i).2
  refine ⟨fun d => ⟨fun hd => ?_, ?_⟩, log_exists_isExponentialOnLine₂ fr Y.odd, fun ψ w z => ⟨?_, fun hs => ?_⟩⟩
  · obtain ⟨ψ, c, z, a, b, -⟩ := exists_character_cocycle_with_values sx d 0 hd (by simp [sy])
    exact ⟨⟨ψ, dp_z0 z, a⟩, b⟩
  · rintro ⟨ψ, rfl⟩ i
    exact norm_character_sub_one_lt_one_of_cocycle fr ψ.2.1 _ (xO i)
  · rintro ⟨c, H, rfl, -⟩
    obtain ⟨-, y, hx, hz⟩ := sx
    obtain rfl : x = fun i => (y i : Y.Q) := funext hx
    obtain ⟨F, hF⟩ := exists_affineHom_of_zc H
    refine (rel_c_eq_sy (F ∘ y) _ _ (fun i => by simp [hF]) (fun i => (hF _).2)).symm.trans ?_
    have := map_surface_relator₃ F (y ∘ .inl) (y ∘ .inr)
    rw [hz.2.1, map_one] at this
    exact congrArg kzG.c this.symm
  · obtain ⟨ψ', c, z', -, a, b⟩ := exists_character_cocycle_with_values sx (ψ ∘ x) w (fun i => norm_character_sub_one_lt_one_of_cocycle fr z _ (xO i)) hs
    have e := (((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).2.2.1 _ _ _ _ z z' a.symm).1
    exact ⟨c, ⟨z.1, z'.2.1, z.2.2.1, fun u hu v hv => ⟨(z.2.2.2 u hu v hv).1, by rw [e hu]; exact (z'.2.2.2 u hu v hv).2⟩⟩, b⟩
end ProPGrothendieck.HyperbolicCurves
