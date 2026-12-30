import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
theorem cocycle_linear_combination {O : Subgroup Q} {ι : Type} (T : Finset ι) {ψ : Q → ℂ_[p]} {c : ι → Q → ℂ_[p]} (a : ι → ℂ_[p]) (h0 : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (h : ∀ k, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (c k)) :
    NodalCurveWithGroup.IsCharacterCocyclePair O ψ fun γ => ∑ k ∈ T, a k * c k γ := by
  induction T using Finset.cons_induction with
  | empty => exact h0
  | cons k T n ih => simpa only [Finset.sum_cons] using twistedCocycle_mul_add (h k) ih (a k)
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem functionRing_pull {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {π : X.Au → Q} (m : IsUnramifiedContinuousMap X t B J π) (O : Subgroup Q) : RaS X t B O π := fun N _ =>
  ⟨co_sub m N.toSubgroup, fun _ hs => m.ft hs.1, fun s hs => ⟨hs.2, fun s' hs' => m.mul s hs.1 s' hs'.1, fun W hW e => m.ur W hW s hs.1 e⟩, fun _ _ z => affine_matrix_cocycle_comp_openSubgroup m N.toOpenSubgroup z⟩
theorem exists_openNormalSubgroup_le_openSubgroup (U : OpenSubgroup Q) : ∃ N : OpenNormalSubgroup Q, N.toSubgroup ≤ U.toSubgroup :=
  ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
end
theorem rowsStatement_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers) : ProPGrothendieck.HyperbolicCurves.RowsStatement := by
  intro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr
  obtain ⟨-, -, -, ec', -⟩ := hP.1 p Q O r x hp r1 fr
  have fx := hP.2.2.1 p Q O r x hp r1 fr
  have co := hP.2.2.2.2.2.2.2.1 p X hp _ _ _ Q _ A.mp
  have cr' := corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds
  have p1 := rw_p1 (p := p)
  have p0 := zero_lt_one.trans p1
  have mπ := A.mp
  let U : OpenSubgroup Q := ⟨O, fr.1⟩
  have e1 : ∀ (ψ : CharacterSpace₂ p O) j, ∀ u ∈ O, ‖ec O x ψ.1 (Pi.single j 1) u‖ ≤ 1 := fun ψ j u hu => ((ec' ψ.1 _ ψ.2.1).2.2.1 u hu).trans (by simp [Pi.norm_single])
  refine ⟨fun j u hu => Algebra.subset_adjoin fun l hl => ⟨1, fun n => ?_⟩, fun ψ c V z => ?_, fun ζ j ⟨m, hm⟩ => ?_, fun l hl => ?_⟩
  · obtain ⟨s, a, f, N, -, -, k⟩ := fx l j n hl
    exact ⟨s, a, f u, _, 1, pow_lt_pow_right₀ p1 n.lt_succ_self, (k u hu).1, fun z ψ o => ⟨((k u hu).2.2 z ψ o).2, by simpa using e1 ψ j u hu⟩⟩
  · obtain ⟨N, hN⟩ := exists_openNormalSubgroup_le_openSubgroup U
    have z0 := twistedCocycle_zero z
    have zj := fun j => (ec' ψ (Pi.single j 1) z0).1
    have k := (ec' ψ (c ∘ x) z0).2.2.2
    have k1 := (k ψ c z rfl rfl).2
    have k2 := (k ψ _ (cocycle_linear_combination Finset.univ (c ∘ x) z0 zj) rfl (funext fun i => by
      have : ∀ j, ec O x ψ (Pi.single j 1) (x i) = (Pi.single j 1 : _ → ℂ_[p]) i := fun j => congrFun (ec' ψ (Pi.single j 1) z0).2.1 i
      simp [this, Pi.single_apply])).2
    refine (corner_pullback_congr (functionRing_pull mπ N.toSubgroup) cr' hp V.2 (N := N) fun γ h => ⟨rfl, (k1 (hN h)).trans (k2 (hN h)).symm⟩).trans
      ((corner_pullback_sum (functionRing_pull mπ N.toSubgroup) cr' hp V.2 le_rfl _ _ (twistedCocycle_mono z0 hN) fun j _ => twistedCocycle_mono (zj j) hN).2.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _))
  · have z1 : ∀ N : Subgroup Q, NodalCurveWithGroup.IsCharacterCocyclePair N (1 : Q → ℂ_[p]) 0 := fun N => ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
    obtain ⟨s, a, f, N, hN, -, k⟩ := fx 0 j m ⟨z1 O, by simp⟩
    have o : ∀ u ∈ N.toSubgroup, ζ.1 u = (1 : Q → ℂ_[p]) u := fun u hu => by
      simpa using ((k u (hN hu)).2.2 0 ζ ⟨by simp, fun v hv => by simp [pow_add, pow_mul, hm v hv]⟩).1 hu
    have z := twistedCocycle_mono (ec' ζ.1 (Pi.single j 1) ζ.2.1).1 hN
    have := ((co N).2 _ _ (twistedCocycle_of_character_eq (z1 _) z o)).2.2.1 rfl
    rwa [← ((co N).2 _ _ z).1 1 _ o fun _ _ => rfl] at this
  have r2 := fun ψ c (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) => affine_matrix_cocycle_comp_openSubgroup mπ U H
  have t1 : ∀ n z (ψ : CharacterSpace₂ p O), IsExponentialOnLine l n z ψ → ∀ W : A.P, th X A.t (fun s => !![ψ.1 (A.π s)]) W 0 0 = A.bz 1 l W * z := fun n z ψ ov W => by
    obtain ⟨s, a, f, N, hN, -, k⟩ := fx l 0 n hl
    have q := twistedCocycle_character_rep ψ.2.1
    have := (fieldNaturality_holds p X hp _ _ _ _ _ (co_rc mπ U q.1 q.2.1 q.2.2) W W.2).2.2 _ !![z] (r2 _ _ hl.1) (gm_mono_germ (mπ.con N) fun s hs => by
      rw [Function.comp_apply, ((k _ (hN hs)).2.2 z ψ ov).1 hs, rw_exp1]; rfl)
    exact congrFun (congrFun this 0) 0
  refine ⟨fun n z ψ ov => funext fun W => ?_, fun V e j he ⟨ρ, b, ok, hb⟩ => ⟨p ^ 37 / ‖ρ‖, fun n => ?_⟩⟩
  · exact (((cr' p X hp _ _ _ _ W.2).2 _ _ _).1 (r2 _ _ ψ.2.1) (r2 _ _ ψ.2.1)).1.trans ((t1 n z ψ ov W).trans (mul_comm _ _))
  have pp : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b, W ∈ X.PP A.t A.Bᶜ := fun W hW => ⟨hW.1.1, hW.1.2.1, (ok.2.2.2.1 _ hW.1.2.2).1⟩
  have r0 : 0 < ‖ρ‖ := norm_pos_iff.2 ok.1
  obtain ⟨s, a, f, N', hN', k1, k⟩ := fx l j n hl
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_le_openSubgroup N'
  have sb := functionRing_pull mπ N.toSubgroup
  obtain ⟨w, a1, a2⟩ := exists_norm_between_prime_pow (p := p) n
  have a0 : 0 < ‖w‖ := lt_trans (by positivity) a1
  have c2 : ∀ i, IsBoundedSeriesCocycle N.toSubgroup l (p ^ (n + 1)) 1 fun u => f u i := fun i => ⟨twistedCocycle_mono hl.1 (hN.trans hN'), fun d => (k1 i d).mono (hN.trans hN'), fun u q =>
    ⟨by rw [mul_assoc, ← pow_succ]; exact ((k u (hN' (hN q))).2.1 (hN q)).1, (k u (hN' (hN q))).1 i, fun v q' => congrFun (((k u (hN' (hN q))).2.1 (hN q)).2 v (hN' (hN q'))) i⟩⟩
  choose E hE hE' using fun i => exists_series_eq_corner_pullback sb cr' hp V.2 le_rfl an_holds₃ (c2 i) (norm_pos_iff.1 a0) a2
  choose M hM using hE
  refine ⟨s, a, E, _, ‖M‖, a1, fun i => series_bounded_mono (hM i) a0.le le_rfl ((Real.le_norm_self _).trans (norm_le_pi_norm M i)), fun z ψ ov => ⟨?_, ?_⟩⟩
  · have hz := ov.1.trans_lt a1
    have q := fun u (h : u ∈ N) => ((k u (hN' (hN h))).2.2 z ψ ov).imp_left (· (hN h))
    have z0 : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup (fun u => exp (z * l u)) 0 := ⟨(ψ.2.1.1.mono (hN.trans hN')).congr fun u h => (q u h).1.symm, continuousOn_const, (q 1 N.one_mem').1.symm.trans ψ.2.1.2.2.1,
      fun u h v h' => ⟨by simp only [← (q u h).1, ← (q v h').1, ← (q _ (mul_mem h h')).1]; exact (ψ.2.1.2.2.2 u (hN' (hN h)) v (hN' (hN h'))).1, by simp⟩⟩
    exact (corner_pullback_congr sb cr' hp V.2 (N := N) q).trans ((corner_pullback_sum sb cr' hp V.2 le_rfl _ _ z0 fun i _ => twistedCocycle_of_isBoundedSeriesCocycle (c2 i) (hz.trans a2)).2.trans
      (Finset.sum_congr rfl fun i _ => congrArg _ (hE' i z hz).symm))
  rw [div_mul_eq_mul_div, le_div_iff₀' r0]
  have np : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p
  have nm : ‖(p : Qb p) ^ (n / (e + 1) + 25) * ρ‖ = (p : ℝ)⁻¹ ^ (n / (e + 1) + 25) * ‖ρ‖ := by rw [norm_mul, norm_pow, np]
  have le : ‖(p : Qb p) ^ (n / (e + 1) + 25) * ρ‖ ≤ ‖ρ‖ := nm ▸ mul_le_of_le_one_left r0.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ p1.le))
  have sh := (padicSimpson_areEdgeRepresentatives p X hp).2.2 _ _ _ _ _ _ ok _ ok.2.1 _ (norm_pos_iff.1 (nm ▸ by positivity)) le
  refine mul_le_pow_mul_rpow_of_inv_pow_mul_le n e p1 (nm ▸ gg_holds₂ p X hp _ _ (co_sub mπ O) _ _ _ _ _ sh (fun _ h => mπ.ft h.1) (r2 _ _ (ec' ψ.1 (Pi.single j 1) ψ.2.1).1) (fun s hs => e1 ψ j _ hs.2) (fun W hW => ?_) _ sh.2.1)
  have hW' : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ _ := ⟨⟨hW.1.1, hW.1.2.1, Metric.closedBall_subset_closedBall le hW.1.2.2⟩, hW.2⟩
  rw [show th X A.t (fun s => !![(ψ.1 ∘ A.π) s]) W 0 0 = _ from t1 n z ψ ov ⟨W, pp W hW'⟩, norm_mul _ z, nm]
  exact rw_num n e p1 r0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ov.1 (nm ▸ mem_closedBall_iff_norm.1 hW.1.2.2)
    ((hb ⟨W, pp W hW'⟩ hW').trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ p1.le)))
end ProPGrothendieck.HyperbolicCurves
