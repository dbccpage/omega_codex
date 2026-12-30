import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise Topology
theorem representations_pull_back (co : RestrictionCompositionFormRules) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {Y : ClosedProPSurfaceGroup p} {π : X.Au → Y.Q}
    (m : IsUnramifiedContinuousMap X t B J π) (O : Subgroup Y.Q) : RaS X t B O π := fun N _ => by
  obtain ⟨⟨J', j1, j2, -⟩, -⟩ := co p X Y.odd t B J Y.Q π m N.toOpenSubgroup
  refine ⟨J', fun s hs => m.ft ((j1 s).1 hs).1, fun s hs => ⟨((j1 s).1 hs).2, fun s' hs' => m.mul s ((j1 s).1 hs).1 s' ((j1 s').1 hs').1,
    fun W hW e => m.ur W hW s ((j1 s).1 hs).1 e⟩, fun ψ c z => ?_⟩
  refine j2 2 (fun γ => !![ψ γ, c γ; 0, 1]) (continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_) (by simp only [z.2.2.1, twistedCocycle_one_eq_zero z, Matrix.one_fin_two]) fun a ha b hb => ?_
  · fin_cases a <;> fin_cases b
    exacts [z.1, z.2.1, continuousOn_const, continuousOn_const]
  · simp [z.2.2.2 a ha b hb, add_comm]
theorem pullbackFamilyExists_of_formRules (co : RestrictionCompositionFormRules) : PullbackFamilyExists := by
  intro p _ _ X t B J Y S π mp O h x' hx _ α i j V hα
  obtain ⟨V, hV⟩ := V
  have hp := Y.odd
  have h3 := ((weightCriterion_sy_holds p Y O.toSubgroup).2 h x' hx).1
  obtain ⟨-, x, e0, h2⟩ := hx
  obtain rfl : x' = fun i => (x i : Y.Q) := funext e0
  obtain ⟨_, kf⟩ := lp_KF padicSimpson_w0 (lp_MP padicSimpson_w0) kz_holds₂ p hp
  obtain ⟨_, hm⟩ := lp_HM' p hp
  have cr' := corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds
  obtain ⟨c, kf⟩ := kf Y.Q Y.g h S O x Y.pro h2 h3 α i j hα
  obtain ⟨m1, m2, m3, -⟩ := hm Y.Q Y.g h S O x Y.pro h2 h3
  have p1 := rw_p1 (p := p)
  have sb := representations_pull_back co mp O.toSubgroup
  obtain ⟨l, hl⟩ : ∃ l, l = NodalCurveWithGroup.hm O.toSubgroup (fun i => (x i : Y.Q)) α := ⟨_, rfl⟩
  have zl : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l := hl ▸ (m1 α).1
  rw [← hl] at kf
  let P := fun (ζ : Ix h → SeriesGrowthTranscendence.Ab) (E : PowerSeries ℂ_[p]) => (∃ M', Bd ‖(p : ℂ_[p]) ^ 2‖ M' E) ∧ ∀ z, ‖z‖ < ‖(p : ℂ_[p]) ^ 2‖ → sv E z = CocycleForm X t B π (fun γ => NormedSpace.exp (z * l γ)) (fun γ => sv (c γ ζ) z) ⟨V, hV⟩
  let T := fun (u : Ix h → ℂ_[p]) (w : ℂ_[p]) => ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c ∧ ψ ∘ (fun i => (x i : Y.Q)) = u ∧ c ∘ (fun i => (x i : Y.Q)) = kv i j (u - 1) ∧ w = CocycleForm X t B π ψ c ⟨V, hV⟩
  have hφ : ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → c ∘ (fun i => (x i : Y.Q)) = kv i j (ψ ∘ (fun i => (x i : Y.Q)) - 1) → Classical.epsilon (T (ψ ∘ fun i => (x i : Y.Q))) = CocycleForm X t B π ψ c ⟨V, hV⟩ := fun ψ c z e => by
    obtain ⟨ψ', c', z', a1, a2, a3⟩ := Classical.epsilon_spec (p := T (ψ ∘ fun i => (x i : Y.Q))) ⟨_, ψ, c, z, rfl, e, rfl⟩
    exact a3.trans (corner_pullback_congr sb cr' hp hV (m2 _ _ _ _ z' z a1 (a2.trans e.symm)))
  refine ⟨fun ζ => Classical.epsilon (P ζ), fun u => Classical.epsilon (T u), fun n => ?_, hφ⟩
  obtain ⟨N, hN, k1, k2⟩ := kf n
  obtain ⟨M, hM⟩ := series_bound_of_trace_bound hα n
  obtain ⟨a, a1, a2⟩ := exists_norm_between_prime_pow (p := p) n
  have r0 : 0 < ‖(p : ℂ_[p]) ^ 2‖ := by rw [norm_pow, padicComplex_norm_prime₆]; positivity
  have r1 : ‖(p : ℂ_[p]) ^ 2‖ < (p : ℝ)⁻¹ := by
    rw [norm_pow, padicComplex_norm_prime₆, pow_two]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ p1)
  have r2 : ∀ k : ℕ, (p : ℝ)⁻¹ ≤ p ^ k := fun k => (inv_le_one_of_one_le₀ p1.le).trans (one_le_pow₀ p1.le)
  have nl : ∀ γ ∈ N, ‖l γ‖ * p ^ (n + 1) * p ≤ 1 := fun γ m => by rw [mul_assoc, ← pow_succ]; exact (k2 γ m).1
  have c1 : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), IsBoundedSeriesCocycle N.toSubgroup l (p : ℝ)⁻¹ M fun γ => c γ ζ := fun ζ m => ⟨twistedCocycle_mono zl hN, k1 ζ m, fun γ q => ⟨le_trans (by gcongr; exact r2 _) (nl γ q),
    hM _ (fun b => series_bounded_mono ((k2 γ q).2.1 b) (by positivity) (r2 _) le_rfl) ζ m, (k2 γ q).2.2.1 ζ m⟩⟩
  have c2 : ∀ b, IsBoundedSeriesCocycle N.toSubgroup l (p ^ (n + 1)) 1 fun γ => tr p α n b (c γ) := fun b => ⟨twistedCocycle_mono zl hN, fun k => by
    simp only [tr_eq_expSeries_mul_sum (p := p) Fact.out, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_smul, smul_eq_mul]
    exact continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul (continuousOn_finsetSum _ fun ζ m => continuousOn_const.mul (k1 ζ ((Set.Finite.mem_toFinset _).1 m) _)),
    fun γ q => ⟨nl γ q, (k2 γ q).2.1 b, fun γ' q' => by
      rw [← sub_eq_iff_eq_add', ← tr_sub₂ Fact.out]
      exact tr_eq_mul_tr_of_eq_mul Fact.out α n b _ fun ζ m => by rw [Pi.sub_apply, (k2 γ q).2.2.1 ζ m γ' q', add_sub_cancel_left]⟩⟩
  have hF : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), P ζ (Classical.epsilon (P ζ)) := fun ζ m => Classical.epsilon_spec (p := P ζ) (exists_series_eq_corner_pullback sb cr' hp hV hN an_holds₃ (c1 ζ m) (norm_pos_iff.1 r0) r1)
  have a0 : 0 < ‖a‖ := lt_trans (by positivity) a1
  have key : ∀ b, (∃ M', Bd ‖a‖ M' (tr p α n b fun ζ => Classical.epsilon (P ζ))) ∧ ∀ z, ‖z‖ < ‖a‖ → sv (tr p α n b fun ζ => Classical.epsilon (P ζ)) z =
      CocycleForm X t B π (fun γ => NormedSpace.exp (z * l γ)) (fun γ => sv (tr p α n b (c γ)) z) ⟨V, hV⟩ := fun b => by
    obtain ⟨E, e1, e2⟩ := exists_series_eq_corner_pullback sb cr' hp hV hN an_holds₃ (c2 b) (norm_pos_iff.1 a0) a2
    have t1 := fun (z : ℂ_[p]) (hz : ‖z‖ < ‖(p : ℂ_[p]) ^ 2‖) => seriesValue_trace_eq_sum hα n b (F := fun ζ => Classical.epsilon (P ζ)) (hz.trans r1) fun ζ m => ⟨_, hz, (hF ζ m).1⟩
    rw [powerSeries_eq_of_seriesValue_eq_near_zero (boundedBeyondRadius_mono (t1 0 (by rwa [norm_zero])).1 (norm_nonneg _)) ⟨_, a0, e1⟩ r0 fun z hz => ?_]
    · exact ⟨e1, e2⟩
    have zc := fun ζ m => twistedCocycle_of_isBoundedSeriesCocycle (c1 ζ ((Set.Finite.mem_toFinset (torsion_tuples_finite (h := h) (p := p) Fact.out (n + 2))).1 m)) (hz.trans r1)
    rw [e2 z ((hz.trans r1).trans ((r2 n).trans_lt a1)), (t1 z hz).2, corner_pullback_congr sb cr' hp hV (N := N) (ψ := fun γ => NormedSpace.exp (z * l γ)) (c := fun γ => sv (tr p α n b (c γ)) z)
      fun γ q => ⟨rfl, (seriesValue_trace_eq_sum hα n b (hz.trans r1) fun ζ m => ⟨_, hz.trans r1, _, ((c1 ζ m).2.2 γ q).2.1⟩).2⟩,
      (corner_pullback_sum sb cr' hp hV hN _ _ (twistedCocycle_zero (twistedCocycle_of_isBoundedSeriesCocycle (c2 b) ((hz.trans r1).trans_le (r2 _)))) zc).2]
    exact Finset.sum_congr rfl fun ζ m => congrArg _ ((hF ζ ((Set.Finite.mem_toFinset _).1 m)).2 z hz)
  refine ⟨fun b => ⟨_, a1, (key b).1⟩, fun z u hu => ?_⟩
  obtain ⟨ψ, c', z1, z2, z3, -⟩ := m3 (u - 1) (kv i j (u - 1)) (norm_sub_one_lt_one_of_ov padicSimpson_w0.1 hp hα hu) (by rw [symplecticForm_koszulVector]; ring)
  rw [sub_add_cancel] at z2
  subst z2
  have hz := hu.1.trans_lt a1
  refine (hφ ψ c' z1 z3).trans ((corner_pullback_congr sb cr' hp hV (N := N) fun γ q => (k2 γ q).2.2.2 z ψ c' hu z1 z3).trans ?_)
  simp only [iv_eq_sum]
  refine (corner_pullback_sum sb cr' hp hV hN _ _ (twistedCocycle_zero (twistedCocycle_of_isBoundedSeriesCocycle (c2 0) (hz.trans a2))) fun (b : Ix h → Fin (p ^ (n + 2))) _ => twistedCocycle_of_isBoundedSeriesCocycle (c2 (b ·)) (hz.trans a2)).2.trans ?_
  exact Finset.sum_congr rfl fun b _ => congrArg _ ((key _).2 z hz).symm
end ProPGrothendieck.HyperbolicCurves
