import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.PullbackAnalyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence PowerSeries
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime]
theorem norm_sub_one_lt_one_of_pow_prime_pow₆ {u : ℂ_[p]} {m : ℕ} (h : ‖u ^ p ^ m - 1‖ < 1) : ‖u - 1‖ < 1 := by
  have q0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have u1 : ‖u‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (u ^ p ^ m - 1) 1
    rw [sub_add_cancel, norm_pow, norm_one, max_eq_right h.le] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) q0).1 this
  let O := (NormedField.valuation (K := ℂ_[p])).integer
  let d : O := ⟨u, u1⟩ - 1
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) d 1 m
  have e : u ^ p ^ m = (u - 1) ^ p ^ m + 1 + p * ((d * r : O) : ℂ_[p]) := by simpa [d, mul_assoc] using congrArg Subtype.val hr
  have n1 : ‖-((p : ℂ_[p]) * ((d * r : O) : ℂ_[p]))‖ < 1 := by
    rw [norm_neg, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (d * r).2).trans_lt hm_p
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h n1)
  rw [show u ^ p ^ m - 1 + -((p : ℂ_[p]) * ((d * r : O) : ℂ_[p])) = (u - 1) ^ p ^ m by linear_combination e, norm_pow] at this
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) q0).1 this
theorem norm_sub_one_lt_one_of_ov (ex' : PadicExponential) (hp : p ≠ 2) {h n : ℕ} {α u : Ix h → ℂ_[p]} {z : ℂ_[p]} (hα : ‖α‖ ≤ 1) (hu : IsExponentialRootPoint α n z u) : ‖u - 1‖ < 1 := by
  have p1 := rw_p1 (p := p)
  refine (pi_norm_lt_iff one_pos).2 fun i => norm_sub_one_lt_one_of_pow_prime_pow₆ (m := n + 2) ?_
  have : ‖(p : ℂ_[p]) ^ (n + 2) * z * α i‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_mul, norm_pow, mp_norm_p]
    refine (mul_le_of_le_one_right (by positivity) ((norm_le_pi_norm α i).trans hα)).trans ((mul_le_mul_of_nonneg_left hu.1 (by positivity)).trans ?_)
    rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul, pow_two]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ p1.le)
  rw [hu.2, exp_norm ex' hp norm_one.le this]
  exact this.trans_lt (inv_lt_one_of_one_lt₀ p1)
theorem exists_norm_between_prime_pow (n : ℕ) : ∃ a : ℂ_[p], (p : ℝ) ^ n < ‖a‖ ∧ ‖a‖ < (p : ℝ) ^ (n + 1) := by
  have p1 := rw_p1 (p := p)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p])⁻¹ ^ (2 * n + 1)) two_pos
  have := congrArg norm ha
  rw [norm_pow, norm_pow, norm_inv, mp_norm_p, inv_inv] at this
  refine ⟨a, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_, lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_⟩ <;> rw [this, ← pow_mul] <;> exact pow_lt_pow_right₀ p1 (by omega)
theorem iv_eq_sum {h : ℕ} (n : ℕ) (u : Ix h → ℂ_[p]) (E : (Ix h → ℕ) → ℂ_[p]) :
    iv n u E = ∑ a : Ix h → Fin (p ^ (n + 2)), ((∏ i, u i ^ (a i : ℕ))⁻¹ / (p ^ (n + 2)) ^ (2 * h)) * E (a ·) := by
  rw [iv, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem series_bound_of_trace_bound {h : ℕ} [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {α : Ix h → ℂ_[p]} (hα : ‖α‖ ≤ 1) (n : ℕ) : ∃ M, ∀ F : (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧, (∀ a, Bd (p : ℝ)⁻¹ 1 (tr p α n a F)) →
    ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), Bd (p : ℝ)⁻¹ M (F ζ) := by
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have q0 : ((p : ℂ_[p]) ^ (n + 2)) ^ Fintype.card (Ix h) ≠ 0 := by simp [(Fact.out : p.Prime).ne_zero]
  refine ⟨‖(((p : ℂ_[p]) ^ (n + 2)) ^ Fintype.card (Ix h))⁻¹‖ * 1, fun F hF ζ m => ?_⟩
  rw [← inv_smul_smul₀ q0 (F ζ), finite_fourier_inversion_torsion Fact.out _ F m]
  refine series_bounded_smul _ (series_bounded_sum _ _ (by positivity) zero_le_one fun b _ => bd_smul_le (norm_monomialCharacter Fact.out b (torsion_tuple_inv_mem m)).le ?_)
  rw [character_sum_eq_expSeries_mul_tr Fact.out α]
  exact bd_one_mul (by positivity) (series_bounded_expSeries Fact.out mp_norm_p (by positivity) (by rw [inv_mul_cancel_right₀ p0, norm_neg]; exact norm_pairing_sum_le_one hα b)) (hF b)
end
theorem row_analyticity_of_corner_entry (ex' : PadicExponential) (kf : KoszulCocycleTraces) (sb : LayerRepresentations) (cr' : CornerRules) (an : CornerAnalyticAlongLine) : GermFamilyExists := by
  intro p _ _ hp
  obtain ⟨_, kf⟩ := kf p hp
  obtain ⟨_, sb⟩ := sb p hp
  obtain ⟨_, hm⟩ := lp_HM' p hp
  refine ⟨0, fun Q _ _ _ _ _ g h S O x h1 h2 h3 α i j f v hα V hV => ?_⟩
  obtain ⟨c, kf⟩ := kf Q g h S O x h1 h2 h3 α i j hα
  obtain ⟨m1, m2, m3, -⟩ := hm Q g h S O x h1 h2 h3
  have p1 := rw_p1 (p := p)
  have sb : RaS S.X S.t S.B O.toSubgroup fun s => f * S.π v s * f⁻¹ := fun N hN => by
    obtain ⟨L, l1, l2, -, -, l3⟩ := sb Q g h S O x h1 h2 h3 v N hN
    have m : ∀ s ∈ S.X.PointwiseFixingSubgroup L, s ∈ S.J N.toSubgroup v := fun s hs => l2 ▸ hs
    refine ⟨S.X.PointwiseFixingSubgroup L, Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 (l1 (S.curveCondition v).1)), fun s hs => ⟨N.isNormal'.conj_mem _ (m s hs).2 f, fun s' hs' => ?_, fun W hW e => ?_⟩, fun ψ c z => ?_⟩
    · simp only [S.mul v s (m s hs).1 s' (m s' hs').1]; group
    · have := (l3 0 1 f continuousOn_const (Subsingleton.elim _ _) fun _ _ _ _ => Subsingleton.elim _ _).2 W hW.1 (by
        rintro ⟨b, -, u, hu, rfl⟩
        exact hW.2.2 (smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 hu _ (S.curveCondition v).1, fun a => mem_Fx_iff_forall_apply_eq.1 hu _ ((S.M v).algebraMap_mem a)⟩) (S.marking₂ b).1).2.2) s (m s hs).1 e
      simp [this]
    · refine (l3 2 (fun γ => !![ψ γ, c γ; 0, 1]) f (continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_) (by simp only [z.2.2.1, twistedCocycle_one_eq_zero z, Matrix.one_fin_two]) fun a ha b hb => ?_).1
      · fin_cases a <;> fin_cases b
        exacts [z.1, z.2.1, continuousOn_const, continuousOn_const]
      · simp [z.2.2.2 a ha b hb, add_comm]
  obtain ⟨l, hl⟩ : ∃ l, l = NodalCurveWithGroup.hm O.toSubgroup (fun i => (x i : Q)) α := ⟨_, rfl⟩
  have zl : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l := hl ▸ (m1 α).1
  rw [← hl] at kf
  let P := fun (ζ : Ix h → SeriesGrowthTranscendence.Ab) (E : ℂ_[p]⟦X⟧) => (∃ M', Bd ‖(p : ℂ_[p]) ^ 2‖ M' E) ∧ ∀ z, ‖z‖ < ‖(p : ℂ_[p]) ^ 2‖ → sv E z = S.cv (fun γ => NormedSpace.exp (z * l γ)) (fun γ => sv (c γ ζ) z) f v V
  let T := fun (u : Ix h → ℂ_[p]) (w : ℂ_[p]) => ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c ∧ ψ ∘ (fun i => (x i : Q)) = u ∧ c ∘ (fun i => (x i : Q)) = kv i j (u - 1) ∧ w = S.cv ψ c f v V
  have hφ : ∀ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → c ∘ (fun i => (x i : Q)) = kv i j (ψ ∘ (fun i => (x i : Q)) - 1) → Classical.epsilon (T (ψ ∘ fun i => (x i : Q))) = S.cv ψ c f v V := fun ψ c z e => by
    obtain ⟨ψ', c', z', a1, a2, a3⟩ := Classical.epsilon_spec (p := T (ψ ∘ fun i => (x i : Q))) ⟨_, ψ, c, z, rfl, e, rfl⟩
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
    simp only [tr_eq_expSeries_mul_sum (p := p) Fact.out, coeff_mul, map_sum, coeff_smul, smul_eq_mul]
    exact continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul (continuousOn_finsetSum _ fun ζ m => continuousOn_const.mul (k1 ζ ((Set.Finite.mem_toFinset _).1 m) _)),
    fun γ q => ⟨nl γ q, (k2 γ q).2.1 b, fun γ' q' => by
      rw [← sub_eq_iff_eq_add', ← tr_sub₂ Fact.out]
      exact tr_eq_mul_tr_of_eq_mul Fact.out α n b _ fun ζ m => by rw [Pi.sub_apply, (k2 γ q).2.2.1 ζ m γ' q', add_sub_cancel_left]⟩⟩
  have hF : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), P ζ (Classical.epsilon (P ζ)) := fun ζ m => Classical.epsilon_spec (p := P ζ) (exists_series_eq_corner_pullback sb cr' hp hV hN an (c1 ζ m) (norm_pos_iff.1 r0) r1)
  have a0 : 0 < ‖a‖ := lt_trans (by positivity) a1
  have key : ∀ b, (∃ M', Bd ‖a‖ M' (tr p α n b fun ζ => Classical.epsilon (P ζ))) ∧ ∀ z, ‖z‖ < ‖a‖ → sv (tr p α n b fun ζ => Classical.epsilon (P ζ)) z =
      S.cv (fun γ => NormedSpace.exp (z * l γ)) (fun γ => sv (tr p α n b (c γ)) z) f v V := fun b => by
    obtain ⟨E, e1, e2⟩ := exists_series_eq_corner_pullback sb cr' hp hV hN an (c2 b) (norm_pos_iff.1 a0) a2
    have t1 := fun (z : ℂ_[p]) (hz : ‖z‖ < ‖(p : ℂ_[p]) ^ 2‖) => seriesValue_trace_eq_sum hα n b (F := fun ζ => Classical.epsilon (P ζ)) (hz.trans r1) fun ζ m => ⟨_, hz, (hF ζ m).1⟩
    rw [powerSeries_eq_of_seriesValue_eq_near_zero (boundedBeyondRadius_mono (t1 0 (by rwa [norm_zero])).1 (norm_nonneg _)) ⟨_, a0, e1⟩ r0 fun z hz => ?_]
    · exact ⟨e1, e2⟩
    have zc := fun ζ m => twistedCocycle_of_isBoundedSeriesCocycle (c1 ζ ((Set.Finite.mem_toFinset (torsion_tuples_finite (h := h) (p := p) Fact.out (n + 2))).1 m)) (hz.trans r1)
    rw [e2 z ((hz.trans r1).trans ((r2 n).trans_lt a1)), (t1 z hz).2, corner_pullback_congr sb cr' hp hV (N := N) (ψ := fun γ => NormedSpace.exp (z * l γ)) (c := fun γ => sv (tr p α n b (c γ)) z)
      fun γ q => ⟨rfl, (seriesValue_trace_eq_sum hα n b (hz.trans r1) fun ζ m => ⟨_, hz.trans r1, _, ((c1 ζ m).2.2 γ q).2.1⟩).2⟩,
      (corner_pullback_sum sb cr' hp hV hN _ _ (twistedCocycle_zero (twistedCocycle_of_isBoundedSeriesCocycle (c2 b) ((hz.trans r1).trans_le (r2 _)))) zc).2]
    exact Finset.sum_congr rfl fun ζ m => congrArg _ ((hF ζ ((Set.Finite.mem_toFinset _).1 m)).2 z hz)
  refine ⟨fun b => ⟨_, a1, (key b).1⟩, fun z u hu => ?_⟩
  obtain ⟨ψ, c', z1, z2, z3, -⟩ := m3 (u - 1) (kv i j (u - 1)) (norm_sub_one_lt_one_of_ov ex' hp hα hu) (by rw [symplecticForm_koszulVector]; ring)
  rw [sub_add_cancel] at z2
  subst z2
  have hz := hu.1.trans_lt a1
  refine (hφ ψ c' z1 z3).trans ((corner_pullback_congr sb cr' hp hV (N := N) fun γ q => (k2 γ q).2.2.2 z ψ c' hu z1 z3).trans ?_)
  simp only [iv_eq_sum]
  refine (corner_pullback_sum sb cr' hp hV hN _ _ (twistedCocycle_zero (twistedCocycle_of_isBoundedSeriesCocycle (c2 0) (hz.trans a2))) fun (b : Ix h → Fin (p ^ (n + 2))) _ => twistedCocycle_of_isBoundedSeriesCocycle (c2 (b ·)) (hz.trans a2)).2.trans ?_
  exact Finset.sum_congr rfl fun b _ => congrArg _ ((key _).2 z hz).symm
theorem row_analyticity_of_base : W0 → PowerSeriesValueBounds → CocyclesWithGivenValues → KoszulCocycleTraces → LayerRepresentations → CornerRules → CornerAnalyticAlongLine → GermFamilyExists := fun w _ _ => row_analyticity_of_corner_entry w.1
end ProPGrothendieck.PadicSimpsonCocycles
