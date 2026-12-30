import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PullbackOfRepresentations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CornerRepresentations.CornerAlongLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
omit [TopologicalSpace Q] in
theorem exists_common_radius_character_series_sum {ι : Type} [Fintype ι] (n : ℕ) (a : ι → O) (b : ι → ℂ_[p]) (f : ι → PowerSeries ℂ_[p]) (hf : ∀ k, ∃ R > (p : ℝ) ^ n, ∃ M, Bd R M (f k)) :
    ∃ (s : ℕ) (a' : Fin s → O) (f' : Fin s → PowerSeries ℂ_[p]) (R M : ℝ), p ^ n < R ∧ (∀ k, Bd R M (f' k)) ∧
      ∀ (ψ : Q → ℂ_[p]) z, ∑ k, ψ (a' k) * sv (f' k) z = ∑ k, ψ (a k) * b k * sv (f k) z := by
  choose R hR M hM using hf
  obtain ⟨r, r1, r2⟩ := ((eventually_all.2 fun k => (eventually_le_nhds (hR k)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (p : ℝ) ^ n) (s := Set.Ioi ((p : ℝ) ^ n)))).exists
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, a ∘ e, fun k => b (e k) • f (e k), r, ‖fun k => ‖b k‖ * M k‖, r2, fun k d => ?_, fun ψ z => ?_⟩
  · refine le_trans ?_ ((Real.le_norm_self _).trans (norm_le_pi_norm (fun k => ‖b k‖ * M k) (e k)))
    rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (series_bounded_mono (hM _) (le_trans (by positivity) r2.le) (r1 _) le_rfl d) (norm_nonneg _)
  · rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sv, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc, tsum_mul_left, Function.comp_apply]
theorem cocycle_inv₂ {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (hu : u ∈ O) : ψ u⁻¹ * ψ u = 1 ∧ c u⁻¹ = -(ψ u⁻¹ * c u) := by
  have := z.2.2.2 _ (O.inv_mem hu) _ hu
  rw [inv_mul_cancel, z.2.2.1, twistedCocycle_one_eq_zero z] at this
  exact ⟨this.1.symm, eq_neg_of_add_eq_zero_left this.2.symm⟩
theorem exists_character_eq_inv_monomial {ι : Type} [Fintype ι] {x : ι → Q} (hx : ∀ i, x i ∈ O) (b : ι → ℕ) : ∃ g : O, ∀ ψ : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ψ g = (∏ i, ψ (x i) ^ b i)⁻¹ := by
  have : ∀ T : Finset ι, ∃ g ∈ O, ∀ ψ : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ψ g = ∏ i ∈ T, ψ (x i) ^ b i := fun T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, O.one_mem, fun ψ z => z.2.2.1⟩
    | cons k T n ih =>
      obtain ⟨g, m, e⟩ := ih
      refine ⟨x k ^ b k * g, O.mul_mem (O.pow_mem (hx k) _) m, fun ψ z => ?_⟩
      rw [Finset.prod_cons, (z.2.2.2 _ (O.pow_mem (hx k) _) _ m).1, e ψ z]
      congr 1
      induction b k with
      | zero => simpa using z.2.2.1
      | succ d ih => rw [pow_succ, pow_succ, (z.2.2.2 _ (O.pow_mem (hx k) _) _ (hx k)).1, ih]
  obtain ⟨g, m, e⟩ := this Finset.univ
  exact ⟨⟨g⁻¹, O.inv_mem m⟩, fun ψ z => by rw [← e ψ z]; exact eq_inv_of_mul_eq_one_left (cocycle_inv₂ z m).1⟩
theorem exists_iv_eq_sum_character_values {h : ℕ} {x : Ix h → Q} (hx : ∀ i, x i ∈ O) (n : ℕ) : ∃ (a : (Ix h → Fin (p ^ (n + 2))) → O) (b : ℂ_[p]), ∀ (ψ : Q → ℂ_[p]) E, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 →
    iv n (ψ ∘ x) E = ∑ k, ψ (a k) * b * E (k ·) := by
  choose g hg using exists_character_eq_inv_monomial (p := p) hx
  exact ⟨fun k => g (k ·), ((p ^ (n + 2)) ^ (2 * h))⁻¹, fun ψ E z => by simp only [iv_eq_sum, hg _ ψ z, div_eq_mul_inv, Function.comp_apply]⟩
theorem cocycle_one_zero (N : Subgroup Q) : NodalCurveWithGroup.IsCharacterCocyclePair N (1 : Q → ℂ_[p]) 0 := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
theorem exists_character_eq_exp_mul_boundedHom {l : Q → ℂ_[p]} (hl : IsBoundedHom O l) {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ)⁻¹) : ∃ ψ : CharacterSpace₂ p O, ∀ u ∈ O, ψ.1 u = exp (z * l u) := by
  classical
  have p0 := zero_lt_one.trans (rw_p1 (p := p))
  have k := twistedCocycle_of_isBoundedSeriesCocycle (N := O) (l := l) (R := (p : ℝ)⁻¹) (M := 0) (c := 0) ⟨hl.1, fun _ => continuousOn_const, fun u hu =>
    ⟨by rw [inv_mul_cancel_right₀ p0.ne']; exact hl.2 u hu, fun d => by simp, by simp⟩⟩ hz
  refine ⟨⟨fun u => if u ∈ O then exp (z * l u) else 0, ⟨k.1.congr fun u hu => if_pos hu, continuousOn_const, (if_pos O.one_mem).trans k.2.2.1, fun a ha b hb => ⟨?_, by simp⟩⟩,
    fun u hu => if_neg hu⟩, fun u hu => if_pos hu⟩
  simpa only [if_pos ha, if_pos hb, if_pos (O.mul_mem ha hb)] using (k.2.2.2 a ha b hb).1
end
section
variable (qe : CharacterDiscOfFreeGroup) {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O)
include hx in
theorem generator_mem_subgroup₄ (i) : x i ∈ O := by obtain ⟨-, z, e, -⟩ := hx; exact e i ▸ (z i).2
include hx in
theorem ov_comp_of_ow {l : Y.Q → ℂ_[p]} {n z} {ψ : CharacterSpace₂ p O} (o : IsExponentialOnLine l n z ψ) : IsExponentialRootPoint (l ∘ x) n z (ψ.1 ∘ x) := ⟨o.1, fun i => o.2 _ (generator_mem_subgroup₄ hx i)⟩
include hx in
theorem norm_comp_generators_le_one_of_hb {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom O l) : ‖l ∘ x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hl.2 _ (generator_mem_subgroup₄ hx i)
include hx in
theorem twisted_cocycle_eqOn_of_comp_eq {ψ c c' : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c') (e : c ∘ x = c' ∘ x) : Set.EqOn c c' O := (((systemsCocyclesSecondHomology_holds p Y O).2 h x hx).2.2.1 _ _ _ _ z z' rfl).2 e
include hx in
theorem exists_mem_closure_generators_mul_inv_mem (N : OpenSubgroup Y.Q) {u : Y.Q} (hu : u ∈ O) : ∃ w ∈ Subgroup.closure (Set.range x), u * w⁻¹ ∈ N := by
  obtain ⟨o, z, e, s⟩ := hx
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  obtain ⟨w, a, b⟩ := (dense_closure_of_isProPSurfaceGroup z (exists_index_eq_prime_pow_of_isOpen Y O o) s).exists_mem_open (U := {w : O | u * (w : Y.Q)⁻¹ ∈ N}) (N.isOpen.preimage (by fun_prop)) ⟨⟨u, hu⟩, by simp⟩
  refine ⟨w, ?_, b⟩
  have : Subgroup.closure (Set.range z) ≤ (Subgroup.closure (Set.range x)).comap O.subtype := (Subgroup.closure_le _).2 (by
    rintro _ ⟨i, rfl⟩; exact Subgroup.subset_closure ⟨i, e i⟩)
  exact this a
include qe S hx ch
theorem kc_cocycle_and_comp_eq_kv {ψ : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (i j) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (kc O x i ψ j) ∧ kc O x i ψ j ∘ x = kv i j (ψ ∘ x - 1) := by
  obtain ⟨c, a, b, -⟩ := ((qe p Y S O h x hx ch).2.2 ψ (kv i j (ψ ∘ x - 1)) z).2 (by rw [symplecticForm_koszulVector]; ring)
  exact Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = kv i j (ψ ∘ x - 1)) ⟨c, a, b⟩
theorem norm_kc_le_one (ψ : CharacterSpace₂ p O) (i j) {u} (hu : u ∈ O) : ‖kc O x i ψ.1 j u‖ ≤ 1 := by
  obtain ⟨c, a, b, d⟩ := ((qe p Y S O h x hx ch).2.2 ψ.1 (kv i j (ψ.1 ∘ x - 1)) ψ.2.1).2 (by rw [symplecticForm_koszulVector]; ring)
  have k := kc_cocycle_and_comp_eq_kv qe S hx ch ψ.2.1 i j
  rw [twisted_cocycle_eqOn_of_comp_eq hx k.1 a (k.2.trans b.symm) hu]
  exact (d u hu).trans (norm_koszulVector_le_one i j ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (((qe p Y S O h x hx ch).1 _).2 ⟨ψ, rfl⟩ i).le))
theorem hm_cocycle_and_comp_eq (α : Ix h → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (NodalCurveWithGroup.hm O x α) ∧ NodalCurveWithGroup.hm O x α ∘ x = α := by
  obtain ⟨c, a, b, -⟩ := ((qe p Y S O h x hx ch).2.2 1 α (cocycle_one_zero O)).2 (by simp [sy])
  exact Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O 1 c ∧ c ∘ x = α) ⟨c, a, b⟩
theorem koszulCocycle_eq_series_on_small_subgroup {l : Y.Q → ℂ_[p]} (hl : IsBoundedHom O l) (i j) (n : ℕ) : ∃ N : OpenSubgroup Y.Q, N.toSubgroup ≤ O ∧ ∀ u ∈ N, ∃ f : (Ix h → ℕ) → PowerSeries ℂ_[p], (∀ a, Bd (p ^ (n + 1)) 1 (f a)) ∧
    ∀ z (ψ : CharacterSpace₂ p O), IsExponentialOnLine l n z ψ → ψ.1 u = exp (z * l u) ∧ kc O x i ψ.1 j u = iv n (ψ.1 ∘ x) fun a => sv (f a) z := by
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  have h3 := ((systemsCocyclesSecondHomology_holds p Y O).2 h x hx).1
  obtain ⟨o, y, e, s⟩ := id hx
  obtain rfl : x = fun i => (y i : Y.Q) := funext e
  obtain ⟨_, kf⟩ := lp_KF' p Y.odd
  obtain ⟨c, kf⟩ := kf Y.Q Y.g h S ⟨⟨O, o⟩, ⟨fun n m g => (ch (MulAut.conj g) (show Continuous fun x => g * x * g⁻¹ by fun_prop) n).2 m⟩⟩ y Y.pro s h3 _ i j (norm_comp_generators_le_one_of_hb hx hl)
  obtain ⟨N, hN, -, k⟩ := kf n
  refine ⟨N.toOpenSubgroup, hN, fun u hu => ⟨_, (k u hu).2.1, fun z ψ ov => ?_⟩⟩
  have q := kc_cocycle_and_comp_eq_kv qe S hx ch ψ.2.1 i j
  have := (k u hu).2.2.2 z ψ.1 _ (ov_comp_of_ow hx ov) q.1 q.2
  rwa [twisted_cocycle_eqOn_of_comp_eq hx (hm_cocycle_and_comp_eq qe S hx ch _).1 hl.1 (hm_cocycle_and_comp_eq qe S hx ch _).2 (hN hu)] at this
theorem kc_apply_mem_la (qw : ProperRingLawsAndGerms) (i j) {u} (hu : u ∈ O) : (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 j u) ∈ AnalyticFunctionAlgebra₂ p O := by
  obtain ⟨q1, q2⟩ := qw p Y S O h x hx ch
  have k := fun ψ : CharacterSpace₂ p O => kc_cocycle_and_comp_eq_kv qe S hx ch ψ.2.1 i j
  have le : Subgroup.closure (Set.range x) ≤ O := (Subgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact generator_mem_subgroup₄ hx i)
  have w : ∀ w ∈ Subgroup.closure (Set.range x), (fun ψ : CharacterSpace₂ p O => kc O x i ψ.1 j w) ∈ AnalyticFunctionAlgebra₂ p O := fun w hw => by
    induction hw using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨d, rfl⟩ := m
      convert sub_mem (SMulMemClass.smul_mem (standardSymplecticMatrix₃ j d : ℂ_[p]) (sub_mem (q1 (x i)) (one_mem _))) (SMulMemClass.smul_mem (standardSymplecticMatrix₃ i d : ℂ_[p]) (sub_mem (q1 (x j)) (one_mem _))) using 2 with ψ
      refine (congrFun (k ψ).2 d).trans ?_
      simp [kv, mul_comm]
    | one => convert zero_mem (AnalyticFunctionAlgebra₂ p O) using 2 with ψ; exact twistedCocycle_one_eq_zero (k ψ).1
    | mul a b ha hb ia ib => convert add_mem ia (mul_mem (q1 a) ib) using 2 with ψ; exact ((k ψ).1.2.2.2 a (le ha) b (le hb)).2
    | inv a ha ia => convert neg_mem (mul_mem (q1 a⁻¹) ia) using 2 with ψ; exact (cocycle_inv₂ (k ψ).1 (le ha)).2
  refine Algebra.subset_adjoin fun l hl => ⟨1, fun n => ?_⟩
  obtain ⟨N, hN, kf⟩ := koszulCocycle_eq_series_on_small_subgroup qe S hx ch hl i j n
  obtain ⟨v, hv, m⟩ := exists_mem_closure_generators_mul_inv_mem hx N hu
  obtain ⟨f, f1, f2⟩ := kf _ m
  obtain ⟨_, W⟩ := (q2 l hl).1 _ (mul_mem (q1 (u * v⁻¹)) (w v hv))
  obtain ⟨s, a, g, R, M, r, g1, g2⟩ := W n
  obtain ⟨a', b, e⟩ := exists_iv_eq_sum_character_values (p := p) (generator_mem_subgroup₄ hx) n
  obtain ⟨s', a'', f', R', M', r', b', e'⟩ := exists_common_radius_character_series_sum n (Sum.elim a' a) (Sum.elim (fun _ => b) 1) (Sum.elim (fun k => f (k ·)) g) (by
    rintro (k | k)
    exacts [⟨_, pow_lt_pow_right₀ rw_p1 n.lt_succ_self, _, f1 _⟩, ⟨R, r, M, g1 k⟩])
  refine ⟨s', a'', f', R', M', r', b', fun z ψ o => ⟨?_, by simpa using norm_kc_le_one qe S hx ch ψ i j hu⟩⟩
  have := ((k ψ).1.2.2.2 _ (hN m) v (le hv)).2
  rw [inv_mul_cancel_right, (f2 z ψ o).2, e _ _ ψ.2.1] at this
  rw [e', Fintype.sum_sum_type]
  refine this.trans (congrArg₂ _ rfl ((g2 z ψ o).1.trans ?_))
  simp
end
end ProPGrothendieck.HyperbolicCurves
