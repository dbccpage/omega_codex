import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.Construction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SeriesGrowthTranscendence Filter PowerSeries
open scoped Topology
section
variable {p h : ℕ} [hp : Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (α : Ix h → ℂ_[p]) (n : ℕ) (z : ℂ_[p]) (u : Ix h → ℂ_[p])
def boundedTracesWithValue (F : (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧) (v : ℂ_[p]) : Prop := (∀ a, Bd (p ^ (n + 1)) 1 (tr p α n a F)) ∧
  ∀ b : Ix h → ℕ, (∏ i, u i ^ b i) * v = iv n u fun a => sv (tr p α n (a + b) F) z
variable {α n z u} {F G : (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧} {v w : ℂ_[p]}
omit [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] in
theorem kf_lt (o : IsExponentialRootPoint α n z u) : ‖z‖ < p ^ (n + 1) := o.1.trans_lt (pow_lt_pow_right₀ (by exact_mod_cast hp.out.one_lt) n.lt_succ_self)
theorem kf_sc (o : IsExponentialRootPoint α n z u) (H : boundedTracesWithValue α n z u G w) {e : ℂ_[p]⟦X⟧} (he : Bd (p ^ (n + 1)) 1 e) (k : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), F ζ = e * G ζ) : boundedTracesWithValue α n z u F (sv e z * w) := by
  simp only [boundedTracesWithValue, fun a => tr_eq_mul_tr_of_eq_mul hp.out α n a e k]
  refine ⟨fun a => bd_one_mul (by positivity) he (H.1 a), fun b => ?_⟩
  simp only [fun a => mp_mul he (H.1 a) (kf_lt o)]
  rw [mul_left_comm, H.2, iv, iv, ← mul_div_assoc, Finset.mul_sum]
  simp only [mul_div_assoc]
theorem kf_sub (o : IsExponentialRootPoint α n z u) (H : boundedTracesWithValue α n z u F v) (K : boundedTracesWithValue α n z u G w) : boundedTracesWithValue α n z u (F - G) (v - w) := by
  simp only [boundedTracesWithValue, tr_sub₂ hp.out]
  refine ⟨fun a => series_bounded_sub (by positivity) (H.1 a) (K.1 a), fun b => ?_⟩
  simp only [fun a => seriesValue_sub le_rfl (overconvergent_of_bound (H.1 a) (kf_lt o)) (overconvergent_of_bound (K.1 a) (kf_lt o))]
  rw [mul_sub, H.2, K.2, iv, iv, iv, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [sub_div]
theorem kf_cg (o : IsExponentialRootPoint α n z u) (H : boundedTracesWithValue α n z u G w) (k : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), F ζ = G ζ) (e : v = w) : boundedTracesWithValue α n z u F v := by
  simpa [mp_one, e] using kf_sc (F := F) o H series_bounded_one (by simpa using k)
theorem kf_mul (H : boundedTracesWithValue α n z u F v) (i : Ix h) : boundedTracesWithValue α n z u (fun ζ => (dd α ζ i + 1) * F ζ) (u i * v) := by
  simp only [boundedTracesWithValue, tr_dd_add_one_mul, add_assoc]
  refine ⟨fun a => H.1 _, fun b => ?_⟩
  rw [← H.2, ← mul_assoc]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single (f := fun j => u j ^ (Pi.single i 1 : Ix h → ℕ) j) i (fun j _ e => by simp [e]) (by simp), Pi.single_eq_same, pow_one]
theorem kf_one (hα : ‖α‖ ≤ 1) (o : IsExponentialRootPoint α n z u) (hu : ∀ i, u i ≠ 0) : boundedTracesWithValue α n z u 1 1 := by
  classical
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  let S : (Ix h → ℕ) → ℂ_[p] := fun a => ∑ ζ ∈ (torsion_tuples_finite (h := h) hp.out (n + 2)).toFinset, monomialCharacter ℂ_[p] a ζ
  have S1 : ∀ a, ‖S a‖ ≤ 1 := fun a => by
    simpa using norm_sum_mul_le_ultrametric _ (fun ζ => monomialCharacter ℂ_[p] a ζ) (w := 1) zero_le_one zero_le_one fun ζ hζ => by
      rw [norm_monomialCharacter hp.out a ((torsion_tuples_finite hp.out (n + 2)).mem_toFinset.1 hζ), one_mul]
  have be : ∀ i, Bd (p ^ (n + 1)) 1 (ex ((p : ℂ_[p]) ^ (n + 2) * α i)) := fun i => series_bounded_expSeries hp.out (padicComplex_norm_prime₂ p) (by positivity) (by
    rw [norm_mul, norm_pow, padicComplex_norm_prime₂, inv_pow]
    refine le_trans (le_of_eq ?_) ((norm_le_pi_norm α i).trans hα)
    field_simp; ring)
  have key : ∀ a, Bd (p ^ (n + 1)) 1 (tr p α n a 1) ∧ sv (tr p α n a 1) z = S a * ∏ i, u i ^ a i := fun a => by
    rw [tr_eq_expSeries_mul_sum hp.out]
    simp only [Pi.one_apply]
    rw [← Finset.sum_smul, mul_smul_comm, mul_one, mp_smul]
    change Bd _ _ (S a • _) ∧ S a * _ = _
    by_cases hd : ∀ i, p ^ (n + 2) ∣ a i
    · choose b hb using hd
      have : ex (∑ i, (a i : ℂ_[p]) * α i) = ∏ i, ex ((p : ℂ_[p]) ^ (n + 2) * α i) ^ b i := by
        rw [expSeries_sum₂]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [expSeries_pow, hb i]; push_cast; ring_nf
      rw [this, seriesValue_prod le_rfl _ fun i _ => boundedBeyondRadius_pow (norm_nonneg _) (overconvergent_of_bound (be i) (kf_lt o)) _]
      refine ⟨bd_smul_le (S1 a) (by simpa only [one_pow, Finset.prod_const_one] using series_bounded_prod Finset.univ _ (fun i => 1 ^ b i) (by positivity) fun i _ => series_bounded_pow (by positivity) (be i) _), ?_⟩
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [seriesValue_pow le_rfl (overconvergent_of_bound (be i) (kf_lt o)), mp_ex, hb i, pow_mul, o.2 i]
      ring_nf
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      rw [show S a = 0 from orth_to hp.out _ a i hi]
      simpa using series_bounded_zero zero_le_one
  refine ⟨fun a => (key a).1, fun b => ?_⟩
  have q0 := prime_pow_pow_card_ne_zero (h := h) (C := ℂ_[p]) hp.out (n + 2)
  have cd : Fintype.card (Ix h) = 2 * h := by simp [two_mul]
  rw [iv, ← cd, eq_div_iff q0, mul_one]
  have e1 : ∀ a : Ix h → Fin (p ^ (n + 2)), sv (tr p α n ((fun i => (a i : ℕ)) + b) 1) z / ∏ i, u i ^ (a i : ℕ) = (∏ i, u i ^ b i) * S ((fun i => (a i : ℕ)) + b) := fun a => by
    rw [(key _).2, div_eq_iff (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hu i))]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring
  simp only [e1]
  rw [← Finset.mul_sum]
  congr 1
  have e2 : ∀ ζ, ∑ a : Ix h → Fin (p ^ (n + 2)), monomialCharacter ℂ_[p] (fun i => (a i : ℕ)) ζ = ∑ a ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ (n + 2)), monomialCharacter ℂ_[p] a ζ := fun ζ => by
    refine Finset.sum_nbij (fun a i => (a i : ℕ)) (fun a _ => by simp) (fun a _ b _ e => funext fun i => Fin.ext (congrFun e i)) (fun a ha => ?_) fun _ _ => rfl
    exact ⟨fun i => ⟨a i, by simpa using Fintype.mem_piFinset.1 ha i⟩, by simp, rfl⟩
  simp only [S, monomialCharacter_add]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e2]
  have t1 : (1 : Ix h → SeriesGrowthTranscendence.Ab) ∈ PrimePowerTorsionTuples p (n + 2) := fun i => by simp
  rw [Finset.sum_eq_single 1, sum_monomialCharacter_eq_ite _ t1, if_pos rfl]
  · simp [monomialCharacter]
  · intro ζ hζ e
    rw [sum_monomialCharacter_eq_ite _ ((torsion_tuples_finite hp.out (n + 2)).mem_toFinset.1 hζ), if_neg e, zero_mul]
  · intro e; exact absurd ((torsion_tuples_finite hp.out (n + 2)).mem_toFinset.2 t1) e
theorem exists_int_symplecticDual_eq (j k : Ix h) : ∃ m : ℤ, ∀ (R : Type) [CommRing R], (standardSymplecticMatrix₃ j k : R) = m := by
  refine ⟨standardSymplecticMatrix₃ j k, fun R _ => ?_⟩
  rcases j with j | j <;> simp [standardSymplecticMatrix₃, Pi.single_apply]
omit [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] in
theorem kf_int (m : ℤ) (r : ℝ) : Bd r 1 (m : ℂ_[p]⟦X⟧) ∧ sv (m : ℂ_[p]⟦X⟧) z = m := by
  have : (m : ℂ_[p]⟦X⟧) = (m : ℂ_[p]) • 1 := by rw [Int.cast_smul_eq_zsmul, zsmul_one]
  rw [this, mp_smul, mp_one, mul_one]
  exact ⟨bd_smul_le (IsUltrametricDist.norm_intCast_le_one _ _) series_bounded_one, rfl⟩
theorem boundedTracesWithValue_koszulVector (hα : ‖α‖ ≤ 1) (o : IsExponentialRootPoint α n z u) (hu : ∀ i, u i ≠ 0) (i j k : Ix h) : boundedTracesWithValue α n z u (fun ζ => kv i j (dd α ζ) k) (kv i j (u - 1) k) := by
  have t : ∀ i j, boundedTracesWithValue α n z u (fun ζ => dd α ζ i * standardSymplecticMatrix₃ j k) ((u i - 1) * standardSymplecticMatrix₃ j k) := fun i j => by
    obtain ⟨m, hm⟩ := exists_int_symplecticDual_eq j k
    have o1 := kf_one hα o hu
    refine kf_cg o (kf_sc o (kf_sub o (kf_mul o1 i) o1) (kf_int (z := z) m _).1 fun _ _ => rfl) (fun ζ _ => ?_) ?_
    · simp [hm, mul_comm]
    · rw [(kf_int m 0).2, hm]; ring
  exact kf_sub o (t i j) (t j i)
omit [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] in
theorem kf_root {m : ℕ} {y : ℂ_[p]} (hy : y ^ p ^ m = 1) : ‖y - 1‖ < 1 := by
  have q0 := (pow_pos hp.out.pos m).ne'
  have y1 : ‖y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) q0).1 (by rw [← norm_pow, hy, norm_one])
  have y2 : ‖y - 1‖ ≤ 1 := ultrametric_norm_sub_le_of_le_of_le y1.le norm_one.le
  have e := add_pow_prime_pow_eq hp.out (y - 1) 1 m
  rw [sub_add_cancel, hy, one_pow, add_right_comm, right_eq_add, add_eq_zero_iff_eq_neg] at e
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) q0, ← norm_pow, e, norm_neg]
  refine lt_of_le_of_lt (norm_mul_le_mul_of_le_of_le (norm_mul_le_mul_of_le_of_le (norm_mul_le_mul_of_le_of_le le_rfl y2) norm_one.le) (t := 1) ?_) (by
    simpa [padicComplex_norm_prime₂] using inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt))
  refine (mul_one _).symm.le.trans (norm_sum_mul_le_ultrametric _ _ zero_le_one zero_le_one fun k _ => ?_)
  rw [mul_one, one_pow, mul_one, norm_mul, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) y2) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {x : Ix h → G} (hi : ∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e) (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
include hi hs
theorem kf_ind (o : IsExponentialRootPoint α n z u) (F : G → (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧) (v : G → ℂ_[p]) (cF : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), ∀ k, Continuous fun a => coeff k (F a ζ)) (cv : Continuous v)
    (h1 : boundedTracesWithValue α n z u (F 1) (v 1)) (h2 : ∀ i a, boundedTracesWithValue α n z u (F a) (v a) → boundedTracesWithValue α n z u (F (x i * a)) (v (x i * a))) (γ : G) : boundedTracesWithValue α n z u (F γ) (v γ) := by
  have ct : ∀ a k, Continuous fun γ => coeff k (tr p α n a (F γ)) := fun a k => by
    simp only [tr_eq_expSeries_mul_sum hp.out, coeff_mul, map_sum, coeff_smul]
    exact continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_finsetSum _ fun ζ hζ =>
      continuous_const.mul (cF ζ ((torsion_tuples_finite hp.out (n + 2)).mem_toFinset.1 hζ) _))
  have b : ∀ γ a, Bd (p ^ (n + 1)) 1 (tr p α n a (F γ)) := fun γ a k =>
    closed_induction_on_positive_words hi hs (P := fun γ => ‖coeff k (tr p α n a (F γ))‖ * ((p : ℝ) ^ (n + 1)) ^ k ≤ 1) (isClosed_le ((ct a k).norm.mul continuous_const) continuous_const) (fun _ t => t.1 a k) h1 h2 γ
  have cs : ∀ a, Continuous fun γ => sv (tr p α n a (F γ)) z := fun a => by
    refine continuous_tsum (fun k => (ct a k).mul continuous_const) (summable_geometric_of_lt_one (r := ‖z‖ / p ^ (n + 1)) (by positivity)
      ((div_lt_one ((norm_nonneg _).trans_lt (kf_lt o))).2 (kf_lt o))) fun k γ => ?_
    simpa using mp_term (b γ a) (norm_nonneg z) (kf_lt o) k
  refine ⟨b γ, fun c => closed_induction_on_positive_words hi hs (P := fun γ => (∏ i, u i ^ c i) * v γ = iv n u fun a => sv (tr p α n (a + c) (F γ)) z) (isClosed_eq (by fun_prop) ?_) (fun _ t => t.2 c) h1 h2 γ⟩
  exact (continuous_finsetSum _ fun a _ => (cs _).div_const _).div_const _
end

theorem lp_KF' : KoszulCocycleTraces := by
  classical
  intro p hp _ _
  refine ⟨0, fun Q _ _ _ _ _ g h S O x hq hs _ α i j hα => ?_⟩
  obtain ⟨l1, l2, -⟩ := homWithValues_apply_generators_and_norm_le O x hq hs α
  set l := NodalCurveWithGroup.hm O.toSubgroup (fun i => (x i : Q)) α
  have hi := exists_index_eq_p_pow_openSubgroup O hq
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have lc : Continuous fun a : O => l a := l1.2.1.domRestrict
  have lm : ∀ a b : O, l (a * b : O) = l a + l b := fun a b => by simpa using (l1.2.2.2 a a.2 b b.2).2
  have lx : ∀ k, l (x k) = α k := congrFun l2
  have l0 : l (1 : O) = 0 := by simpa using lm 1 1
  have E : ∀ ζ : Ix h → SeriesGrowthTranscendence.Ab, ∃ (χ : O → ℂ_[p]) (c : O → ℂ_[p]⟦X⟧), ∀ m, ζ ∈ PrimePowerTorsionTuples p m → Continuous χ ∧ (∀ k, Continuous fun a => coeff k (c a)) ∧ χ 1 = 1 ∧
      (∀ k, χ (x k) = algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ k) ∧ c (x k) = kv i j (dd α ζ) k) ∧ ∀ a b, χ (a * b) = χ a * χ b ∧ c (a * b) = c a + χ a • ex (l a) * c b := fun ζ => by
    by_cases hζ : ∃ m, ζ ∈ PrimePowerTorsionTuples p m
    · obtain ⟨m, hm⟩ := hζ
      have hd : ∀ i j k : Ix h, Bd (p : ℝ)⁻¹ 1 (dd α ζ i * standardSymplecticMatrix₃ j k) := fun i j k => by
        obtain ⟨m, e⟩ := exists_int_symplecticDual_eq j k
        rw [e]
        refine bd_one_mul (by positivity) (series_bounded_sub (by positivity) (bd_smul_le (norm_torsion_tuple_apply hp.out hm i).le
          (series_bounded_expSeries hp.out (padicComplex_norm_prime₂ p) (by positivity) ?_)) series_bounded_one) (kf_int (z := 0) m _).1
        rw [inv_mul_cancel_right₀ p0.ne']; exact (norm_le_pi_norm α i).trans hα
      obtain ⟨χ, c, a1, a2, a3, a4, a5⟩ := exists_bounded_series_cocycle hi hs α (fun k => algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] (ζ k)) (fun a => l a) (p : ℝ)⁻¹ 1 (kv i j (dd α ζ)) (by positivity) zero_le_one
        (by rwa [inv_mul_cancel_right₀ p0.ne']) (fun k => kf_root (m := m) (by rw [← map_pow, hm k, map_one]))
        (fun k => series_bounded_sub (by positivity) (hd i j k) (hd j i k)) ((symplecticForm_koszulVector (dd α ζ) _ i j).trans (by ring)) lc lm lx
      exact ⟨χ, c, fun _ _ => ⟨a1, a2, a3, a4, fun a => (a5 a).2.1⟩⟩
    · exact ⟨1, 0, fun m hm => (hζ ⟨m, hm⟩).elim⟩
  choose χ c E using E
  let F : Q → (Ix h → SeriesGrowthTranscendence.Ab) → ℂ_[p]⟦X⟧ := fun a ζ => if h : a ∈ O then c ζ ⟨a, h⟩ else 0
  have hF : ∀ a : O, F a = fun ζ => c ζ a := fun a => funext fun ζ => dif_pos a.2
  refine ⟨F, fun n => ?_⟩
  have q0 := pow_pos hp.out.pos (n + 2)
  have ev : ∀ᶠ a : O in 𝓝 1, ‖l a‖ * p ^ (n + 2) < 1 ∧ ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), χ ζ a = 1 := by
    refine (ContinuousAt.eventually_lt (lc.norm.mul continuous_const).continuousAt continuousAt_const (by rw [Pi.mul_apply, l0]; simp)).and ((eventually_all_finite (torsion_tuples_finite hp.out _)).2 fun ζ hζ => ?_)
    obtain ⟨a1, -, a3, a4, a5⟩ := E ζ _ hζ
    have k : ∀ a, χ ζ a ^ p ^ (n + 2) = 1 := closed_induction_on_positive_words hi hs (isClosed_eq (a1.pow _) continuous_const) (fun _ => id) (by rw [a3, one_pow]) fun k a ih => by
      rw [(a5 _ a).1, mul_pow, ih, (a4 k).1, ← map_pow, hζ k, map_one, one_mul]
    have : ∀ᶠ a in 𝓝 (1 : O), ∑ r ∈ Finset.range (p ^ (n + 2)), χ ζ a ^ r ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by simp [a3, hp.out.ne_zero])
    filter_upwards [this] with a ha
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul _ _).trans (sub_eq_zero.2 (k a)))).resolve_left ha)
  obtain ⟨W, W1, W2, W3⟩ := mem_nhds_iff.1 (O.isOpen'.isOpenMap_subtype_val.image_mem_nhds ev)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one W2 W3
  have hN' : ∀ γ ∈ N, ∃ a : O, (‖l a‖ * p ^ (n + 2) < 1 ∧ ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), χ ζ a = 1) ∧ a = γ := fun γ hγ => W1 (hN hγ)
  have NO : N.toSubgroup ≤ O.toSubgroup := fun γ hγ => by obtain ⟨a, -, rfl⟩ := hN' γ hγ; exact a.2
  have key : ∀ z (ψ c' : Q → ℂ_[p]), IsExponentialRootPoint α n z (fun k => ψ (x k)) → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c' → (∀ k, c' (x k) = kv i j ((fun k => ψ (x k)) - 1) k) → ∀ a : O,
      boundedTracesWithValue α n z (fun k => ψ (x k)) 1 1 ∧ boundedTracesWithValue α n z (fun k => ψ (x k)) (fun ζ => χ ζ a • ex (l a)) (ψ a) ∧ boundedTracesWithValue α n z (fun k => ψ (x k)) (fun ζ => c ζ a) (c' a) := fun z ψ c' o zc hx a => by
    have hu : ∀ k, ψ (x k) ≠ 0 := fun k => left_ne_zero_of_mul_eq_one (((zc.2.2.2 _ (x k).2 _ (inv_mem (x k).2)).1.symm.trans (by rw [mul_inv_cancel])).trans zc.2.2.1)
    have o1 := kf_one hα o hu
    have o0 := kf_sub o o1 o1
    have dx : ∀ ζ ∈ PrimePowerTorsionTuples p (n + 2), ∀ k, χ ζ (x k) • ex (l (x k)) = dd α ζ k + 1 := fun ζ hζ k => by
      rw [((E ζ _ hζ).2.2.2.1 k).1, lx, dd, sub_add_cancel]
    refine ⟨o1, kf_ind hi hs o (fun a ζ => χ ζ a • ex (l a)) (fun a => ψ a) (fun ζ hζ k => ?_) zc.1.domRestrict
      (kf_cg o o1 (fun ζ hζ => ?_) zc.2.2.1) (fun k a ih => kf_cg o (kf_mul ih k) (fun ζ hζ => ?_) (zc.2.2.2 _ (x k).2 _ a.2).1) a,
      kf_ind hi hs o (fun a ζ => c ζ a) (fun a => c' a) (fun ζ hζ => (E ζ _ hζ).2.1) zc.2.1.domRestrict (kf_cg o o0 (fun ζ hζ => ?_) ?_)
      (fun k a ih => kf_cg o (kf_sub o (boundedTracesWithValue_koszulVector hα o hu i j k) (kf_sub o o0 (kf_mul ih k))) (fun ζ hζ => ?_) ?_) a⟩
    · simp only [coeff_smul, coeff_expSeries₂]
      exact (E ζ _ hζ).1.mul ((lc.pow k).mul continuous_const)
    · rw [(E ζ _ hζ).2.2.1, l0, expSeries_zero₃, one_smul]; rfl
    · rw [← dx ζ hζ, ((E ζ _ hζ).2.2.2.2 _ _).1, lm, expSeries_add₂, smul_mul_smul_comm]
    · have := ((E ζ _ hζ).2.2.2.2 1 1).2
      rw [(E ζ _ hζ).2.2.1, l0, expSeries_zero₃] at this
      simpa using this
    · have := (zc.2.2.2 1 (one_mem _) 1 (one_mem _)).2
      rw [zc.2.2.1] at this
      simpa using this
    · rw [((E ζ _ hζ).2.2.2.2 _ _).2, dx ζ hζ, ((E ζ _ hζ).2.2.2.1 k).2]
      simp
    · refine (zc.2.2.2 _ (x k).2 _ a.2).2.trans ?_
      rw [hx]; ring
  refine ⟨N, NO, fun ζ hζ k => ContinuousOn.mono (s := O.toSubgroup) (continuousOn_iff_continuous_domRestrict.2 (((E ζ _ hζ).2.1 k).congr fun a => ?_)) NO, fun γ hγ => ?_⟩
  · exact congrArg (coeff k) (congrFun (hF a) ζ).symm
  obtain ⟨a, ⟨a1, a2⟩, rfl⟩ := hN' γ hγ
  rw [hF]
  refine ⟨a1.le, (key 0 1 0 ⟨by simp, by simp⟩ ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (fun k => by simp [kv]) a).2.2.1, fun ζ hζ γ' hγ' => ?_, fun z ψ c' o zc hx => ?_⟩
  · obtain ⟨b, -, rfl⟩ := hN' γ' hγ'
    refine (congrFun (hF (a * b)) ζ).trans ?_
    rw [hF, ((E ζ _ hζ).2.2.2.2 a b).2, a2 ζ hζ, one_smul]
  · obtain ⟨k1, k2, k3⟩ := key z ψ c' o zc (congrFun hx) a
    refine ⟨?_, by simpa only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, add_zero, Function.comp_def] using k3.2 0⟩
    have := (k2.2 0).trans ((kf_sc o k1 (series_bounded_expSeries (u := l a) hp.out (padicComplex_norm_prime₂ p) (by positivity) (by rw [mul_assoc, ← pow_succ]; exact a1.le))
      (fun ζ hζ => by rw [a2 ζ hζ, one_smul, Pi.one_apply, mul_one])).2 0).symm
    simpa [mp_ex] using this

theorem lp_KF : W0 → PowerSeriesValueBounds → CocyclesWithGivenValues → KoszulCocycleTraces := fun _ _ _ => lp_KF'
end ProPGrothendieck.PadicSimpsonCocycles
