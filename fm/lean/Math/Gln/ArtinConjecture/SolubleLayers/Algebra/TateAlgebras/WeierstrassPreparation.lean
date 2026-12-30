import Gln.ArtinConjecture.SolubleLayers.Algebra.TateAlgebras.GaussMaximumPrinciple
import Gln.ArtinConjecture.SolubleLayers.Algebra.TateAlgebras.Rueckert
noncomputable section
open Polynomial IsLocalRing Filter Topology
open scoped BoundedContinuousFunction
namespace ArtinSoluble.TateAlg
set_option linter.unusedSectionVars false

theorem exists_preimage {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [IsUltrametricDist E] [CompleteSpace E]
    (L : E →+ F) (hL : Continuous L) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (h : ∀ g, ∃ v, ‖v‖ ≤ ‖g‖ ∧ ‖g - L v‖ ≤ ρ * ‖g‖) (g : F) :
    ∃ v, ‖v‖ ≤ ‖g‖ ∧ L v = g := by
  choose v hv k using h
  let u : ℕ → F := Nat.rec g fun _ g => g - L (v g)
  have hu (n) : ‖u n‖ ≤ ρ ^ n * ‖g‖ := le_geom (u := (‖u ·‖)) h0 n fun _ _ => k _
  have geo := (summable_geometric_of_lt_one h0 h1).mul_right ‖g‖
  refine ⟨∑' n, v (u n), IsUltrametricDist.norm_tsum_le_of_forall_le fun n =>
    (hv _).trans ((hu n).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1.le))), ?_⟩
  refine (tendsto_nhds_unique (((geo.of_norm_bounded fun n => (hv _).trans (hu n)).hasSum.map L hL).tendsto_sum_nat.congr fun n => ?_)
    ((squeeze_zero_norm hu geo.tendsto_atTop_zero).const_sub g)).trans (sub_zero g)
  exact (Finset.sum_congr rfl fun i _ => (sub_sub_cancel (u i) _).symm).trans (Finset.sum_range_sub' u n)

variable {K Z A R : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K] {n N : ℕ}

section
variable [NormedCommRing A] [NormedAlgebra K A] [CompleteSpace A] [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
  {e : Z → A →ₐ[K] K} {x : Fin (n + 1) → A} {y : Fin n → R} {j : R →ₐ[K] A} (h : Gen e x) (h' : Gen (fun z => (e z).comp j) y)
  (hy : ∀ i, j (y i) = x i.succ - x 0 ^ N ^ (i.1 + 1)) {W : (MvPolynomial (Fin n) (O K))[X]} {f : A}

variable (j y) in
def val (t : A) : (MvPolynomial (Fin n) (O K))[X] →+* A := eval₂RingHom ((j : R →+* A).comp (MvPolynomial.aeval y).toRingHom) t

include hy
theorem val_shear (Q : MvPolynomial (Fin (n + 1)) (O K)) : val y j (x 0) (shear N Q) = MvPolynomial.aeval x Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [val]
  | add P Q h k => simp [h, k]
  | mul_X P i h => simp only [map_mul, h]; cases i using Fin.cases <;> simp [shear, val, hy]

include h h'

theorem division (hW : W.Monic) (hf : ‖f - val y j (x 0) W‖ < 1) (g : A) :
    ∃ (q : A) (r : R[X]), ‖q‖ ≤ ‖g‖ ∧ (∀ i, ‖r.coeff i‖ ≤ ‖g‖) ∧ r.degree < W.degree ∧ q * f + eval₂ j (x 0) r = g := by
  have := h.ultra; have := h'.ultra
  obtain ⟨ρ, hρ, h1⟩ := exists_between hf
  have h0 := (norm_nonneg _).trans_lt hρ
  have hj : Continuous j := AddMonoidHomClass.continuous_of_bound j 1 fun a => by rw [one_mul]; exact h.sup.2 (h'.le · a)
  have : IsUltrametricDist (A × (Fin W.natDegree → R)) := ⟨fun a b c =>
    (max_le_max (dist_triangle_max a.1 b.1 c.1) (dist_triangle_max a.2 b.2 c.2)).trans (max_max_max_comm _ _ _ _).le⟩
  let L : A × (Fin W.natDegree → R) →ₗ[K] A := ⟨⟨fun v => v.1 * f + ∑ i, j (v.2 i) * x 0 ^ i.1, fun _ _ => by
    simp [add_mul, Finset.sum_add_distrib, add_add_add_comm]⟩, fun _ _ => by simp [Finset.smul_sum]⟩
  have hL (v) : L v = v.1 * f + ∑ i, j (v.2 i) * x 0 ^ i.1 := rfl
  have hd := degree_eq_natDegree hW.ne_zero
  obtain ⟨v, hv, k⟩ := exists_preimage L.toAddMonoidHom (.congr (by fun_prop) fun v => (hL v).symm) h0.le h1 (fun g => by
    obtain rfl | hg := eq_or_ne g 0
    · exact ⟨0, by simp⟩
    obtain ⟨c, Q, -, hc, k⟩ := h.approx hg (mul_pos h0 (norm_pos_iff.2 hg))
    rw [← val_shear hy] at k
    generalize shear N Q = P at k
    have hq : ‖val y j (x 0) (P /ₘ W)‖ ≤ 1 := h.sup.2 fun z => by
      rw [← mem_O, val, coe_eval₂RingHom, eval₂_eq_sum_range, map_sum]
      exact sum_mem fun i _ => by rw [map_mul, map_pow]; exact mul_mem (h'.sup.1 (h'.norm_le _) z) (pow_mem (h.le_one _ _) _)
    refine ⟨c • (val y j (x 0) (P /ₘ W), fun i : Fin W.natDegree => MvPolynomial.aeval y ((P %ₘ W).coeff i)), ?_, ?_⟩
    · rw [norm_smul, hc]
      exact mul_le_of_le_one_right (norm_nonneg _) (max_le hq ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => h'.norm_le _))
    have : val y j (x 0) (P %ₘ W) = ∑ i : Fin W.natDegree, j (MvPolynomial.aeval y ((P %ₘ W).coeff i)) * x 0 ^ i.1 := by
      conv_lhs => rw [← sum_modByMonic_coeff hW hd.le, map_sum]
      simp [val]
    have k' : ‖c • (val y j (x 0) (P /ₘ W) * -(f - val y j (x 0) W))‖ ≤ ρ * ‖g‖ := by
      grw [norm_smul, hc, norm_mul_le, norm_neg, hq, hρ, one_mul, mul_comm]
    refine le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le k.le k'))
    rw [LinearMap.toAddMonoidHom_coe, map_smul, hL, ← this]
    simp only [modByMonic_eq_sub_mul_div, map_sub, map_mul, Algebra.smul_def]; ring) g
  refine ⟨v.1, ∑ i, C (v.2 i) * X ^ i.1, (norm_fst_le v).trans hv, fun m => ?_, (degree_sum_fin_lt _).trans_eq hd.symm, ?_⟩
  · rw [finset_sum_coeff]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    exacts [(norm_le_pi_norm _ i).trans ((norm_snd_le v).trans hv), by simp]
  · simpa [eval₂_finset_sum, hL] using k

theorem preparation (hW : W.Monic) (hf : ‖f - val y j (x 0) W‖ < 1) :
    ∃ ω, IsWeierstrassPolynomial₂ e (fun z => (e z).comp j) (eval₂RingHom j (x 0)) ω ∧ Associated f (eval₂ j (x 0) ω) := by
  have := h'.isDomain
  obtain ⟨q, r, hq, hr, d, k⟩ := division h h' hy hW hf (f - val y j (x 0) W)
  let ω := W.map (MvPolynomial.aeval y).toRingHom + r
  have hω : ω.Monic := (hW.map _).add_of_left (by rwa [hW.degree_map])
  have as : Associated f (eval₂ j (x 0) ω) := ⟨.oneSub q (hq.trans_lt hf), by
    rw [eval₂_add, eval₂_map]
    show f * (1 - q) = val y j (x 0) W + _
    linear_combination -k⟩
  refine ⟨ω, ⟨hω, fun g => ?_, fun w t ht => ?_⟩, as⟩
  · obtain ⟨u, hu⟩ := as.symm.dvd
    obtain ⟨q, r, -, -, -, k⟩ := division h h' hy hW hf g
    exact ⟨q * u, r, by rw [coe_eval₂RingHom]; linear_combination q * hu - k⟩
  let s : O K := ⟨t, norm_root (hω.map ((e w).comp j : R →+* K)) (fun i => by
    rw [coeff_map, coeff_add, coeff_map, map_add, ← mem_O]
    exact add_mem (h'.sup.1 (h'.norm_le _) w) (h'.sup.1 ((hr i).trans hf.le) w)) ((eval_map _ _).trans ht)⟩
  obtain ⟨z, hz⟩ := h.onto (Fin.cons s fun i => ⟨_, h'.le_one w i⟩ + s ^ N ^ (i.1 + 1))
  have c (z) : Continuous ((e z).comp j) := AddMonoidHomClass.continuous_of_bound _ 1 fun a => by rw [one_mul]; exact h'.le z a
  have : ((e z).comp j).comp (MvPolynomial.aeval y) = ((e w).comp j).comp (MvPolynomial.aeval y) :=
    MvPolynomial.algHom_ext fun i => by simp [hy, hz]
  refine ⟨z, fun P => (hom_eval₂ P _ (e z : A →+* K) _).trans (congrArg₂ (eval₂ · · P) ?_ (hz 0))⟩
  exact DFunLike.ext' (h'.dense.equalizer (c z) (c w) (congrArg DFunLike.coe this))

end

variable [CompleteSpace K]

theorem exists_closure [NormedCommRing A] [NormedAlgebra K A] [CompleteSpace A] (x : Fin n → A) :
    ∃ (R : Subalgebra K A) (y : Fin n → R), CompleteSpace R ∧ (∀ i, (y i).1 = x i) ∧ DenseRange (MvPolynomial.aeval (R := K) y) := by
  obtain ⟨R, hR⟩ : ∃ R : Subalgebra K A, (R : Set A) = closure (Set.range (MvPolynomial.aeval (R := K) x)) :=
    ⟨(MvPolynomial.aeval (R := K) x).range.topologicalClosure, rfl⟩
  let y i : R := ⟨x i, hR.ge (subset_closure ⟨.X i, by simp⟩)⟩
  refine ⟨R, y, IsClosed.completeSpace_coe (s := (R : Set A)) (hs := hR ▸ isClosed_closure), fun _ => rfl,
    Subtype.dense_iff.2 (hR.le.trans (closure_mono ?_))⟩
  rintro _ ⟨P, rfl⟩
  exact ⟨_, ⟨P, rfl⟩, MvPolynomial.comp_aeval_apply y R.val P⟩

theorem Gen.good [NormedCommRing A] [NormedAlgebra K A] [CompleteSpace A] {e : Z → A →ₐ[K] K} {x : Fin n → A} (h : Gen e x) : Good e := by
  induction n generalizing A with
  | zero =>
    have := h.isDomain
    refine .of_surjective h.nonempty.some fun f => h.dense.induction_on f
      (LinearMap.range (Algebra.linearMap K A)).closed_of_finiteDimensional fun P => ?_
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective _ P
    exact ⟨c, by simp⟩
  | succ n ih =>
  have := h.isDomain; have := h.ultra
  refine .good_of_weierstrassPreparation h.exists_ne fun f hf => ?_
  obtain ⟨c, Q, hQ, hc, k⟩ := h.approx hf (norm_pos_iff.2 hf)
  obtain ⟨N, u, hu⟩ := exists_shear hQ
  obtain ⟨u, rfl⟩ := residue_surjective u
  have u0 : u.1 ≠ 0 := fun n => by simp [show u = 0 from Subtype.ext n] at hu
  have c0 : c ≠ 0 := by rwa [← norm_pos_iff, hc, norm_pos_iff]
  rw [← MvPolynomial.map_C, ← map_mul, ← map_shear, MvPolynomial.C_mul'] at hu
  obtain ⟨W, eW, -, hW⟩ := lifts_and_degree_eq_and_monic ((mem_lifts _).2 ⟨_, rfl⟩) hu
  obtain ⟨R, y, _, hy, h'⟩ : ∃ (R : Subalgebra K A) (y : Fin n → R), CompleteSpace R ∧
      (∀ i, R.val (y i) = x i.succ - x 0 ^ N ^ (i.1 + 1)) ∧ Gen (fun z => (e z).comp R.val) y := by
    obtain ⟨R, y, c, hy, d⟩ := exists_closure (K := K) fun i : Fin n => x i.succ - x 0 ^ N ^ (i.1 + 1)
    refine ⟨R, y, c, hy, h.sup, fun z i => ?_, fun t => ?_, d⟩
    · simpa [hy] using sub_mem (h.le_one z _) (pow_mem (h.le_one z _) _)
    · exact (h.onto (Fin.cons 1 (t + 1))).imp fun z hz i => by simp [hy, hz]
  have k1 : ‖val y R.val (x 0) (shear N (u • Q) - W)‖ < 1 := by
    rw [val, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine norm_sum_lt fun i => (norm_mul_le _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
      (h'.norm_lt ?_) (by simpa using h.norm_le (.X 0 ^ i)))
    rw [← coeff_map, Polynomial.map_sub, eW, sub_self, coeff_zero]
  have k2 : ‖(u.1 / c) • (f - c • MvPolynomial.aeval x Q)‖ < 1 := by
    rw [norm_smul, norm_div, div_mul_eq_mul_div, hc, div_lt_one (norm_pos_iff.2 hf)]
    exact (mul_le_of_le_one_left (norm_nonneg _) u.2).trans_lt k
  obtain ⟨ω, hω, as⟩ := preparation h h' hy hW (f := (u.1 / c) • f) <| by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt k2 k1)
    rwa [map_sub, val_shear hy, map_smul, smul_sub, smul_smul, div_mul_cancel₀ _ c0, Subring.smul_def, sub_add_sub_cancel] at this
  rw [Algebra.smul_def, associated_isUnit_mul_left_iff ((div_ne_zero u0 c0).isUnit.map _)] at as
  exact ⟨R, _, _, ω, ih h', hω, as⟩

theorem main [CommRing A] [Algebra K A] (e : Z → A →ₐ[K] K) (x : Fin n → A) (ext : ∀ f, (∀ z, e z f = 0) → f = 0)
    (bdd : ∀ f, ∃ B : ℝ, ∀ z, ‖e z f‖ ≤ B) (le_one : ∀ z i, ‖e z (x i)‖ ≤ 1)
    (onto : ∀ t : Fin n → K, (∀ i, ‖t i‖ ≤ 1) → ∃ z, ∀ i, e z (x i) = t i)
    (dense : ∀ f, ∀ ε > 0, ∃ P : MvPolynomial (Fin n) K, ∀ z, ‖e z f - e z (P.aeval x)‖ ≤ ε)
    (closed : ∀ F : Z → K, (∀ ε > 0, ∃ f, ∀ z, ‖F z - e z f‖ ≤ ε) → ∃ f, ∀ z, e z f = F z) :
    Good e ∧ (∀ {ι : Type} [Finite ι] (f : ι → A), ∃ z, ∀ i w, ‖e w (f i)‖ ≤ ‖e z (f i)‖) ∧
      ∀ (f : A) (B : ℝ), (∀ z, ‖e z f‖ ≤ B) → ∀ z w, ∀ δ > 0, (∀ i, ‖e z (x i) - e w (x i)‖ ≤ δ) → ‖e z f - e w f‖ ≤ B * δ := by
  letI : TopologicalSpace Z := ⊥
  have : DiscreteTopology Z := ⟨rfl⟩
  have := (onto 0 (by simp)).nonempty
  let φ : A →ₐ[K] Z →ᵇ K :=
    { toFun f := .ofNormedAddCommGroupDiscrete (e · f) _ (bdd f).choose_spec
      map_one' := DFunLike.ext _ _ fun z => map_one (e z)
      map_zero' := DFunLike.ext _ _ fun z => map_zero (e z)
      map_mul' _ _ := DFunLike.ext _ _ fun z => map_mul (e z) _ _
      map_add' _ _ := DFunLike.ext _ _ fun z => map_add (e z) _ _
      commutes' _ := DFunLike.ext _ _ fun z => (e z).commutes _ }
  letI := NormedCommRing.induced _ _ φ ((injective_iff_map_eq_zero φ).2 fun f h => ext f (DFunLike.congr_fun h))
  letI := NormedAlgebra.induced K _ _ φ
  have sup {f : A} {ε} : ‖f‖ ≤ ε ↔ ∀ z, ‖e z f‖ ≤ ε := BoundedContinuousFunction.norm_le_of_nonempty (f := φ f)
  have : CompleteSpace A := (AddMonoidHomClass.isometry_of_norm φ fun _ => rfl).isUniformInducing.completeSpace <|
    IsClosed.isComplete <| isClosed_of_closure_subset fun F hF => (closed F fun ε hε =>
      (Metric.mem_closure_range_iff.1 hF ε hε).imp fun f hf z =>
        (dist_eq_norm _ _).ge.trans ((BoundedContinuousFunction.dist_coe_le_dist z).trans hf.le)).imp fun _ => DFunLike.ext _ _
  have h : Gen e x := ⟨sup, le_one, fun t => onto _ fun i => (t i).2, Metric.denseRange_iff.2 fun f ε hε =>
    (dense f _ (half_pos hε)).imp fun P hP => (dist_eq_norm _ _).trans_lt ((sup.2 (by simpa using hP)).trans_lt (half_lt_self hε))⟩
  exact ⟨h.good, fun f => (h.exists_max f).imp fun z hz i w => (h.le w _).trans (hz i).ge,
    fun f B hB z w δ hδ k => (h.lipschitz f hδ k).trans (mul_le_mul_of_nonneg_right (sup.2 hB) hδ.le)⟩

end ArtinSoluble.TateAlg
