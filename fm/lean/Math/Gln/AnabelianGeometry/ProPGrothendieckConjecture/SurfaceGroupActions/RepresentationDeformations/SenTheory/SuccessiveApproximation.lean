import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.AlgebraicClosureDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.CyclotomicNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.RankThreeLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Level

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter NormedSpace Polynomial
open scoped Topology

theorem exists_invariant_polynomial_eval_eq {G E : Type*} [Group G] [Field E] [MulSemiringAction G E] (z x : E) (hf : (MulAction.orbit G z).Finite)
    (h : ∀ s : G, s • z = z → s • x = x) : ∃ P : E[X], P.degree < (MulAction.orbit G z).ncard ∧ P.eval z = x ∧ ∀ (s : G) i, s • P.coeff i = P.coeff i := by
  classical
  have hv : ∀ w, ∃ v, ∀ s : G, s • z = w → v = s • x := fun w => by
    by_cases hw : ∃ s : G, s • z = w
    · obtain ⟨s, rfl⟩ := hw
      refine ⟨s • x, fun t ht => ?_⟩
      have := h (s⁻¹ * t) (by rw [mul_smul, ht, inv_smul_smul])
      rw [mul_smul, inv_smul_eq_iff] at this
      exact this.symm
    · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ hw⟩
  choose v hv using hv
  have hd := Lagrange.degree_interpolate_lt (s := hf.toFinset) (v := id) v (Set.injOn_id _)
  set P := Lagrange.interpolate hf.toFinset id v
  have he : ∀ s : G, P.eval (s • z) = s • x := fun s =>
    (Lagrange.eval_interpolate_at_node (s := hf.toFinset) (v := id) v (Set.injOn_id _) (hf.mem_toFinset.2 ⟨s, rfl⟩)).trans (hv _ s rfl)
  refine ⟨P, by rwa [Set.ncard_eq_toFinset_card _ hf], by simpa using he 1, fun s i => ?_⟩
  have : P.map (MulSemiringAction.toRingHom G E s) = P := by
    refine eq_of_degrees_lt_of_eval_finset_eq hf.toFinset (by rwa [degree_map]) hd fun w hw => ?_
    obtain ⟨t, rfl⟩ := hf.mem_toFinset.1 hw
    have e : t • z = MulSemiringAction.toRingHom G E s ((s⁻¹ * t) • z) := by simp [mul_smul]
    show eval (t • z) _ = eval (t • z) _
    rw [he, e, eval_map, eval₂_hom, he]
    simp [mul_smul]
  simpa using congrArg (coeff · i) this

theorem exists_fixed_norm_eq_pow_index {G E : Type*} [Group G] [NormedField E] [MulSemiringAction G E] (hi : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) (x : E)
    (h : (MulAction.stabilizer G x).index ≠ 0) : ∃ y : E, (∀ s : G, s • y = y) ∧ ‖y‖ = ‖x‖ ^ (MulAction.stabilizer G x).index := by
  have := Subgroup.fintypeOfIndexNeZero h
  refine ⟨∏ q : G ⧸ MulAction.stabilizer G x, MulAction.ofQuotientStabilizer G x q, fun s => ?_, ?_⟩
  · rw [Finset.smul_prod']
    simp only [← MulAction.ofQuotientStabilizer_smul]
    exact Equiv.prod_comp (MulAction.toPerm s) _
  · rw [norm_prod, Finset.prod_congr rfl (g := fun _ => ‖x‖), Finset.prod_const, Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card]
    intro q _
    induction q using QuotientGroup.induction_on with
    | H g => rw [MulAction.ofQuotientStabilizer_mk, hi]

theorem exists_preimage_norm_le_of_approximation {V E : Type*} [NormedAddCommGroup V] [CompleteSpace V] [IsUltrametricDist V] [NormedAddCommGroup E] (W : AddSubgroup V) (hW : IsClosed (W : Set V))
    (φ : V →+ E) (hφ : Continuous φ) (F : Set E) (C θ : ℝ) (hC : 0 ≤ C) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (h : ∀ f ∈ F, ∃ w ∈ W, ‖w‖ ≤ C * ‖f‖ ∧ f - φ w ∈ F ∧ ‖f - φ w‖ ≤ θ * ‖f‖) : ∀ f ∈ F, ∃ w ∈ W, ‖w‖ ≤ C * ‖f‖ ∧ f = φ w := by
  choose! w hw using h
  intro f hf
  let g : ℕ → E := fun n => (fun u => u - φ (w u))^[n] f
  have gs : ∀ n, g (n + 1) = g n - φ (w (g n)) := fun n => Function.iterate_succ_apply' _ _ _
  have hg : ∀ n, g n ∈ F ∧ ‖g n‖ ≤ ‖f‖ * θ ^ n ∧ g n = f - φ (∑ i ∈ Finset.range n, w (g i)) := fun n => by
    induction n with
    | zero => simp [g, hf]
    | succ n ih =>
      obtain ⟨a, b, c⟩ := ih
      refine ⟨gs n ▸ (hw _ a).2.2.1, ?_, ?_⟩
      · rw [gs]
        refine (hw _ a).2.2.2.trans ((mul_le_mul_of_nonneg_left b h0).trans_eq (by ring))
      · rw [Finset.sum_range_succ, map_add, ← sub_sub, ← c, gs]
  have hb : ∀ n, ‖w (g n)‖ ≤ C * ‖f‖ * θ ^ n := fun n => (hw _ (hg n).1).2.1.trans ((mul_le_mul_of_nonneg_left (hg n).2.1 hC).trans_eq (by ring))
  have hs : Summable fun n => w (g n) := Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left _) hb
  have ht := hs.hasSum.tendsto_sum_nat
  refine ⟨_, hW.mem_of_tendsto ht (Eventually.of_forall fun n => W.sum_mem fun i _ => (hw _ (hg i).1).1), ?_, ?_⟩
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (hb n).trans ?_
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1.le)
  · have t1 : Tendsto g atTop (𝓝 0) := squeeze_zero_norm (fun n => (hg n).2.1) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul ‖f‖)
    have t2 : Tendsto g atTop (𝓝 (f - φ (∑' n, w (g n)))) := ((hφ.tendsto _).comp ht).const_sub f |>.congr fun n => (hg n).2.2.symm
    exact sub_eq_zero.1 (tendsto_nhds_unique t2 t1)

variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_norm_eq_zpow_of_inertia_fixed (x : ℂ_[p]) (h0 : x ≠ 0) (h : ∀ s : padicInertiaSubgroup p, s • x = x) : ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n := by
  obtain ⟨y, hy, hn⟩ := ProPGrothendieck.SenTheoryCharts.exists_algebraic_approx_fixed_by_stabilizer x ‖x‖ (norm_pos_iff.2 h0)
  have e : ‖(y : ℂ_[p])‖ = ‖x‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -(x - y)) (by rw [norm_neg]; exact hn.ne')
    rw [norm_neg, max_eq_left hn.le] at this
    simpa using this
  rw [← e, PadicComplex.norm_extends]
  refine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p) y ?_ ?_
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (maxUnramified p)]
    exact fun s => hy s (h s)
  · rintro rfl
    exact h0 (by simpa using e.symm)

theorem norm_primitiveRoot_sub_one₂ {μ : ℂ_[p]} {k : ℕ} (h : IsPrimitiveRoot μ (p ^ (k + 1))) : ‖μ - 1‖ = (p : ℝ) ^ (-1 / ((p : ℝ) ^ k * (p - 1))) := by
  obtain ⟨a, rfl, -⟩ := exists_padicAlgCl_coe_eq_of_pow_prime_pow_eq_one _ μ h.pow_eq_one
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h' : IsPrimitiveRoot a (p ^ (k + 1)) := IsPrimitiveRoot.of_map_of_injective (f := algebraMap _ ℂ_[p]) h (RingHom.injective _)
  have := ProPGrothendieck.SenTheoryCharts.norm_primitiveRoot_sub_one_pow₂ (by omega) h'
  have e : ‖(a : ℂ_[p]) - 1‖ = ‖a - 1‖ := by
    rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, PadicComplex.coe_eq, map_sub, map_one]
  have n0 : p ^ k * (p - 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (by have := hp.out.two_le; omega)
  rw [Nat.add_sub_cancel] at this
  rw [e, ← Real.pow_rpow_inv_natCast (norm_nonneg (a - 1)) n0, this, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  rw [Nat.cast_mul, Nat.cast_pred hp.out.pos, Nat.cast_pow, neg_div, one_div]

theorem exists_cyclotomicChar_eq_one_add (T : Subgroup (padicInertiaSubgroup p)) (h : ¬ p ∣ T.index) : ∃ γ : T, (cH γ : ℤ_[p]) = 1 + p := by
  have hd := Subgroup.index_map_dvd T (f := inertiaCyclotomicChar p) (AbsoluteGrothendieck.FreeProPHodgeTateWeights.inertiaCyclotomicChar_surjective p)
  set e := (T.map (inertiaCyclotomicChar p)).index with he
  have h1 : ‖(e : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h' => h (h'.trans hd))
  have e0 : e ≠ 0 := by rintro h'; simp [h'] at h1
  let F : ℤ_[p][X] := (Polynomial.X : ℤ_[p][X]) ^ e - Polynomial.C (1 + p : ℤ_[p])
  have F1 : ∀ z : ℤ_[p], aeval z F = z ^ e - (1 + p) := fun z => by rw [map_sub, map_pow, aeval_X, aeval_C]; rfl
  have F2 : ‖aeval (1 : ℤ_[p]) F.derivative‖ = 1 := by
    rw [derivative_sub, derivative_C, derivative_X_pow, sub_zero, map_mul, map_pow, aeval_X, aeval_C, one_pow, mul_one]; exact h1
  obtain ⟨z, hz, hz1, -⟩ := hensels_lemma (p := p) (F := F) (a := 1) (by
    rw [F1, F2]
    simpa using inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt))
  have hz' : z ^ e = 1 + p := sub_eq_zero.1 ((F1 z).symm.trans hz)
  have hu : IsUnit z := by
    rw [PadicInt.isUnit_iff]
    have : ‖z - 1‖ < 1 := F2 ▸ hz1
    have h2 := PadicInt.norm_add_eq_max_of_ne (q := z - 1) (r := 1) (by simpa using this.ne)
    simpa [this.le] using h2
  obtain ⟨s, hs, e⟩ := (T.map (inertiaCyclotomicChar p)).pow_index_mem hu.unit
  exact ⟨⟨s, hs⟩, by simp [cH, e, ← he, hz']⟩
end ProPGrothendieck.SurfaceGroupOuterActions.C
