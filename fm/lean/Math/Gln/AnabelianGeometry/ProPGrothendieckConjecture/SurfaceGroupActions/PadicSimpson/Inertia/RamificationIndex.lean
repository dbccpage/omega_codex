import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.OpenCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolarPart

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {G Y ι : Type} [Group G] [MulAction G Y] {H N : Subgroup G} {r : ι → G}
theorem card_reps_orbit_eq_relIndex_stabilizer (h : IsCosetRepresentativeSystem₂ H N r) (le : N ≤ H) (y : Y) :
    Nat.card {q // ∃ g ∈ N, g • y = (r q)⁻¹ • y} = (N ⊓ MulAction.stabilizer G y).relIndex (H ⊓ MulAction.stabilizer G y) := by
  choose g gN gy using fun q : {q // ∃ g ∈ N, g • y = (r q)⁻¹ • y} => q.2
  have m : ∀ q, r q.1 * g q ∈ H ⊓ MulAction.stabilizer G y := fun q => ⟨mul_mem (h.1 _) (le (gN q)), by
    show (r q.1 * g q) • y = y
    rw [mul_smul, gy, smul_inv_smul]⟩
  refine Nat.card_eq_of_bijective (fun q => ((⟨_, m q⟩ : ↥(H ⊓ MulAction.stabilizer G y)) : _ ⧸ (N ⊓ MulAction.stabilizer G y).subgroupOf _)) ⟨fun q q' e => ?_, fun d => ?_⟩
  · have := (quotient_subgroupOf_eq_iff_inv_mul_mem.1 e).1
    refine Subtype.ext ((h.2 _ (h.1 q'.1)).unique ?_ (by simp))
    simpa [mul_assoc] using mul_mem (mul_mem (gN q) this) (inv_mem (gN q'))
  · obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨q, hq, -⟩ := h.2 d d.2.1
    have k : ∃ g ∈ N, g • y = (r q)⁻¹ • y := ⟨_, hq, by rw [mul_smul, show d.1 • y = y from d.2.2]⟩
    refine ⟨⟨q, k⟩, quotient_subgroupOf_eq_iff_inv_mul_mem.2 ⟨?_, (MulAction.stabilizer G y).mul_mem ((MulAction.stabilizer G y).inv_mem (m _).2) d.2.2⟩⟩
    simpa [mul_assoc] using mul_mem (inv_mem (gN ⟨q, k⟩)) hq
theorem exists_perm_reps_inv_mul_mem [Finite ι] (h : IsCosetRepresentativeSystem₂ H N r) {g : G} (hg : g ∈ H) : ∃ σ : ι ≃ ι, ∀ q, (r (σ q))⁻¹ * (g * r q) ∈ N := by
  choose σ hσ _ using fun q => h.2 _ (mul_mem hg (h.1 q))
  refine ⟨.ofBijective σ (Finite.injective_iff_bijective.1 fun q q' e => ?_), hσ⟩
  refine (h.2 _ (h.1 q')).unique ?_ (by simp)
  simpa [mul_assoc, e] using mul_mem (inv_mem (hσ q)) (hσ q')
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t w w' f : X.Ω} {B : Set (Qb p)} {V : X.ValuationRings}
theorem matrix_exp_eq_one_add_of_mul_self_eq_zero {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ_[p]) (h : E * E = 0) : exp E = 1 + E := by
  rw [exp_eq_tsum ℂ_[p]]
  beta_reduce
  rw [tsum_eq_sum (s := Finset.range 2) fun k m => ?_]
  · simp [Finset.sum_range_succ]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by simp at m; omega)
    rw [pow_add, sq, h, zero_mul, smul_zero]
theorem exists_unitriangular_pow_eq (l c l' : ℂ_[p]) (N : ℕ) : ∃ u, !![1, l, c; 0, 1, l'; 0, 0, 1] ^ N = !![1, N * l, N * c + l * u; 0, 1, N * l'; 0, 0, 1] := by
  induction N with
  | zero => exact ⟨0, by simp [Matrix.one_fin_three]⟩
  | succ N ih =>
    obtain ⟨u, e⟩ := ih
    refine ⟨u + N * l', ?_⟩
    rw [pow_succ, e, Matrix.mul_fin_three]
    push_cast
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem corner_eq_of_unitriangular_pow_eq_exp {l c l' u x y : ℂ_[p]} {N : ℕ} (n : N ≠ 0) (h : !![1, l, c; 0, 1, l'; 0, 0, 1] ^ N = exp ((N * u) • !![0, 0, x; 0, 0, y; 0, 0, 0])) : c = u * x := by
  obtain ⟨v, e⟩ := exists_unitriangular_pow_eq l c l' N
  rw [e, matrix_exp_eq_one_add_of_mul_self_eq_zero _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])] at h
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 0) 2
  simp [n] at h1 h2
  simpa [h1, n, mul_assoc] using h2
theorem eventually_mem_and_ev_mem_nhds (hw : Transcendental (Qb p) w) (hf : f ∈ (Qb p)⟮w⟯) (v : V ∈ X.PP w {0}) (m : f ∈ V) {U : Set (Qb p)} (u : U ∈ 𝓝 (X.ev V f)) :
    ∀ᶠ z in 𝓝 0, ∀ W ∈ X.PP w {z}, f ∈ W ∧ X.ev W f ∈ U := by
  obtain ⟨P, Q, q, c, rfl⟩ := exists_monic_coprime_aeval_div hw hf
  have n := denom_eval_ne_zero_of_mem_place hw v.1 v.2.1 q.ne_zero c m
  rw [(value_aeval_div v.1 v.2.1 P n).2] at u
  rw [show X.ev V w = 0 from v.2.2] at n u
  filter_upwards [(P.continuousAt.div Q.continuousAt n).preimage_mem_nhds u, Q.continuousAt.eventually_ne n] with z h k W ⟨a, b, (e : _ = _)⟩
  subst e
  exact ⟨(value_aeval_div a b P k).1, (value_aeval_div a b P k).2 ▸ h⟩
theorem isOpen_Z (c : AnnulusChart X) : IsOpen c.Z := by
  have : c.Z = (Metric.ball 0 ‖c.ϖ‖)ᶜ ∩ (Metric.closedBall 0 1 ∩ (fun z => Polynomial.aeval z c.g) ⁻¹' Metric.sphere 0 1) := by ext z; simp [AnnulusChart.Z]
  rw [this]
  exact (IsUltrametricDist.isClosed_ball _ _).isOpen_compl.inter ((IsUltrametricDist.isOpen_closedBall _ one_ne_zero).inter
    ((IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage c.g.continuous_aeval))
theorem ev_eq_of_mem_Y_of_notMem_Y0 {c : AnnulusChart X} {a : Qb p} (h : IsNearestPoint t B c a) (v : V ∈ c.Y) (n : V ∉ c.Y0) (m : t ∈ V) : X.ev V t = a := by
  have z : X.ev V (c.τ 0) = 0 := by_contra fun k => n ⟨v.1, v.2.1, v.2.2, k⟩
  obtain ⟨-, ⟨b, e | e⟩, -⟩ := h
  · rw [e, place_ev_add v.1 (c_mem_valuationSubring v.1 _) (mul_mem (c_mem_valuationSubring v.1 _) v.2.1), place_ev_c_mul v.1 _ v.2.1, z, placeValue_const v.1]; simp
  · have T0 : c.τ 0 ≠ 0 := fun k => c.tr (k ▸ isAlgebraic_zero)
    have := place_ev_mul v.1 (sub_mem m (c_mem_valuationSubring v.1 a)) v.2.1
    rw [show (t - X.c a) * c.τ 0 = X.c b by rw [e]; field_simp; ring, z, mul_zero, placeValue_const v.1] at this
    rw [e, this]; simp [placeValue_const v.1]
theorem transcendental_and_mem_adjoin_and_pm_smul (ht : Transcendental (Qb p) t) (h : IsParameterWithDlog t B V w w') : Transcendental (Qb p) w ∧ V ∈ X.PP w {0} ∧ V ∉ X.PP t Bᶜ ∧ X.PointwiseFixingSubgroup (insert w X.ConstantField₃) = X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ∧
    w ∈ (Qb p)⟮t⟯ ∧ w' ∈ (Qb p)⟮t⟯ ∧ (∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → t ∈ W → w' ∈ W) ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), IsParameterWithDlog t B (s • V) w w' := by
  have tm := mem_adjoin_simple_self (Qb p) t
  rcases h with ⟨v, rfl, rfl⟩ | ⟨v, n, rfl, rfl⟩
  · have k := sub_mem tm (IntermediateField.algebraMap_mem _ (X.ev V t))
    refine ⟨fun a => ht (by simpa [c_eq_algebraMap₂] using a.add (isAlgebraic_algebraMap (X.ev V t))), ⟨v.1, sub_mem v.2.1 (c_mem_valuationSubring v.1 _), ?_⟩, fun m => m.2.2 v.2.2, ?_, k, k,
      fun W a b => sub_mem b (c_mem_valuationSubring a _), fun s hs => .inl ⟨smul_mem_PP_of_mem_Fx_insert_Cs hs v, ?_, rfl⟩⟩
    · simp [place_ev_sub v.1 v.2.1 (c_mem_valuationSubring v.1 _), placeValue_const v.1]
    · ext s; simp only [mem_Fx_insert_Cs_iff, map_sub]; exact and_congr_left fun k => by simp [k]
    · rw [show X.ev (s • V) t = X.ev V t from (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {X.ev V t}) hs ⟨v.1, v.2.1, rfl⟩).2.2]
  · refine ⟨fun a => ht (by simpa using a.inv), ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v n⟩, fun m => n m.2.1, ?_, inv_mem tm, neg_mem tm, fun W _ b => neg_mem b, fun s hs => .inr ⟨Pl_smul_valuationSubring v s, ?_, rfl, rfl⟩⟩
    · ext s; simp [mem_Fx_insert_Cs_iff]
    · rwa [← (mem_Fx_insert_Cs_iff.1 hs).1, apply_mem_smul_valuationSubring_iff]
theorem div_sub_mem_and_norm_ev_le_one (ht : Transcendental (Qb p) t) {c : AnnulusChart X} {a : Qb p} (h : IsNearestPoint t B c a) (y : c.Y0 ⊆ X.PP t Bᶜ) (v : V ∈ c.Y) (k : IsParameterWithDlog t B V w w') :
    w' / (t - X.c a) ∈ V ∧ ‖X.ev V (w' / (t - X.c a))‖ ≤ 1 := by
  have n0 : t - X.c a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have t0 : t ≠ 0 := fun k => ht (k ▸ isAlgebraic_zero)
  rcases id k with ⟨u, rfl, rfl⟩ | ⟨u, n, rfl, rfl⟩
  · rw [ev_eq_of_mem_Y_of_notMem_Y0 h v (fun m => (transcendental_and_mem_adjoin_and_pm_smul ht k).2.2.1 (y m)) u.2.1, div_self n0, placeValue_one v.1]; simp
  · have m := mul_mem (c_mem_valuationSubring u a) (inv_mem_and_ev_inv_eq_zero_of_notMem u n).1
    have e : X.ev V (X.c a * t⁻¹ - 1) = -1 := by rw [place_ev_sub u m (one_mem _), place_ev_c_mul u _ (inv_mem_and_ev_inv_eq_zero_of_notMem u n).1, (inv_mem_and_ev_inv_eq_zero_of_notMem u n).2, placeValue_one u]; simp
    have := inv_mem_and_ev_inv u (sub_mem m (one_mem _)) (by simp [e])
    rw [e, show (X.c a * t⁻¹ - 1)⁻¹ = -t / (t - X.c a) by rw [← inv_div]; congr 1; field_simp; ring] at this
    exact ⟨this.1, by simp [this.2]⟩
theorem exists_kummer_ramification_relIndex (cg : InertiaGeneration) (hp : p ≠ 2) {M : IntermediateField (Qb p) X.Ω} (tM : t ∈ M) (ht : Transcendental (Qb p) t) (g : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup M)) (k : IsParameterWithDlog t B V w w') : ∃ e : ℕ,
    (∀ s (r : ℕ → X.Ω), IsCanonicalInertiaGenerator X M V s → r 0 = w → (∀ m, r (m + 1) ^ p = r m) → X.Km r s e) ∧
    (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V).relIndex (X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⊓ MulAction.stabilizer _ V) = e := by
  obtain ⟨hw, v, -, q, wm, -⟩ := transcendental_and_mem_adjoin_and_pm_smul ht k
  have wM : w ∈ M := adjoin_simple_le_iff.2 tM wm
  obtain ⟨⟨u, hu⟩, -, h⟩ := cg p X hp M t tM ht g V v.1
  obtain ⟨u0, h1, h2⟩ := h u hu
  obtain ⟨j, hj⟩ := h1 w wM fun k => hw (k ▸ isAlgebraic_zero)
  have l := (ev_eq_zero_iff_valuation_lt_one v.1 v.2.1).1 v.2.2
  rw [hj, zpow_lt_one_iff_right_of_lt_one₀ (zero_lt_iff.2 (by simpa using u0)) hu.2.1] at l
  lift j to ℕ using l.le
  obtain ⟨h3, h4⟩ := h2 w wM j (by simpa using hj)
  exact ⟨j, h3, q ▸ (h4 (by omega)).1⟩
end ProPGrothendieck.PadicSimpsonCocycles
