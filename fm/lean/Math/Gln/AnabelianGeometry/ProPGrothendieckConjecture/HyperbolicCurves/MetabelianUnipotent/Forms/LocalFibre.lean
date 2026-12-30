import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
def ctP (t u : X.Ω) (B B' : Set (Qb p)) (V : X.ValuationRings) : Prop := V ∈ X.PP u B'ᶜ ∧ ∃ μ ν : ℂ_[p], ∀ J J' n (ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → IsUnramifiedContinuousRep X u B' J' ρ →
  ∃ N, th X t ρ V = μ • N ∧ th X u ρ V = ν • N
variable (hp : p ≠ 2) {t u : X.Ω} {B B' : Set (Qb p)}
include hp
theorem ctP_of_chart {c c0 : AnnulusChart X} {z r b : Qb p} (hu : Transcendental (Qb p) u) (g : c.g = Polynomial.X) (e : t = X.c z + X.c r * c.τ 0) (e0 : u = X.c 0 + X.c b * c0.τ 0) (y0 : c0.Y0 ⊆ X.PP u B'ᶜ)
    (i0 : c.Y ⊆ c0.Y0) (om : c0.UnramifiedElements ⊆ c.UnramifiedElements) (W : c.Y) (w : W.1 ∈ X.PP t Bᶜ) (a0 : X.ev W t - z ≠ 0) : ctP t u B B' W := by
  have ck := circle_charts_with_derivation_of_base padicSimpson_w0
  obtain ⟨M⟩ := mo_holds₂ p X hp c
  obtain ⟨M0⟩ := mo_holds₂ p X hp c0
  obtain ⟨D, hD⟩ := (ck p X hp u hu).1
  obtain ⟨q, q1, q2, -, q4, q5, q6⟩ := re_res c0 c M0 M (i0.trans Y0_subset_Y) om
  obtain ⟨k, T, tT, fT, -, lv⟩ := (eventually_exists_finite_level M padicSimpson_w0 hp (Set.singleton_subset_iff.2 (om tau_zero_mem_Om)) (Set.finite_singleton _)).exists
  have g0 : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → s.1 ∈ c0.G := fun s hs => Fx_le_Fx_of_subset (tT.trans Set.subset_union_left) hs
  have nz : ∀ x : ℤ_[p], ‖M.k (zC p x)‖ ≤ ‖(x : ℚ_[p])‖ := fun x => by
    rw [← mul_one (M.k _), ← padicInt_smul_eq_k_zC_mul, norm_smul, norm_one_completion, mul_one]
  obtain ⟨v, β, -, -, hv⟩ := lv.add padicSimpson_h1 hp (fun s => M.k (zC p (c0.κ s))) 1 (fun s s' a a' => by
      have cs := Fx_le_Fx_of_subset Set.subset_union_right a
      rw [Subgroup.coe_mul, kummer_kappa_mul c0 (g0 s a) (g0 s' a'), chi_eq_one_of_mem_fixing cs, smul_k_eq_of_mem_fx_Cs M cs]; simp)
    (fun ε h => by
      obtain ⟨x, x1, x2⟩ := exists_norm_kummerCocycle_le_of_fixes ev_holds₂ hp c0 h
      exact ⟨{x}, Set.singleton_subset_iff.2 (om x1), Set.finite_singleton x, fun s a a' => (nz _).trans (x2 s (g0 s a) (mem_Fx_iff_forall_apply_eq.1 a' x rfl))⟩)
    fun s _ => (nz _).trans (c0.κ s).2
  let V : c0.Y := ⟨W.1, Y0_subset_Y (i0 W.2)⟩
  have a1 : ((X.ev W t - z : Qb p) : ℂ_[p]) ≠ 0 := (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 a0
  refine ⟨y0 (i0 W.2), ((X.ev W t - z : Qb p) : ℂ_[p])⁻¹ * M.e W β, (X.ev W (D (c0.τ 0) / c0.τ 0) : Qb p), fun J J' n ρ h h' => ?_⟩
  obtain ⟨d, η, S, fS, -, k⟩ := exists_unit_solvesRepEquation_near_one padicSimpson_areEdgeRepresentatives he_holds₂ hp h' M0 e0 y0
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 (d.isUnit.map (M0.e V).mapMatrix)).ne_zero
  have hm : (d.1 * η * d⁻¹.1).map (M0.e V) * d.1.map (M0.e V) = (d.1 * η).map (M0.e V) := by rw [← Matrix.map_mul]; simp
  refine ⟨(d.1 * η * d⁻¹.1).map (M0.e V), th_eq_of_hg hu_holds hp h w (((ck p X hp t h.1).2.2 c z r g e).2.2.2.2 M n ρ W _ ?_),
    th_eq_of_hg hu_holds hp h' (y0 (i0 W.2)) ⟨c0, M0, V, S, d, η, D, rfl, i0 W.2, fS, hD, ⟨0, b, .inl e0⟩, hd, by rw [smul_mul_assoc, hm], k⟩⟩
  have qe : ∀ y : Matrix (Fin n) (Fin n) M0.A, (y.map q).map (M.e W) = y.map (M0.e V) := fun y => by
    ext i j; exact q1 W _
  refine isChartSolution_of_kummerCocycle_change M ex_holds₂ ev_holds₂ hp t z ρ W _ (S ∪ T) (d.1.map q) (η.map q) v β (fun s => c0.κ s) (fS.union fT) (by rwa [qe]) ?_ fun s hs => ?_
  · rw [← Matrix.map_mul, qe, qe, smul_smul, mul_inv_cancel_left₀ a1, smul_mul_assoc, hm]
  have m := hu_sub Set.subset_union_right hs
  obtain ⟨h1, h2, h3⟩ := k ⟨s, g0 s m⟩ (hu_sub Set.subset_union_left hs)
  have qa : ∀ y : Matrix (Fin n) (Fin n) M0.A, (y.map q).map (s • ·) = (y.map ((⟨s, g0 s m⟩ : c0.G) • ·)).map q := fun y => by
    ext i j; exact (q5 ⟨s, g0 s m⟩ s rfl _).symm
  refine ⟨(hv s m).1, (hv s m).2, by rw [qa, h1], fun i j => (congrArg norm (q6 _ _).symm).trans_le ((q2 _).trans (h2 i j)), ?_⟩
  have := congrArg (·.map q) h3
  simp only [Matrix.map_mul] at this
  rw [matrix_exp_map_of_norm_le ex_holds₂ hp (chartRing_norm_one_le_one M0) (chartRing_norm_one_le_one M) q q2 (x := (c0.κ s : ℚ_[p]) • η) h2] at this
  rw [qa]
  convert this using 2
  · ext i j; exact (q4 _).symm
  · congr 1; ext i j; exact (q6 _ _).symm
theorem forms_near_vanishing_fibre {J : Subgroup X.Au} (h : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ju : J ≤ X.PointwiseFixingSubgroup {u}) (hu : Transcendental (Qb p) u) (fB : B'.Finite) {z : Qb p} (hz : ∀ V ∈ X.PP t {z}, u ∈ V ∧ X.ev V u = 0) :
    InfinitelyManyParameterValues X t B fun V => ctP t u B B' V := by
  have ck := circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t h.1
  obtain ⟨-, ne, fin⟩ := (ev_holds₂ p X hp).2 t h.1
  have nb : ∀ {E : Set (Qb p)} (x), E.Finite → ∀ᶠ y in 𝓝 x, y ≠ x → y ∉ E := fun {E} x f =>
    ((f.subset (Set.sdiff_subset (t := {x}))).isClosed.isOpen_compl.eventually_mem (by simp)).mono fun y a b c => a ⟨c, b⟩
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (nb 0 fB)
  obtain ⟨b, b0, b1⟩ := NormedField.exists_norm_lt (Qb p) e0
  rw [norm_pos_iff] at b0
  obtain ⟨τ, t0, t1⟩ := exists_rootTower (X.c b⁻¹ * u)
  have eu : u = X.c 0 + X.c b * τ 0 := by rw [t0, ← mul_assoc, ← map_mul, mul_inv_cancel₀ b0]; simp
  let c0 : AnnulusChart X := ⟨τ, fun a => hu (eu ▸ (isAlgebraic_algebraMap _).add ((isAlgebraic_algebraMap _).mul a)), t1, 1, le_rfl, 0, .inl rfl, 1,
    ⟨0, by simpa [Int.natCast_dvd_ofNat] using (Fact.out : p.Prime).ne_one⟩, fun a => (a rfl).elim⟩
  have y0 : c0.Y0 ⊆ X.PP u B'ᶜ := fun V v => by
    have a : X.ev V u = b * X.ev V (τ 0) := by rw [eu, map_zero, zero_add, place_ev_c_mul v.1 _ v.2.1]
    refine ⟨v.1, eu ▸ add_mem (c_mem_valuationSubring v.1 _) (mul_mem (c_mem_valuationSubring v.1 _) v.2.1), hε ?_ (a ▸ mul_ne_zero b0 v.2.2.2)⟩
    rw [dist_zero_right, a, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) v.2.2.1.2.1).trans_lt b1
  obtain ⟨V, v1, v2, rfl⟩ := (ne z).1
  have sm := eventually_norm_lt_one_of_vanishing_on_fibre h.1 v1 v2 (f := τ 0) fun s hs => by
    have a := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem hs) (show V ∈ X.PP t {X.ev V t} from ⟨v1, v2, rfl⟩)
    have m : τ 0 ∈ s⁻¹ • V := t0 ▸ mul_mem (c_mem_valuationSubring a.1 _) (hz _ a).1
    have := ev_smul_apply_of_fixes_c a.1 (mem_Fx_insert_Cs_iff.1 hs).2 m
    rw [smul_inv_smul] at this
    exact ⟨by simpa using mem_smul_valuationSubring_iff_inv_apply_mem.1 m, by rw [this, t0, place_ev_c_mul a.1 _ (hz _ a).1, (hz _ a).2, mul_zero]⟩
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 (sm.and ((nb _ h.2.1).and (nb _ (fin _ (bas_τ_ne c0 0)))))
  refine Set.Infinite.mono ?_ ((infinite_of_mem_nhds _ (Metric.ball_mem_nhds (X.ev V t) d0)).sdiff (Set.finite_singleton (X.ev V t)))
  rintro x ⟨x1, x2⟩
  have r0 : x - X.ev V t ≠ 0 := sub_ne_zero.2 x2
  obtain ⟨c, g, e⟩ := ck.2.1 (X.ev V t) _ r0
  obtain ⟨-, -, y, G, -⟩ := ck.2.2 c _ _ g e
  have k : ∀ U ∈ c.Y, U ∈ X.PP t Bᶜ ∧ U ∈ c0.Y0 := fun U m => by
    rw [y] at m
    have a : ‖X.ev U t - X.ev V t‖ = ‖x - X.ev V t‖ := m.2.2
    have n : X.ev U t ≠ X.ev V t := fun o => r0 (by rwa [o, sub_self, norm_zero, eq_comm, norm_eq_zero] at a)
    obtain ⟨a1, a2, a3⟩ := hδ (y := X.ev U t) (by rw [dist_eq_norm, a, ← dist_eq_norm]; exact x1)
    have o : U ∈ X.PP t {X.ev U t} := ⟨m.1, m.2.1, rfl⟩
    exact ⟨⟨m.1, m.2.1, a2 n⟩, m.1, (a1 U o).1, ⟨by simp [c0], (a1 U o).2.le, by simp [c0]⟩, ((valuation_eq_one_iff_mem_and_ev_ne_zero m.1).1 (not_not.1 (a3 n) U o)).2⟩
  obtain ⟨W, w1, w2, rfl⟩ := (ne x).1
  have m : W ∈ c.Y := y ▸ ⟨w1, w2, rfl⟩
  refine ⟨⟨W, (k W m).1⟩, ctP_of_chart hp hu g e eu y0 (fun U a => (k U a).2) (fun f hf U a s hs o => hf U (k U (Y0_subset_Y a)).2 s ?_ o) ⟨W, m⟩ (k W m).1 r0, rfl⟩
  have j := mem_Fx_iff_forall_apply_eq.1 (ju (h.2.2.2.2.2.2 U (k U (Y0_subset_Y a)).1 s (G.le (mem_fx_insert_tau_iff.1 hs)) o).1) u rfl
  exact mem_Fx_insert_Cs_iff.2 ⟨by change s (τ 0) = τ 0; rw [t0, map_mul, j, (mem_Fx_insert_Cs_iff.1 hs).2], (mem_Fx_insert_Cs_iff.1 hs).2⟩
end ProPGrothendieck.HyperbolicCurves
