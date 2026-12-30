import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.EndKummerBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {r : ℕ → X.Ω}
theorem exists_rational_approx_of_gf_of_w0 (w : W0) (hp : p ≠ 2) {c : AnnulusChart X} (M : CompletedChartRing c) {β : M.A} (hβ : ModelElementCondition c M β) {δ : ℝ} (d : 0 < δ) : ∃ f ∈ (Qb p)⟮c.τ 0⟯, f ∈ c.Rb ∧ ‖β - M.j f‖ ≤ δ := by
  obtain ⟨R, hR, h⟩ := (w.ti p X hp c M).1
  obtain ⟨h1, h2⟩ := h _ (c.G.subtype.comp ((X.PointwiseFixingSubgroup X.ConstantField₃).subgroupOf c.G).subtype) _ rfl (fun _ => rfl) rfl
  obtain ⟨y, ⟨m, k⟩, e⟩ := Metric.mem_closure_iff.1 ((w.cp p _ M.A h1.one h1.iso R _ _ _ _ _ _ h1 (hR ▸ M.de) h2).2 ⊤ (.inr (.inr rfl)) (show β ∈ _ from ⟨trivial, fun s _ => hβ s.1 s.2⟩)) δ d
  rw [hR] at m
  obtain ⟨f, hf, rfl⟩ := m
  refine ⟨f, (mem_adjoin_iff_fixed c.tr).2 fun s hs => ?_, hf, by rw [← dist_eq_norm]; exact e.le⟩
  obtain ⟨s1, s2⟩ := mem_fx_insert_tau_iff.1 hs
  exact boundedUnramifiedMap_inj M w.gm hp (boundedUnramifiedSubring_smul s1 hf) hf ((smul_j_eq_j_apply M ⟨s, s1⟩ hf).symm.trans (k ⟨⟨s, s1⟩, s2⟩ trivial))
theorem algebraMap_padicInt_mem_rb_and_j_eq {c : AnnulusChart X} (M : CompletedChartRing c) (x : ℤ_[p]) : algebraMap ℚ_[p] X.Ω x ∈ c.Rb ∧ M.j (algebraMap ℚ_[p] X.Ω x) = M.k (zC p x) := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) X.Ω]
  exact ⟨const_mem_Rb _, (boundedUnramifiedMap_c M _).trans (congrArg M.k (IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) ℂ_[p] _).symm)⟩
theorem norm_j_le_iff_forall_end (gm : MaximumPrinciple₂) (hp : p ≠ 2) {c : AnnulusChart X} (M : CompletedChartRing c) {f : X.Ω} (h : f ∈ c.Rb) {δ : ℝ} (d : 0 ≤ δ) : ‖M.j f‖ ≤ δ ↔ ∀ w, c.LiesOverEnd w → (w f : ℝ) ≤ δ := by
  rw [boundedUnramifiedMap_norm M h]
  exact ((gm p X hp c).1 f ⟨δ, d⟩).1.trans (and_iff_right fun V m => mem_valuationSubring_of_mem_Rb h ⟨V, m⟩)
theorem eventually_p_rpow_sub_le (K : ℝ) {δ : ℝ} (d : 0 < δ) : ∀ᶠ k : ℕ in atTop, (p : ℝ) ^ (K - k) ≤ δ := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : Tendsto (fun k : ℕ => (p : ℝ) ^ (K - k)) atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one _ p1).comp (tendsto_atBot_add_const_left _ K (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  exact this.eventually_le_const d
theorem exists_kummer_class_eq_coboundary_add_kappa (w : W0) (h1 : H1) (hp : p ≠ 2) {c : AnnulusChart X} (M : CompletedChartRing c) {a b : Qb p} (h : ∀ m, r (m + 1) ^ p = r m) (e : r 0 = X.c a + X.c b * c.τ 0) (n : r 0 ≠ 0) (i : (r 0)⁻¹ ∈ c.Rb) :
    ∃ u β : M.A, ModelElementCondition c M β ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → ∀ x : ℤ_[p], X.Km r s x → M.k (zC p x) = s • u - u + (c.κ s : ℚ_[p]) • β := by
  have ts := CompletedChartRing.IsAdmissibleChartRing.top M w.cp (w.ti p X hp c M).1 (c.G.subtype.comp ((X.PointwiseFixingSubgroup X.ConstantField₃).subgroupOf c.G).subtype) fun _ => rfl
  choose x hx using fun s : (X.PointwiseFixingSubgroup X.ConstantField₃).subgroupOf c.G => exists_kummer_exponent (s := s.1.1) h n (by rw [e, map_add, map_mul, mem_chartGroup_iff_fixes_coord.1 s.1.2, (mem_Fx_Cs_iff (s := s.1.1)).1 s.2, (mem_Fx_Cs_iff (s := s.1.1)).1 s.2])
  have ad : ∀ s t, x (s * t) = x s + x t := fun s t => kummer_exponent_unique₃ (root_tower_ne_zero h n) (hx _) (kummer_exponent_mul₂ s.2 (hx s) (hx t))
  have x1 : x 1 = 0 := by simpa using ad 1 1
  obtain ⟨u, β, -, -, k⟩ := (h1 p _ M.A _ _ _ _ _ hp ts).2 (fun s => M.k (zC p (x s))) 1
    (fun s t => by rw [ad, map_add, map_add]; exact congrArg _ (smul_k_eq_of_mem_fx_Cs M s.2 _).symm) (fun ε e0 => by
      obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p e0
      obtain ⟨U, u1, u2, u3⟩ := ((w.ku p X hp c).2.1 {r m} (Set.finite_singleton _)).1
      refine ⟨_, ⟨U, u3 (Set.singleton_subset_iff.2 (root_tower_mem_of_inv_mem w.ev hp h e n i m)), u2, rfl⟩, fun s hs => ?_⟩
      simp only [x1, map_zero, sub_zero, norm_k_eq, norm_zC₂]
      exact (norm_kummer_exponent_le (root_tower_ne_zero h n m) (hx s) (mem_Fx_iff_forall_apply_eq.1 hs _ (u1 rfl))).trans hm.le)
    fun s => by rw [norm_k_eq, norm_zC₂]; exact PadicInt.norm_le_one _
  exact ⟨u, β, fun s hs => (k ⟨s, hs⟩).1, fun s hs y hy => kummer_exponent_unique₃ (root_tower_ne_zero h n) (hx ⟨s, hs⟩) hy ▸ (k ⟨s, hs⟩).2⟩
theorem end_estimate_of_reduced_end_estimate : W0 → H1 → DLs → DL := by
  intro w h1 ds p _ X hp c M r a b h e n i
  obtain ⟨u, β, gf, k⟩ := exists_kummer_class_eq_coboundary_add_kappa w h1 hp M h e n i
  suffices β = M.j (X.c b * c.τ 0 / r 0) from ⟨u, this ▸ k⟩
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have g : X.c b * c.τ 0 / r 0 ∈ c.Rb := div_eq_mul_inv _ (r 0) ▸ (boundedUnramifiedSubring c).mul_mem ((boundedUnramifiedSubring c).mul_mem (const_mem_Rb b) tau_zero_mem_Rb) i
  have um : ∀ {x y : M.A} {δ : ℝ}, ‖x‖ ≤ δ → ‖y‖ ≤ δ → ‖x + y‖ ≤ δ := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ d => ?_))
  obtain ⟨f, -, f1, f2⟩ := exists_rational_approx_of_gf_of_w0 w hp M gf d
  rw [zero_add, ← sub_add_sub_cancel _ (M.j f), ← boundedUnramifiedMap_sub M f1 g]
  refine um f2 ((norm_j_le_iff_forall_end w.gm hp M ((boundedUnramifiedSubring c).sub_mem f1 g) d.le).2 fun v hv => ?_)
  obtain ⟨K, hK⟩ := end_kummer_valuation_bound ds hp h e n hv
  obtain ⟨l, l1, l2⟩ := ((eventually_p_rpow_sub_le (p := p) K d).and (eventually_p_rpow_sub_le (p := p) 0 d)).exists
  rw [zero_sub] at l2
  have l0 := Real.rpow_pos_of_pos p0 (-(l : ℝ))
  obtain ⟨q, q0, q1, q2⟩ := exists_rational_approx_of_gf_of_w0 w hp M gf l0
  obtain ⟨y, y1, y2⟩ := exists_mem_Rb_norm_sub_j_le M u l0
  have A : (v (f - q) : ℝ) ≤ δ := (norm_j_le_iff_forall_end w.gm hp M ((boundedUnramifiedSubring c).sub_mem f1 q1) d.le).1 (by
    rw [boundedUnramifiedMap_sub M f1 q1, ← sub_add_sub_cancel _ β]; exact um (by rwa [norm_sub_rev]) (q2.trans l2)) v hv
  have B := (hK y q l q0 fun s hs x hx => ?_).trans l1
  · rw [← sub_add_sub_cancel _ q]
    exact (NNReal.coe_le_coe.2 (v.map_add _ _)).trans (by rw [NNReal.coe_max]; exact max_le A B)
  obtain ⟨s1, s2⟩ := mem_fx_insert_tau_iff.1 hs
  have m1 := (boundedUnramifiedSubring c).sub_mem (boundedUnramifiedSubring_smul s1 y1) y1
  have m2 := (boundedUnramifiedSubring c).mul_mem (algebraMap_padicInt_mem_rb_and_j_eq M (c.κ s)).1 q1
  refine (norm_j_le_iff_forall_end w.gm hp M ((boundedUnramifiedSubring c).sub_mem (algebraMap_padicInt_mem_rb_and_j_eq M x).1 ((boundedUnramifiedSubring c).add_mem m1 m2)) l0.le).1 ?_ v hv
  rw [boundedUnramifiedMap_sub M (algebraMap_padicInt_mem_rb_and_j_eq M x).1 ((boundedUnramifiedSubring c).add_mem m1 m2), boundedUnramifiedMap_add M m1 m2, boundedUnramifiedMap_sub M (boundedUnramifiedSubring_smul s1 y1) y1, boundedUnramifiedMap_mul M (algebraMap_padicInt_mem_rb_and_j_eq M _).1 q1, (algebraMap_padicInt_mem_rb_and_j_eq M _).2, (algebraMap_padicInt_mem_rb_and_j_eq M _).2,
    k ⟨s, s1⟩ s2 x hx, padicInt_smul_eq_k_zC_mul, ← smul_j_eq_j_apply M ⟨s, s1⟩ y1,
    show ∀ a b c d a' b' d' : M.A, a - b + c * d - (a' - b' + c * d') = (a - a') + (b' - b) + c * (d - d') from fun _ _ _ _ _ _ _ => by ring, ← smul_sub]
  refine um (um (by rwa [norm_G_smul_eq]) (by rwa [norm_sub_rev])) ?_
  rw [norm_k_mul, norm_zC₂]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans q2
end ProPGrothendieck.PadicSimpsonCocycles
