import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.LevelUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.FirstCohomology

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem sum_quotient_out_mul_left₅ {G A : Type*} [Group G] [AddCommMonoid A] (N : Subgroup G) [Fintype (G ⧸ N)] (F : G → A) (h : ∀ s, ∀ n ∈ N, F (s * n) = F s) (s : G) :
    ∑ q : G ⧸ N, F (s * q.out) = ∑ q : G ⧸ N, F q.out :=
  Fintype.sum_equiv (MulAction.toPerm s) _ _ fun q => by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N (s * q.out)
    rw [← h _ n n.2, ← e, MulAction.toPerm_apply, ← smul_eq_mul, MulAction.Quotient.coe_smul_out]
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c)
theorem exists_finite_norm_smul_sub_le (a : M.A) {ε : ℝ} (h : 0 < ε) : ∃ U ⊆ c.UnramifiedElements, U.Finite ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup U → ‖s • a - a‖ ≤ ε := by
  obtain ⟨f, hf, b⟩ := exists_mem_Rb_norm_sub_j_le M a h
  refine ⟨{f}, Set.singleton_subset_iff.2 hf.1, Set.finite_singleton f, fun s hs => ?_⟩
  rw [show s • a - a = s • (a - M.j f) - (a - M.j f) by rw [smul_sub, smul_j_eq_j_apply M s hf, mem_Fx_iff_forall_apply_eq.1 hs f rfl]; abel]
  exact (h1_sub _ _).trans (by rwa [norm_G_smul_eq, max_self])
variable (w : W0) (hp : p ≠ 2)
include w hp
theorem exists_rational_approx_of_gf (a : M.A) (δ : ℝ) (d : 0 < δ) (h : ModelElementCondition c M a) : ∃ f ∈ (Qb p)⟮c.τ 0⟯, f ∈ c.Rb ∧ ‖a - M.j f‖ ≤ δ := by
  obtain ⟨f, hf, fx, b⟩ := (level_empty_zero M w hp).near (a := a) (by simpa [ModelElementCondition] using h) d
  exact ⟨f, (mem_adjoin_iff_fixed c.tr).2 fun s hs => fx s (mem_fx_insert_tau_iff.1 hs).1 (by simpa using (mem_fx_insert_tau_iff.1 hs).2), hf, b⟩
theorem eq_zero_of_smul_sub_eq_kappa_smul {a β : M.A} (b : ModelElementCondition c M β) (q : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → s • a - a = (c.κ s : ℚ_[p]) • β) : β = 0 :=
  (level_empty_zero M w hp).uniq h1_holds hp (a := a) fun s hs => ⟨b s (by simpa using hs), q s (by simpa using hs)⟩
theorem exists_small_coboundary_add_kappa_smul (u : c.G → M.A) (δ : ℝ) (co : ∀ s t : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → t.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → u (s * t) = u s + s • u t)
    (cn : ∀ ε > 0, ∃ U ⊆ c.UnramifiedElements, U.Finite ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → s.1 ∈ X.PointwiseFixingSubgroup U → ‖u s‖ ≤ ε) (b : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → ‖u s‖ ≤ δ) :
    ∃ a β, ‖a‖ ≤ p ^ 6 * δ ∧ ‖β‖ ≤ p ^ 6 * δ ∧ ModelElementCondition c M β ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → u s = s • a - a + (c.κ s : ℚ_[p]) • β := by
  have := (level_empty_zero M w hp).add h1_holds hp u δ
  rw [Set.empty_union] at this
  obtain ⟨a, β, n1, n2, q⟩ := this co cn b
  exact ⟨a, β, n1, n2, fun s hs => (q s hs).1, fun s hs => (q s hs).2⟩
theorem exists_rational_approx_of_almost_fixed (a : M.A) (δ : ℝ) (d : 0 < δ) (h : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → ‖s • a - a‖ ≤ δ) : ∃ f ∈ (Qb p)⟮c.τ 0⟯, f ∈ c.Rb ∧ ‖a - M.j f‖ ≤ p ^ 8 * δ := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨b, β, n, -, g, q⟩ := exists_small_coboundary_add_kappa_smul M w hp (fun s => s • a - a) δ (fun s t _ _ => by rw [mul_smul, smul_sub]; abel)
    (fun ε e => (exists_finite_norm_smul_sub_le M a e).imp fun U u => ⟨u.1, u.2.1, fun s _ => u.2.2 s⟩) h
  have q' : ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → s • (a - b) - (a - b) = (c.κ s : ℚ_[p]) • β := fun s hs => by rw [smul_sub, sub_sub_sub_comm, q s hs]; abel
  obtain rfl := eq_zero_of_smul_sub_eq_kappa_smul M w hp g q'
  obtain ⟨f, r, hf, e⟩ := exists_rational_approx_of_gf M w hp (a - b) (p ^ 8 * δ) (by positivity) fun s hs => by simpa [sub_eq_zero] using q' s hs
  refine ⟨f, r, hf, ?_⟩
  rw [show a - M.j f = a - b - M.j f + b by abel]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e (n.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p1.le (by omega)) d.le)))
theorem exists_level_fixer_iff_mem_inf {J : Subgroup X.Au} (o : IsOpenUnramifiedOnChart J c) {S : Set X.Ω} (s : S ⊆ c.UnramifiedElements) (f : S.Finite) :
    ∃ k, ∃ T ⊇ S, T.Finite ∧ T ⊆ c.UnramifiedElements ∧ HasLevelActionData M T k ∧ ∀ g : c.G, g.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ↔ g.1 ∈ J ⊓ X.PointwiseFixingSubgroup T := by
  obtain ⟨le, U, u, fU, le'⟩ := o
  obtain ⟨k, T, t, fT, oT, lv⟩ := (eventually_exists_finite_level M w hp (Set.union_subset s u) (f.union fU)).exists
  refine ⟨k, T, Set.subset_union_left.trans t, fT, oT, lv, fun g => ⟨fun h => ⟨le' ⟨g.2, Fx_le_Fx_of_subset (Set.union_subset_union_left _ (Set.subset_union_right.trans t)) h⟩,
    Fx_le_Fx_of_subset Set.subset_union_left h⟩, fun h => ?_⟩⟩
  rw [Fx_union_eq_inf]; exact ⟨h.2, (le h.1).2⟩
end
theorem exists_fixed_approx_of_fixed : W0 → ForAllCharts₂ fun _ _ X c => ∀ (M : CompletedChartRing c) J, IsOpenUnramifiedOnChart J c → ∀ a : M.A, (∀ s : c.G, s.1 ∈ J → s • a = a) → ∀ δ > 0, ∃ m ∈ c.Rb, (∀ s ∈ J, s m = m) ∧ ‖a - M.j m‖ ≤ δ := by
  intro w p _ X hp c M J o a ha δ d
  obtain ⟨k, T, -, fT, -, lv, e⟩ := exists_level_fixer_iff_mem_inf M w hp o (Set.empty_subset _) Set.finite_empty
  have le : J ≤ c.G := o.1.trans inf_le_left
  have := finiteIndex_Fx_subgroupOf w.ev hp c.tr le fT
  have := Fintype.ofFinite (J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J)
  set n : Qb p := ((Fintype.card (J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J) : ℕ) : Qb p) with hn
  have n0 : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨f, hf, fx, b⟩ := lv.near (fun s hs => ha s ((e s).1 hs).1) (δ := ‖n‖ * δ) (by positivity)
  have r : ∀ s : J, s.1 f ∈ c.Rb := fun s => boundedUnramifiedSubring_smul (le s.2) hf
  have r' := (boundedUnramifiedSubring c).sum_mem (t := Finset.univ) fun (q : J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J) _ => r q.out
  refine ⟨X.c n⁻¹ * ∑ q : J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J, q.out.1 f, (boundedUnramifiedSubring c).mul_mem (const_mem_Rb _) r', fun s hs => ?_, ?_⟩
  · rw [map_mul, mem_Fx_Cs_iff.1 (o.1 hs).2, map_sum]
    exact congrArg _ (sum_quotient_out_mul_left₅ _ (fun s : J => s.1 f) (fun s m hm => by
      rw [Subgroup.coe_mul, AlgEquiv.mul_apply, fx _ (le m.2) ((e ⟨_, le m.2⟩).2 ⟨m.2, hm⟩)]) ⟨s, hs⟩)
  · have : a = M.k (n⁻¹ : Qb p) * ∑ q : J ⧸ (X.PointwiseFixingSubgroup T).subgroupOf J, a := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← map_natCast M.k, ← map_mul, ← map_natCast (algebraMap (Qb p) ℂ_[p]), ← hn, coe_Qb_eq_algebraMap, ← map_mul]
      simp [n0]
    rw [boundedUnramifiedMap_mul M (const_mem_Rb _) r', boundedUnramifiedMap_c, boundedUnramifiedMap_sum M _ _ fun q _ => r _, this, ← mul_sub, ← Finset.sum_sub_distrib, norm_k_mul, UniformSpace.Completion.norm_coe, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 n0)]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
    rwa [← smul_j_eq_j_apply M ⟨_, le q.out.2⟩ hf, ← ha ⟨_, le q.out.2⟩ q.out.2, ← smul_sub, norm_G_smul_eq]
theorem chart_solution_existence_of_base : W0 → FieldOnChart₂ := by
  intro w p _ X hp c M J n u o ⟨co, cn⟩
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨S, s, f, b⟩ := cn ((p : ℝ) ^ 12)⁻¹ (by positivity)
  obtain ⟨k, T, t, fT, oT, lv, e⟩ := exists_level_fixer_iff_mem_inf M w hp o s f
  obtain ⟨d, η, nn, q⟩ := lv.mul w.tx hp u ((p : ℝ) ^ 12)⁻¹ (by positivity) (by rw [inv_mul_cancel₀ (by positivity)]) (fun a a' h h' => co a a' ((e _).1 h).1 ((e _).1 h').1)
    (fun ε h => (cn ε h).imp fun U x => ⟨x.1, x.2.1, fun a h h' => x.2.2 a ⟨((e _).1 h).1, h'⟩⟩) fun a h => b a ⟨((e _).1 h).1, Fx_le_Fx_of_subset t ((e _).1 h).2⟩
  obtain ⟨U, tu, st, ou⟩ := ((w.ku p X hp c).2.1 T fT).1
  have z : (p : ℝ) ^ 6 * ((p : ℝ) ^ 12)⁻¹ ≤ (p : ℝ)⁻¹ := by
    rw [mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_succ']; exact pow_le_pow_right₀ p1.le (by omega)
  refine ⟨d, η, U, ou oT, st, fun i j => ((nn i j).1.trans z).trans_lt (inv_lt_one_of_one_lt₀ p1), fun a h => ?_⟩
  have h := Fx_le_Fx_of_subset (Set.union_subset_union_left _ tu) h
  refine ⟨((e _).1 h).1, (q a h).1, fun i j => ?_, (q a h).2⟩
  refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left (nn i j).2 (norm_nonneg _)).trans (le_trans ?_ z))
  rw [pow_add, mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (lv.kn h)
end ProPGrothendieck.PadicSimpsonCocycles
