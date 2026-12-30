import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves
open scoped Topology Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem exists_function_controlling_zeros_at_places {ι : Type} [Finite ι] (V : ι → X.ValuationRings) (v : ∀ i, IsPlaceTrivialOnConstants ℚ_[p] (V i)) (h : X.Ω) : ∃ k, (∀ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃, s h = h → s k = k) ∧ (∀ i, k ∈ V i ∧ (h ∈ V i → X.ev (V i) h = 0 → X.ev (V i) k = 0)) ∧
    ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → k ∈ W → ‖X.ev W k‖ < 1 → h ∈ W ∧ ‖X.ev W h‖ < 1 := by
  obtain ⟨c, n, c1, -⟩ := exists_generic_point_on_circle_of_eventually Set.finite_empty 0 one_ne_zero (Set.finite_range fun i => X.ev (V i) h).eventually_cofinite_notMem
  rw [sub_zero, norm_one] at c1
  have c0 := norm_ne_zero_iff.1 (c1.trans_ne one_ne_zero)
  have e {W} (w : IsPlaceTrivialOnConstants ℚ_[p] W) {x y} (m : x ∈ W ∧ X.ev W x = y) : 1 + X.c c * x ∈ W ∧ X.ev W (1 + X.c c * x) = 1 + c * y := have a := mul_mem (c_mem_valuationSubring w c) m.1; ⟨add_mem (one_mem _) a, by rw [place_ev_add w (one_mem _) a, placeValue_one w, place_ev_c_mul w _ m.1, m.2]⟩
  have po {W} (w : IsPlaceTrivialOnConstants ℚ_[p] W) (m : h ∉ W) := e w (inv_mem_and_ev_inv_eq_zero_of_notMem w (f := h - X.c c) fun q => m (by simpa using add_mem q (c_mem_valuationSubring w c)))
  have sb {W} (w : IsPlaceTrivialOnConstants ℚ_[p] W) (m : h ∈ W) := (place_ev_sub w m (c_mem_valuationSubring w c)).trans (congrArg _ (placeValue_const w c))
  have rg {W} (w : IsPlaceTrivialOnConstants ℚ_[p] W) (m : h ∈ W) (n : X.ev W h ≠ c) := e w (sb w m ▸ inv_mem_and_ev_inv w (sub_mem m (c_mem_valuationSubring w c)) ((sb w m).trans_ne (sub_ne_zero.2 n)))
  refine ⟨1 + X.c c * (h - X.c c)⁻¹, fun s m q => by simp only [map_add, map_one, map_mul, map_inv₀, map_sub, q, mem_Fx_Cs_iff.1 m], fun i => ⟨(em _).elim (fun m => (rg (v i) m fun q => n ⟨i, q⟩).1) fun m => (po (v i) m).1,
    fun m z => by simp [(rg (v i) m fun q => n ⟨i, q⟩).2, z, c0]⟩, fun W w m l => ?_⟩
  have a : h ∈ W := by_contra fun q => by simp [(po w q).2] at l
  refine ⟨a, ?_⟩
  by_cases z : h - X.c c = 0
  · simp [z, placeValue_one w] at l
  have := place_ev_mul w m (sub_mem a (c_mem_valuationSubring w c))
  rw [add_mul, one_mul, inv_mul_cancel_right₀ z, sub_add_cancel, sb w a] at this
  refine not_le.1 fun q => (congrArg norm this).not_gt ?_
  rw [norm_mul, sub_eq_add_neg _ c]
  exact (mul_le_mul_of_nonneg_left (norm_add_le_of_norm_le₂ le_rfl ((norm_neg c).trans_le (c1.trans_le q))) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left (one_pos.trans_le q) l)
theorem nearbyFibres_holds : NearbyFibres := by
  classical
  intro p _ X hp A f c t b ρ ht hJ sh
  obtain ⟨Y, y⟩ := PP_singleton_nonempty ht c
  set G := X.PointwiseFixingSubgroup (insert f X.ConstantField₃)
  have : (A.J.subgroupOf G).FiniteIndex := ⟨((kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 f A.J ht (l1_le hJ) (l1_cs A).2).1⟩
  have := Fintype.ofFinite (G ⧸ A.J.subgroupOf G)
  let V (i : G ⧸ A.J.subgroupOf G) := i.out.1⁻¹ • Y
  have pv i : V i ∈ X.PP f {c} := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem i.out.2) y
  have S i := sh _ (pv i)
  choose k k1 k2 k3 using fun i (o : Bool) => exists_function_controlling_zeros_at_places V (fun i => (pv i).1) (bif o then X.c (ρ (V i))⁻¹ * t (V i) else b (V i) - X.c (X.ev (V i) (b (V i))))
  have kj i o s (j : s ∈ A.J) : s (k i o) = k i o := k1 i o s ((l1_cs A).1 j) (by cases o <;> simp only [cond, map_mul, map_sub, mem_Fx_Cs_iff.1 ((l1_cs A).1 j), mem_Fx_singleton_iff.1 ((S i).2.1 j), (S i).2.2.2.1.2.2.1 s j])
  have k0 i o : X.ev (V i) (k i o) = 0 := by
    have w := (S i).2.2.2.1.2.1.1
    have m := (s0_val (S i).2.2.2.1 _ w).1
    cases o
    · exact (k2 i _ i).2 (sub_mem m (c_mem_valuationSubring w.1 _)) ((place_ev_sub w.1 m (c_mem_valuationSubring w.1 _)).trans (by rw [placeValue_const w.1, sub_self]))
    · exact (k2 i _ i).2 (mul_mem (c_mem_valuationSubring w.1 _) w.2.1) ((place_ev_c_mul w.1 _ w.2.1).trans (by rw [(S i).2.2.1, mul_zero]))
  have cj {g} (j : ∀ s ∈ A.J, s g = g) (m : ∀ i, g ∈ V i) s (u : s ∈ G) : ∃ i, s g ∈ Y ∧ X.ev Y (s g) = X.ev (V i) g := by
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (A.J.subgroupOf G) ⟨s, u⟩
    have := (inv_smul_mem_places_and_eval_eq (Quotient.out ((⟨s, u⟩ : G) : G ⧸ A.J.subgroupOf G)).2 y).2.2 (m _)
    exact ⟨_, (show (Quotient.out ((⟨s, u⟩ : G) : G ⧸ A.J.subgroupOf G)).1 g = s g by rw [e]; exact congrArg s (j _ a.2)) ▸ this⟩
  refine ⟨_, Set.range_subset_iff.2 pv, Set.finite_range V, ?_⟩
  obtain ⟨v, m, rfl⟩ := id y
  filter_upwards [eventually_all.2 fun κ : _ → Bool => eventually_norm_lt_one_of_vanishing_on_fibre ht v m (f := ∏ i, k i (κ i)) fun s u => (cj (fun s j => by simp only [map_prod, kj _ _ s j]) (fun i => prod_mem fun j _ => (k2 j _ i).1) s u).elim fun i q =>
      ⟨q.1, q.2.trans ((place_ev_prod (pv i).1 _ _ fun j _ => (k2 j _ i).1).trans (Finset.prod_eq_zero (Finset.mem_univ i) (k0 i _)))⟩,
    eventually_all.2 fun i => eventually_all.2 fun o => (((show Set.Finite _ from eventually_cofinite_mem_of_mem_PP ht (k i o)).isClosed.isOpen_compl.mem_nhds fun n => n fun W w => (exists_smul_eq_of_mem_PP_singleton ht w y).elim fun s q =>
      (cj (kj i o) (fun j => (k2 i o j).1) s q.1).elim fun _ r => apply_mem_smul_valuationSubring_iff.1 (q.2.symm ▸ r.1)) : _ ∈ 𝓝 (X.ev Y f))] with z a r W w
  have r i o : k i o ∈ W := not_not.1 (r i o) W w
  obtain ⟨i, l⟩ : ∃ i, ∀ o, ‖X.ev W (k i o)‖ < 1 := by
    by_contra! q
    choose κ q using q
    have := (a κ W w).2
    rw [place_ev_prod w.1 _ _ fun i _ => r i _, norm_prod] at this
    exact this.not_ge (Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => q i)
  obtain ⟨a1, a2⟩ : X.c _ * _ ∈ W ∧ ‖X.ev W (X.c _ * _)‖ < 1 := k3 i true W w.1 (r i _) (l _)
  obtain ⟨b1, b2⟩ : _ - X.c _ ∈ W ∧ ‖X.ev W (_ - X.c _)‖ < 1 := k3 i false W w.1 (r i _) (l _)
  have r0 := (S i).2.2.2.1.1
  have tm : t (V i) ∈ W := by simpa [r0] using mul_mem (c_mem_valuationSubring w.1 (ρ (V i))) a1
  rw [place_ev_c_mul w.1 _ tm, norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 r0)] at a2
  rw [place_ev_sub w.1 (by simpa using add_mem b1 (c_mem_valuationSubring w.1 (X.ev (V i) (b (V i))))) (c_mem_valuationSubring w.1 _), placeValue_const w.1] at b2
  exact ⟨_, ⟨i, rfl⟩, 1, one_mem _, (one_smul X.Au W).symm ▸ ⟨⟨w.1, tm, by simpa [(S i).2.2.1] using a2.le⟩, sub_add_sub_cancel (X.ev W (b (V i))) _ 1 ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt b2 (S i).2.2.2.1.2.1.2)⟩⟩
end ProPGrothendieck.CurvesOverTowers
