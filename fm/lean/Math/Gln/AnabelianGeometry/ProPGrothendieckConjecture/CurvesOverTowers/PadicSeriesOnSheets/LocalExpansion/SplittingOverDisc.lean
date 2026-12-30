import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology Metric
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {ι : Type} [Fintype ι] {r : ι → X.Au}
theorem eventually_places_over_disc_of_not_algebraic (p2 : p ≠ 2) (ht : Transcendental (Qb p) t) (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) J r) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {y : X.Ω} (y1 : ∀ s ∈ J, s y = y) (y2 : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s y = y → s ∈ J)
    {x₀ : ℂ_[p]} (n0 : ∀ x, algebraMap (Qb p) ℂ_[p] x ≠ x₀) : ∃ b : ι → X.Ω, (∀ j, ∀ s ∈ J, s (b j) = b j) ∧ ∀ᶠ x in comap (algebraMap (Qb p) ℂ_[p]) (𝓝 x₀), ∀ W ∈ X.PP t {x}, ∃ π, gfP r b W π := by
  obtain ⟨N, d, h⟩ := exists_normFormQuotient (G := ![1, y]) ht R (Fin.forall_fin_two.2 ⟨fun s _ => map_one s, y1⟩)
  let j := algebraMap (Qb p) ℂ_[p]
  obtain ⟨P₀, key⟩ : ∃ P : (Qb p)[X][X], ∀ x, ∀ W ∈ X.PP t {x}, (∀ q, r q y ∈ W) → P.map (eval₂RingHom j (j x)) = C (j (d.eval x)) * Lagrange.nodal Finset.univ fun q => j (X.ev W (r q y)) :=
    ⟨N.eval₂ C ![Polynomial.X, -1], by
      rintro _ W ⟨v, m, rfl⟩ g
      refine (MvPolynomial.eval₂_comp_left (mapRingHom (eval₂RingHom j (j (X.ev W t)))) _ _ _).trans (Eq.trans ?_ ((normForm_eval_at_place_eq_mul_prod h v m (fun q => Fin.forall_fin_two.2 ⟨by simp, g q⟩) (C.comp j) ![Polynomial.X, -1]).trans ?_))
      · congr 1
        · ext1
          · ext1; simp
          · simp
        · ext1 i; fin_cases i <;> simp
      · simp [Lagrange.nodal, placeValue_one v, sub_eq_add_neg]⟩
  obtain ⟨P, hP⟩ : ∃ P : ℂ_[p][X][X], ∀ u, P₀.map (eval₂RingHom j u) = P.map (evalRingHom u) := ⟨P₀.map (mapRingHom j), fun u => by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext fun f => by simp [eval_map]⟩
  have tr : ∀ F : (Qb p)[X], F ≠ 0 → F.eval₂ j x₀ ≠ 0 := fun F F0 o => (minpoly.mem_range_of_degree_eq_one _ x₀ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (IsAlgebraic.isIntegral ⟨F, F0, o⟩)))).elim n0
  have E := (ev_holds₂ p X p2).2 t ht
  have c1 := eventually_all.2 fun q => eventually_cofinite_mem_of_mem_PP ht (r q y)
  have c2 : ∀ q q', ∀ᶠ x in cofinite, q ≠ q' → ∀ W ∈ X.PP t {x}, W.valuation (r q y - r q' y) = 1 := fun q q' => eventually_imp_distrib_left.2 fun n => E.2.2 _ (sub_ne_zero.2 fun o => n
    ((R.2 _ (R.1 q')).unique (y2 _ (mul_mem (inv_mem (R.1 q)) (R.1 q')) (by rw [AlgEquiv.mul_apply, ← o, ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl)) (by simp)))
  obtain ⟨x, ⟨a1, a2⟩, a3⟩ := ((c1.and (eventually_all.2 fun q => eventually_all.2 (c2 q))).and (finite_setOfPred_isRoot h.1).compl_mem_cofinite).exists
  obtain ⟨W, w⟩ := (E.2.1 x).1
  have ij : Function.Injective fun q => j (X.ev W (r q y)) := fun q q' o => by_contra fun n => ((valuation_eq_one_iff_mem_and_ev_ne_zero w.1).1 (a2 q q' n W w)).2 (by rw [place_ev_sub w.1 (a1 q W w) (a1 q' W w), j.injective o, sub_self])
  obtain ⟨F, F0, hF⟩ := exists_ne_zero_isSimpleRootOffRoots_map P₀ 1 (eval₂RingHom j (j x)) _ ij fun q => by
    rw [key x W w fun q => a1 q W w]
    refine ⟨by rw [eval_mul]; exact mul_eq_zero_of_right _ (Lagrange.eval_nodal_at_node (v := fun q => j (X.ev W (r q y))) (Finset.mem_univ q)), ?_, by simp⟩
    rw [derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero j).2 a3) ((Lagrange.eval_nodal_derivative_eval_node_eq (v := fun q => j (X.ev W (r q y))) (Finset.mem_univ q)).trans_ne (Lagrange.eval_nodal_not_at_node fun i m => ij.ne (Finset.ne_of_mem_erase m).symm))
  have n2 : (d.map j).eval x₀ ≠ 0 := by rw [eval_map]; exact tr d h.1
  have n3 : ∀ᶠ x in comap j (𝓝 x₀), ∀ q, ∀ W ∈ X.PP t {x}, r q y ∈ W := eventually_of_mem (preimage_mem_comap (((mem_cofinite.1 c1).image j).isClosed.isOpen_compl.mem_nhds fun ⟨x, _, e⟩ => n0 x e)) fun x n => by_contra fun o => n ⟨x, o, rfl⟩
  obtain ⟨γ, γ1, γ2⟩ := hF (eval₂RingHom j x₀) (tr F F0)
  simp only [hP] at γ2 key
  obtain ⟨β, hβ⟩ := (DenseRange.piMap fun _ : ι => denseRange_algebraMap_padicComplex (p := p)).mem_nhds (eventually_all.2 fun k => eventually_all.2 (eventually_lagrange_basis_near_delta γ1 k))
  obtain ⟨L, l1, l2⟩ : ∃ L : ι → (Qb p)[X], (∀ k i, ‖((L k).map j).eval (γ i) - if k = i then 1 else 0‖ < 1) ∧ ∀ k, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s (aeval y (L k)) = aeval (s y) (L k) :=
    ⟨fun k => ∏ l ∈ Finset.univ.erase k, C (β k - β l)⁻¹ * (Polynomial.X - C (β l)), fun k i => by simpa [Polynomial.map_prod, eval_prod] using hβ k i, fun k s m => by
      simp only [map_prod, map_mul, map_sub s, map_sub (aeval _), aeval_C, aeval_X, ← c_eq_algebraMap₂, (mem_Fx_insert_Cs_iff.1 m).2]⟩
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun k => eventually_all.2 fun i => ContinuousAt.eventually_lt (x₀ := (0 : ℂ_[p]))
    (f := fun u => ‖((L k).map j).eval (γ i - u) - if k = i then 1 else 0‖) (by fun_prop) continuousAt_const (by simpa using l1 k i))
  have n4 := eventually_all.2 fun i => ContinuousAt.eventually_lt (x₀ := x₀) (f := fun u => ‖(P.eval (C (γ i))).eval u‖) (g := fun u => ‖(d.map j).eval u‖ * ∏ _ : ι, ε) (by fun_prop) (by fun_prop) (by
    have := (γ2 i).1
    rw [map_evalRingHom_eval, evalEval] at this
    simp only [this, norm_zero]
    exact mul_pos (norm_pos_iff.2 n2) (by positivity))
  refine ⟨fun k => aeval y (L k), fun k s m => by rw [l2 k s (le m), y1 s m], ?_⟩
  filter_upwards [n3, n4.comap j] with x m1 m2 W w
  have : ∀ i, ∃ q, ∀ k, ‖X.ev W (r q (aeval y (L k))) - if k = i then 1 else 0‖ < 1 := fun i => by
    have := m2 i
    rw [← evalEval, ← map_evalRingHom_eval, key x W w fun q => m1 q W w, eval_mul, eval_C, norm_mul, eval_map, eval₂_at_apply, Lagrange.eval_nodal, norm_prod] at this
    obtain ⟨q, o⟩ : ∃ q, ‖γ i - j (X.ev W (r q y))‖ < ε := by
      by_contra! o
      exact this.not_ge (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => e0.le) fun q _ => o q) (norm_nonneg _))
    refine ⟨q, fun k => ?_⟩
    have := hε (mem_ball_zero_iff.2 o) k i
    rw [sub_sub_cancel, eval_map, eval₂_at_apply] at this
    rw [l2 k _ (R.1 q), (aeval_mem_and_ev_aeval w.1 (m1 q W w) _).2, ← norm_algebraMap' ℂ_[p]]
    simpa [apply_ite j] using this
  choose π hπ using this
  have b : π.Bijective := Finite.injective_iff_bijective.1 fun i i' o => by_contra fun n => (one_le_norm_of_norm_sub_one_lt_one (by simpa using hπ i i)).not_gt (by simpa [n, ← o] using hπ i' i)
  refine ⟨π, b, fun k => b.2.forall.2 fun i => ⟨by rw [l2 k _ (R.1 _)]; exact (aeval_mem_and_ev_aeval w.1 (m1 _ W w) _).1, by simpa only [b.1.eq_iff] using hπ i k⟩⟩

variable {b b' : X.Ω} {V U W : X.ValuationRings} {ρ σ a : Qb p} {A A₁ : CurveWithCusps X}
theorem smul_mem_sheetPlaces (h : IsSheetOverDisc X t ∅ J V ρ b) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {s} (j : s ∈ J) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b :=
  ⟨smul_mem_PP_of_mem_Fx_insert_Cs (le j) w.1, by rw [← h.2.2.1 s j, ev_smul_apply_of_fixes_c w.1.1 (mem_Fx_insert_Cs_iff.1 (le j)).2 (HyperbolicCurves.s0_val h W w.1).1]; exact w.2⟩
theorem ev_sub_const (v : IsPlaceTrivialOnConstants ℚ_[p] W) (m : t ∈ W) : X.ev W (t - X.c a) = X.ev W t - a := by rw [place_ev_sub v m (c_mem_valuationSubring v a), placeValue_const v]
theorem mem_PP_sub_c_iff {Z : Set (Qb p)} : W ∈ X.PP (t - X.c a) Z ↔ W ∈ X.PP t ((· - a) ⁻¹' Z) := and_congr_right fun v =>
  ⟨fun o => have m : t ∈ W := by simpa using add_mem o.1 (c_mem_valuationSubring v a)
    ⟨m, show _ - a ∈ Z from ev_sub_const v m ▸ o.2⟩, fun o => ⟨sub_mem o.1 (c_mem_valuationSubring v a), (ev_sub_const v o.1).symm ▸ o.2⟩⟩
theorem sheetPlaces_sub_const (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) : PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) V ρ b = PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := Set.ext fun W => and_congr_left fun _ => by
  rw [mem_PP_sub_c_iff, ev_sub_const v m]; exact iff_of_eq (congrArg (W ∈ X.PP t ·) (Set.ext fun x => by simp))
theorem fixing_insert_sub_const : X.PointwiseFixingSubgroup (insert (t - X.c a) X.ConstantField₃) = X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := Subgroup.ext fun s => by
  rw [mem_Fx_insert_Cs_iff, mem_Fx_insert_Cs_iff]; exact and_congr_left fun o => by rw [map_sub, o, sub_left_inj]
theorem transcendental_sub_const (ht : Transcendental (Qb p) t) : Transcendental (Qb p) (t - X.c a) := fun o => ht (by simpa [c_eq_algebraMap₂] using o.add (isAlgebraic_algebraMap a))
theorem Sh_sub_c {J : Set X.Au} (h : IsSheetOverDisc X t ∅ J V ρ b) (a) : IsSheetOverDisc X (t - X.c a) ∅ J V ρ b := by
  have v := h.2.1.1
  unfold PadicSimpsonCocycles.IsSheetOverDisc
  rw [sheetPlaces_sub_const v.1 v.2.1, fixing_insert_sub_const, ev_sub_const v.1 v.2.1]
  refine ⟨h.1, h.2.1, h.2.2.1, fun z m => ?_, h.2.2.2.2⟩
  obtain ⟨-, ⟨W, w, e⟩, c⟩ := h.2.2.2.1 (z + a) (by rwa [mem_closedBall, ← dist_sub_right _ _ a, add_sub_cancel_right])
  exact ⟨id, ⟨W, w, by rw [ev_sub_const w.1.1 w.1.2.1, e, add_sub_cancel_right]⟩, fun W w => c W (PP_mono (fun x o => eq_add_of_sub_eq o) (mem_PP_sub_c_iff.1 w))⟩
theorem not_mem_C_of_mem_Sp (h : A.IsDiscSheet₂ t V ρ b) (c : V ∉ A.C) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : W ∉ A.C := fun o => by
  obtain ⟨s, j, e⟩ := exists_smul_eq_of_ev_eq h.1 h.2.2.2.1 w h.2.2.2.1.2.1 ((h.2.2.2.2 W w o).trans h.2.2.1.symm)
  exact c (e ▸ (A.st W o).2 s j)
theorem mem_J_of_smul_eq_of_mem_Sp (h : A.IsDiscSheet₂ t V ρ b) (c : V ∉ A.C) (k : A.IsCoveringWithSameCusps A₁) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W = W → s ∈ A₁.J := fun s m o =>
  k.1.2.2 W w.1.1 (not_mem_C_of_mem_Sp h c w) s (h.2.2.2.1.2.2.2.2 s m W w (o.symm ▸ w)) o
theorem exists_disc_covering_splits (p2 : p ≠ 2) (h : A.IsDiscSheet₂ t V ρ b) (c : V ∉ A.C) (k : A.IsCoveringWithSameCusps A₁) {z : ℂ_[p]} (n : ‖z‖ ≤ ‖ρ‖) (s : ι → X.Au) (j : ∀ q, s q ∈ A.J) :
    ∃ (a r : Qb p) (U : X.ValuationRings), r ≠ 0 ∧ ‖r‖ ≤ ‖ρ‖ ∧ ‖z - a‖ ≤ ‖r‖ ∧ U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ X.ev U t = a ∧ ∀ q, ∃ b', IsSheetOverDisc X t ∅ A₁.J (s q • U) r b' := by
  have ⟨ht, hJ, v0, sh, _⟩ := h
  have le := l1_le hJ
  have le1 := k.1.1.trans le
  have r0 := norm_pos_iff.2 sh.1
  have pt : ∀ a : Qb p, ‖z - a‖ ≤ ‖ρ‖ → ∃ U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev U t = a := fun a o => (sh.2.2.2.1 a (by
    rw [v0, mem_closedBall_zero_iff, ← norm_algebraMap' ℂ_[p]]; simpa using ultrametric_norm_sub_le₂ n o)).2.1
  by_cases o : ∃ x, algebraMap (Qb p) ℂ_[p] x = z
  · obtain ⟨a, rfl⟩ := o
    obtain ⟨U, u, e⟩ := pt a (by simp [PadicComplex.coe_eq])
    choose r b' hb using fun q => have w := smul_mem_sheetPlaces sh le (j q) u
      exists_sheet_of_unramified p2 ht le1 k.1.2.1 Set.finite_empty w.1.1 w.1.2.1 id (mem_J_of_smul_eq_of_mem_Sp h c k w)
    obtain ⟨x, ⟨x1, x2⟩, x0⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) ((eventually_all.2 fun q => (tendsto_norm_zero (E := Qb p)).eventually_le_const (norm_pos_iff.2 (hb q).1)).and
      (tendsto_norm_zero.eventually_le_const r0))).and self_mem_nhdsWithin).exists
    exact ⟨a, x, U, x0, x2, by simp [PadicComplex.coe_eq], u, e, fun q => ⟨_, (Sh_and_Sp_subset_of_norm_le (hb q) x0 (x1 q)).1⟩⟩
  have : (A₁.J.subgroupOf (X.PointwiseFixingSubgroup (insert t X.ConstantField₃))).FiniteIndex := ⟨(exists_fg_intermediateField_fx_eq ev_holds₂ p2 ht le1 k.1.2.1).1⟩
  have := Fintype.ofFinite (X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⧸ A₁.J.subgroupOf _)
  have R := isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) A₁.J
  obtain ⟨u, u1, u2⟩ : ∃ u, (∀ s ∈ A₁.J, s u = u) ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s u = u → s ∈ A₁.J := by
    obtain ⟨S, fS, hS⟩ := k.1.2.1
    obtain ⟨T, fT, hJ, -⟩ := exists_finite_eq_Fx_union ev_holds₂ p2 ht (Set.mem_insert t X.ConstantField₃) fS (fun s hs => hS s (Fx_le_Fx_of_subset (Set.union_subset Set.subset_union_right fun _ o => .inl (.inr o)) hs)) le1
    obtain ⟨u, b1, b2, b3⟩ := exists_element_separating_conjugates ev_holds₂ p2 ht sh.2.1.1.1 fT hJ (mem_J_of_smul_eq_of_mem_Sp h c k sh.2.1)
    exact ⟨u, b1, fun s m o => by_contra fun c => one_ne_zero (b2.symm.trans (o ▸ (b3 s m).2 c))⟩
  obtain ⟨β, b1, b2⟩ := eventually_places_over_disc_of_not_algebraic p2 ht R le1 u1 u2 (not_exists.1 o)
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 b2)
  obtain ⟨r, r1, r2⟩ := NormedField.exists_norm_lt (Qb p) (lt_min e0 r0)
  obtain ⟨a, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt z r1
  rw [dist_eq_norm] at ha
  have r3 := (r2.trans_le (min_le_right _ _)).le
  obtain ⟨U, w, e⟩ := pt a (ha.le.trans r3)
  have tr : ∀ W ∈ X.PP (t - X.c a) (closedBall 0 ‖r‖), ∃ π, gfP (fun q : X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⧸ A₁.J.subgroupOf _ => (q.out : X.Au)) β W π := fun W w => by
    obtain ⟨v, m, o⟩ := mem_PP_sub_c_iff.1 w
    exact hε (y := algebraMap _ _ (X.ev W t)) ((IsUltrametricDist.dist_triangle_max _ (algebraMap _ _ a) _).trans_lt (lt_of_le_of_lt (max_le (by
      rw [dist_eq_norm, ← map_sub, norm_algebraMap']; simpa using o) (by rw [dist_eq_norm']; exact ha.le)) (r2.trans_le (min_le_left _ _)))) _ rfl W ⟨v, m, rfl⟩
  refine ⟨a, r, U, norm_pos_iff.1 r1, r3, ha.le, w, e, fun q => ?_⟩
  have w' : s q • U ∈ X.PP (t - X.c a) {0} := mem_PP_sub_c_iff.2 (smul_mem_PP_of_mem_Fx_insert_Cs (le (j q)) ⟨w.1.1, w.1.2.1, sub_eq_zero.2 e⟩)
  obtain ⟨π, π1, π2⟩ := tr _ (PP_mono (by simp) w')
  obtain ⟨i, i1, -⟩ := R.2 1 (one_mem _)
  obtain ⟨l, rfl⟩ := π1.2 i
  obtain ⟨V', v1, v2⟩ := exists_sheet_ev_eq_zero p2 (transcendental_sub_const ht) (fixing_insert_sub_const (a := a) ▸ R) b1 (norm_pos_iff.1 r1) tr l
  have := (π2 l (π l)).2
  rw [if_pos rfl, b1 l _ (by simpa using i1)] at this
  exact ⟨β l, by simpa using Sh_sub_c (Sh_recenter v2 ⟨PP_mono (by simp [v1]) w', this⟩ (norm_pos_iff.1 r1) le_rfl).1 (-a)⟩
end ProPGrothendieck.CurvesOverTowers
