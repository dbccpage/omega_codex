import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Forms.SimpleRoot
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology Metric
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {ι κ : Type} [Fintype ι] [Fintype κ] {r : ι → X.Au} {G : κ → X.Ω}
theorem eventually_cofinite_eventually_comap_nhds {P : Qb p → Prop} (h : ∀ᶠ x in cofinite, P x) : ∀ᶠ x₀ in cofinite, ∀ᶠ x in comap (algebraMap (Qb p) ℂ_[p]) (𝓝 x₀), P x :=
  have f := (mem_cofinite.1 h).image (algebraMap (Qb p) ℂ_[p])
  eventually_of_mem f.compl_mem_cofinite fun _ m => eventually_of_mem (preimage_mem_comap (f.isClosed.isOpen_compl.mem_nhds m)) fun x n => by_contra fun o => n ⟨x, o, rfl⟩
theorem eventually_lagrange_basis_near_delta {K : Type} [NormedField K] {γ : ι → K} (γ1 : γ.Injective) (k i : ι) : ∀ᶠ β : ι → K in 𝓝 γ, ‖∏ l ∈ Finset.univ.erase k, (β k - β l)⁻¹ * (γ i - β l) - if k = i then 1 else 0‖ < 1 := by
  have : ContinuousAt (fun β : ι → K => ∏ l ∈ Finset.univ.erase k, (β k - β l)⁻¹ * (γ i - β l)) γ := tendsto_finsetProd _ fun l m =>
    ContinuousAt.mul (f := fun β : ι → K => (β k - β l)⁻¹) (g := fun β : ι → K => γ i - β l) (ContinuousAt.inv₀ (by fun_prop) (sub_ne_zero.2 (γ1.ne (Finset.ne_of_mem_erase m).symm))) (continuousAt_const.sub (continuousAt_apply _ _))
  refine (this.sub continuousAt_const).norm.eventually_lt continuousAt_const ?_
  simp only [Pi.sub_apply]
  split_ifs with o
  · rw [← o, Finset.prod_eq_one fun l m => inv_mul_cancel₀ (sub_ne_zero.2 (γ1.ne (Finset.ne_of_mem_erase m).symm))]; simp
  · rw [Finset.prod_eq_zero (i := i) (by simp [Ne.symm o]) (by simp)]; simp
def gfP (r : ι → X.Au) (b : ι → X.Ω) (W : X.ValuationRings) (π : ι → ι) : Prop := π.Bijective ∧ ∀ j q, r q (b j) ∈ W ∧ ‖X.ev W (r q (b j)) - if π j = q then 1 else 0‖ < 1
theorem formRoots_sh (p2 : p ≠ 2) (ht : Transcendental (Qb p) t) (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) J r) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {y : X.Ω} (y1 : ∀ s ∈ J, s y = y) (y2 : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s y = y → s ∈ J) :
    ∀ᶠ x₀ in cofinite, ∃ b : ι → X.Ω, (∀ j, ∀ s ∈ J, s (b j) = b j) ∧ ∀ᶠ x in comap (algebraMap (Qb p) ℂ_[p]) (𝓝 x₀), ∀ W ∈ X.PP t {x}, ∃ π, gfP r b W π := by
  obtain ⟨N, d, h⟩ := exists_normFormQuotient (G := ![1, y]) ht R (Fin.forall_fin_two.2 ⟨fun s _ => map_one s, y1⟩)
  let j := algebraMap (Qb p) ℂ_[p]
  obtain ⟨P, key⟩ : ∃ P : ℂ_[p][X][X], ∀ x, ∀ W ∈ X.PP t {x}, (∀ q, r q y ∈ W) → P.map (evalRingHom (j x)) = C (j (d.eval x)) * Lagrange.nodal Finset.univ fun q => j (X.ev W (r q y)) :=
    ⟨N.eval₂ (C.comp (mapRingHom j)) ![Polynomial.X, -1], by
      rintro _ W ⟨v, m, rfl⟩ g
      refine (MvPolynomial.eval₂_comp_left (mapRingHom (evalRingHom (j (X.ev W t)))) _ _ _).trans (Eq.trans ?_ ((normForm_eval_at_place_eq_mul_prod h v m (fun q => Fin.forall_fin_two.2 ⟨by simp, g q⟩) (C.comp j) ![Polynomial.X, -1]).trans ?_))
      · congr 1
        · ext1
          · ext1; simp
          · simp
        · ext1 i; fin_cases i <;> simp
      · simp [Lagrange.nodal, placeValue_one v, sub_eq_add_neg]⟩
  have E := (ev_holds₂ p X p2).2 t ht
  have c1 := eventually_all.2 fun q => eventually_cofinite_mem_of_mem_PP ht (r q y)
  have c2 : ∀ q q', ∀ᶠ x in cofinite, q ≠ q' → ∀ W ∈ X.PP t {x}, W.valuation (r q y - r q' y) = 1 := fun q q' => eventually_imp_distrib_left.2 fun n => E.2.2 _ (sub_ne_zero.2 fun o => n
    ((R.2 _ (R.1 q')).unique (y2 _ (mul_mem (inv_mem (R.1 q)) (R.1 q')) (by rw [AlgEquiv.mul_apply, ← o, ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl)) (by simp)))
  obtain ⟨x, ⟨a1, a2⟩, a3⟩ := ((c1.and (eventually_all.2 fun q => eventually_all.2 (c2 q))).and (finite_setOfPred_isRoot h.1).compl_mem_cofinite).exists
  obtain ⟨W, w⟩ := (E.2.1 x).1
  have ij : Function.Injective fun q => j (X.ev W (r q y)) := fun q q' o => by_contra fun n => ((valuation_eq_one_iff_mem_and_ev_ne_zero w.1).1 (a2 q q' n W w)).2 (by rw [place_ev_sub w.1 (a1 q W w) (a1 q' W w), j.injective o, sub_self])
  obtain ⟨F, F0, hF⟩ := exists_ne_zero_isSimpleRootOffRoots_map P 1 (evalRingHom (j x)) _ ij fun q => by
    rw [key x W w fun q => a1 q W w]
    refine ⟨by rw [eval_mul]; exact mul_eq_zero_of_right _ (Lagrange.eval_nodal_at_node (v := fun q => j (X.ev W (r q y))) (Finset.mem_univ q)), ?_, by simp⟩
    rw [derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero j).2 a3) ((Lagrange.eval_nodal_derivative_eval_node_eq (v := fun q => j (X.ev W (r q y))) (Finset.mem_univ q)).trans_ne (Lagrange.eval_nodal_not_at_node fun i m => ij.ne (Finset.ne_of_mem_erase m).symm))
  filter_upwards [(finite_setOfPred_isRoot F0).compl_mem_cofinite, (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := j) h.1)).compl_mem_cofinite, eventually_cofinite_eventually_comap_nhds c1] with x₀ n1 n2 n3
  obtain ⟨γ, γ1, γ2⟩ := hF (evalRingHom x₀) n1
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
theorem ev_inv_smul_eq_ev_apply {s : X.Au} (m : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) {f : X.Ω} (h : s f ∈ W) : X.ev (s⁻¹ • W) f = X.ev W (s f) := by
  rw [← ev_smul_apply_of_fixes_c v (mem_Fx_insert_Cs_iff.1 (inv_mem m)).2 h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
omit [Fintype ι] in
theorem exists_sheet_ev_eq_zero (p2 : p ≠ 2) (ht : Transcendental (Qb p) t) (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) J r) {b : ι → X.Ω} (b1 : ∀ j, ∀ s ∈ J, s (b j) = b j) {ρ : Qb p} (r0 : ρ ≠ 0)
    (h : ∀ W ∈ X.PP t (closedBall 0 ‖ρ‖), ∃ π, gfP r b W π) (j : ι) : ∃ V, X.ev V t = 0 ∧ PadicSimpsonCocycles.IsSheetOverDisc X t ∅ J V ρ (b j) := by
  have K : ∀ W ∈ X.PP t (closedBall 0 ‖ρ‖), ∃ q, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s (b j) ∈ W ∧ ‖X.ev (s⁻¹ • W) (b j) - if (r q)⁻¹ * s ∈ J then 1 else 0‖ < 1 := fun W w => (h W w).elim fun π o => ⟨π j, fun s m => by
    obtain ⟨q, a, u⟩ := R.2 s m
    have e : s (b j) = r q (b j) := by conv_rhs => rw [← b1 j _ a, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    rw [ev_inv_smul_eq_ev_apply m w.1 (e ▸ (o.2 j q).1), e, if_congr ⟨u _, fun c => c ▸ a⟩ rfl rfl]
    exact o.2 j q⟩
  have ex : ∀ z ∈ closedBall (0 : Qb p) ‖ρ‖, ∃ W ∈ X.PP t {z}, ‖X.ev W (b j) - 1‖ < 1 := fun z m => by
    obtain ⟨W, w⟩ := (((ev_holds₂ p X p2).2 t ht).2.1 z).1
    obtain ⟨q, o⟩ := K W (PP_mono (by simpa using m) w)
    exact ⟨_, smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 q)) w, by simpa using (o _ (R.1 q)).2⟩
  obtain ⟨V, ⟨v1, v2, v3⟩, v4⟩ := ex 0 (by simp)
  replace v3 : X.ev V t = 0 := v3
  refine ⟨V, v3, r0, ⟨⟨v1, v2, by simp⟩, v4⟩, b1 j, fun z m => ⟨id, (ex z (v3 ▸ m)).imp fun W w => ⟨⟨PP_mono (by simpa using m) w.1, w.2⟩, w.1.2.2⟩, fun W w => ?_⟩, fun s m W w w' => ?_⟩
  · obtain ⟨q, o⟩ := K W (PP_mono (by simpa [v3] using m) w)
    obtain ⟨a, c⟩ := o 1 (one_mem _)
    refine ⟨a, ?_⟩
    split_ifs at c
    exacts [.inr (by simpa using c), .inl (by simpa using c)]
  obtain ⟨q, o⟩ := K W (v3 ▸ w.1)
  have k : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ (b j) → (r q)⁻¹ * s⁻¹ ∈ J := fun s m u => by_contra fun n => (one_le_norm_of_norm_sub_one_lt_one u.2).not_gt (by simpa [n] using (o _ (inv_mem m)).2)
  simpa using mul_mem (inv_mem (k s m w')) (k 1 (one_mem _) (by simpa using w))
variable {A : CurveWithCusps X} {B : Set (Qb p)}
theorem exists_sheet_simple_zero_of_simple_root_normForm (l1 : L1) (br : LocalExpansionComparison) (p2 : p ≠ 2) (ft : A.J ≤ X.PointwiseFixingSubgroup {t}) (R : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) A.J r) {e : X.Au → ℤ_[p]} (hz : A.IsPadicClass p e) (rc : IsUnramifiedContinuousRep X t B A.J fun s => !![1, zC p (e s); 0, 1]) {c : κ → ℂ_[p]}
    (g : ∀ W ∈ X.PP t Bᶜ, W ∉ A.C ∧ (∀ i, G i ∈ W) ∧ cr X t 1 (fun s => zC p (e s)) W = ∑ i, X.ev W (G i) * c i) {N d} (h : IsNormFormQuotient t r G N d) {x₀ : ℂ_[p]} {b : ι → X.Ω} (b1 : ∀ j, ∀ s ∈ A.J, s (b j) = b j)
    (b2 : ∀ᶠ x in comap (algebraMap (Qb p) ℂ_[p]) (𝓝 x₀), x ∉ B ∧ ∀ W ∈ X.PP t {x}, ∃ π, gfP r b W π) (s : IsSimpleRootOffRoots (normFormEval (algebraMap _ _) c N) (d.map (algebraMap _ _)) x₀) {δ : ℝ} (d0 : 0 < δ) :
    ∃ (a ρ : Qb p) (W : X.ValuationRings) (b : X.Ω), ‖x₀ - a‖ < δ ∧ ‖ρ‖ < δ ∧ W ∉ A.C ∧ A.AllClassesExpandOnSheet (t - X.c a) W ρ b ∧ ∃ φ z, A.Lo (t - X.c a) W ρ b e 0 φ ∧ ‖z‖ ≤ ‖ρ‖ ∧ IsSimpleZeroOfDlogForm 0 φ z := by
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 b2)
  obtain ⟨ρ, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min e0 d0)
  obtain ⟨σ, hσ⟩ : ∃ σ : Qb p, σ = p ^ 2 * ρ := ⟨_, rfl⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 (hσ ▸ mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) (norm_pos_iff.1 r0))
  have s1 : ‖σ‖ ≤ ‖ρ‖ := by rw [hσ, norm_mul, ← Nat.cast_pow]; exact mul_le_of_le_one_left r0.le (IsUltrametricDist.norm_natCast_le_one _ _)
  obtain ⟨a, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt (x₀ - (σ : ℂ_[p])) s0
  rw [dist_eq_norm, sub_right_comm, ← coe_Qb_eq_algebraMap] at ha
  have ns : ‖(σ : ℂ_[p])‖ = ‖σ‖ := UniformSpace.Completion.norm_coe _
  have z0 : x₀ - a ≠ 0 := fun o => by simp [o, ns] at ha
  have z1 : ‖x₀ - a‖ ≤ ‖σ‖ := by simpa [ns, ha.le] using IsUltrametricDist.norm_add_le_max (x₀ - a - σ) σ
  have ht : Transcendental (Qb p) (t - X.c a) := fun o => rc.1 (by simpa [c_eq_algebraMap₂] using o.add (isAlgebraic_algebraMap a))
  have eΓ : X.PointwiseFixingSubgroup (insert (t - X.c a) X.ConstantField₃) = X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := Subgroup.ext fun s => by
    rw [mem_Fx_insert_Cs_iff, mem_Fx_insert_Cs_iff]; exact and_congr_left fun o => by rw [map_sub, o, sub_left_inj]
  have tr : ∀ W ∈ X.PP (t - X.c a) (closedBall 0 ‖ρ‖), W ∈ X.PP t Bᶜ ∧ X.ev W (t - X.c a) = X.ev W t - a ∧ ∃ π, gfP r b W π := fun W ⟨v, m, o⟩ => by
    replace m : t ∈ W := by simpa using add_mem m (c_mem_valuationSubring v a)
    rw [place_ev_sub v m (c_mem_valuationSubring v a), placeValue_const v] at o ⊢
    have := hε (y := algebraMap _ _ (X.ev W t)) ((IsUltrametricDist.dist_triangle_max _ (a : ℂ_[p]) _).trans_lt (lt_of_le_of_lt (max_le (by
      rw [dist_eq_norm, coe_Qb_eq_algebraMap, ← map_sub, norm_algebraMap']; simpa using o) (by rw [dist_eq_norm']; exact z1.trans s1)) (r1.trans_le (min_le_left _ _)))) _ rfl
    exact ⟨⟨v, m, this.1⟩, rfl, this.2 W ⟨v, m, rfl⟩⟩
  choose V v0 sh using exists_sheet_ev_eq_zero p2 ht (eΓ ▸ R) b1 (norm_pos_iff.1 r0) fun W w => (tr W w).2.2
  have nc : ∀ j, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c a) (V j) ρ (b j), W ∉ A.C := fun j W w => (g W (tr W (v0 j ▸ w.1)).1).1
  have al : ∀ j, A.AllClassesExpandOnSheet (t - X.c a) (V j) σ (b j) := fun j => hσ ▸ (l1 p X p2 A _ _ _ _ ⟨ht, fun s m => mem_Fx_iff_forall_apply_eq.2 fun _ o => o ▸ (mem_Fx_insert_Cs_iff.1 (eΓ.ge (re_le rc ft m))).1, v0 j, sh j, fun W w o => (nc j W w o).elim⟩).1
  have : ∀ j, ∃ φ, A.Lo (t - X.c a) (V j) σ (b j) e 0 φ := fun j => by
    obtain ⟨c, φ, o⟩ := (al j).2 e hz
    obtain rfl := (((l1 p X p2 A _ _ _ _ (al j).1).2 p X.ζ _ X.ep hz).2 c _ o.2).1.2 fun s m u => Hz_apply_eq_zero_of_mem_K hz (Subgroup.mem_sInf.2 fun H k => k.2.2 _ (sh j).2.1.1.1 (nc j _ (sh j).2.1) s m u)
    exact ⟨φ, o⟩
  choose φ lo using this
  refine (exists_simple_zero_of_isSimpleRootOffRoots_prod (N := normFormEval (algebraMap _ _) c N) (d := d.map (algebraMap _ _)) (a := a) (k := Fintype.card ι) s0 (fun j => (lo j).1) (fun u l => ?_) z1 z0 ((add_sub_cancel (a : ℂ_[p]) x₀).symm ▸ s)).elim fun j sz =>
    ⟨a, σ, V j, b j, (z1.trans s1).trans_lt (r1.trans_le (min_le_right _ _)), s1.trans_lt (r1.trans_le (min_le_right _ _)), nc j _ (sh j).2.1, al j, φ j, _, lo j, z1, sz⟩
  obtain ⟨W, w⟩ := (((ev_holds₂ p X p2).2 _ ht).2.1 u).1
  obtain ⟨w1, w2, π, pb, hπ⟩ := tr W (PP_mono (by simpa using l.trans s1) w)
  have gm : ∀ q i, r q (G i) ∈ W := fun q i => by simpa [mem_smul_valuationSubring_iff_inv_apply_mem] using (g _ (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 q)) w1)).2.1 i
  have eu : a + u = X.ev W t := by rw [← show _ = u from w.2.2, w2, add_sub_cancel]
  rw [← coe_Qb_add, eu, coe_Qb_eq_algebraMap, eval_normFormEval, normForm_eval_at_place_eq_mul_prod h w.1 w1.2.1 gm, eval_map, eval₂_at_apply, mul_assoc, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← pb.prod_comp]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  have m := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 (π j))) w1
  have et : X.ev ((r (π j))⁻¹ • W) t - a = u := by rw [ev_inv_smul_eq_ev_apply (R.1 _) w.1 (by rw [(mem_Fx_insert_Cs_iff.1 (R.1 _)).1]; exact w1.2.1), (mem_Fx_insert_Cs_iff.1 (R.1 _)).1, ← eu, add_sub_cancel_left]
  have := (br p X p2 A t a _ _ _ e 0 _ B (lo j) rc _ ⟨PP_mono (by simpa [v0] using l) (smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (eΓ.ge (R.1 (π j)))) w), by
    rw [ev_inv_smul_eq_ev_apply (R.1 _) w.1 (hπ j _).1]; simpa using (hπ j (π j)).2⟩ m.2.2).1
  rw [et, (g _ m).2.2, map_zero, zero_add] at this
  simp only [ev_inv_smul_eq_ev_apply (R.1 _) w.1 (gm _ _)] at this
  rw [← this, mul_comm]
  rfl
theorem sum_first_coeff_ne_zero (p2 : p ≠ 2) (ht : Transcendental (Qb p) t) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (fB : B.Finite) {V ρ b} (v0 : X.ev V t = 0) (sh : PadicSimpsonCocycles.IsSheetOverDisc X t ∅ J V ρ b) {H : X.Ω} (H0 : H ≠ 0) (H1 : H⁻¹ ∈ V) (H2 : ∀ s ∈ J, s H = H)
    {φ : κ → ℕ → ℂ_[p]} (bd : ∀ i, Bd (φ i) ‖ρ‖) {w : κ → ℂ_[p]} (h : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev W t ∉ B → (X.ev W t : ℂ_[p]) * X.ev W H = ∑ i, w i * ser (th (φ i)) (X.ev W t)) : ∑ i, w i * φ i 1 ≠ 0 := fun o => by
  have r0 := norm_pos_iff.2 sh.1
  have df : HasDerivAt (fun u => ∑ i, w i * ser (th (φ i)) u) 0 0 := by
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_sum fun i _ => ?_) o
    obtain ⟨D, a, -, c⟩ := exists_hasDerivAt_ser_euler r0 (bd i) (z := 0) (by simp)
    exact (c rfl ▸ a).const_mul _
  have cf : ∀ᶠ z in 𝓝[≠] (0 : Qb p), z ∉ B ∧ ∀ W ∈ X.PP t {z}, W.valuation H = 1 := (fB.eventually_cofinite_notMem.and (((ev_holds₂ p X p2).2 t ht).2.2 H H0)).filter_mono (nhdsNE_le_cofinite _)
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 cf)
  obtain ⟨σ, s0, s1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min e0 r0)
  obtain ⟨sh', sb⟩ := Sh_and_Sp_subset_of_norm_le sh (norm_pos_iff.1 s0) (s1.le.trans (min_le_right _ _))
  obtain ⟨M, hM⟩ := exists_norm_ev_le_on_sheet p2 ht le sh' (f := H⁻¹) fun W m => by
    by_cases z : X.ev W t = 0
    · obtain ⟨s, a, rfl⟩ := exists_smul_eq_of_ev_eq ht sh' sh'.2.1 m (v0.trans z.symm)
      rwa [← H2 s a, ← map_inv₀, apply_mem_smul_valuationSubring_iff]
    · rw [← W.valuation_le_one_iff, map_inv₀, (hε (lt_of_le_of_lt (v0 ▸ m.1.2.2) (s1.trans_le (min_le_left _ _))) z).2 W ⟨m.1.1, m.1.2.1, rfl⟩, inv_one]
  have tj : Tendsto (algebraMap (Qb p) ℂ_[p]) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨((continuous_algebraMap _ _).tendsto' 0 0 (map_zero _)).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun z m => (_root_.map_ne_zero _).2 m⟩
  obtain ⟨z, ⟨⟨z1, z2⟩, z3⟩, z4⟩ := ((((((hasDerivAt_iff_tendsto_slope_zero.1 df).comp tj).norm.mul_const M).eventually_lt_const (u := 1) (by simp)).and cf).and
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 s0))).and eventually_mem_nhdsWithin |>.exists
  obtain ⟨W, m, rfl⟩ := (sh'.2.2.2.1 z (v0 ▸ z3)).2.1
  obtain ⟨u1, u2⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero m.1.1).1 (z2.2 W ⟨m.1.1, m.1.2.1, rfl⟩)
  have := (hM W m).2
  rw [(inv_mem_and_ev_inv m.1.1 u1 u2).2, norm_inv, inv_le_iff_one_le_mul₀' (norm_pos_iff.2 u2)] at this
  have s0 : ∀ i, ser (th (φ i)) 0 = 0 := fun i => (tsum_congr fun k => by cases k <;> simp [th]).trans tsum_zero
  simp only [Function.comp_apply, zero_add, s0, mul_zero, Finset.sum_const_zero, sub_zero, ← coe_Qb_eq_algebraMap, ← h W (sb m) z2.1, smul_eq_mul] at z1
  rw [coe_Qb_eq_algebraMap, coe_Qb_eq_algebraMap, inv_mul_cancel_left₀ ((_root_.map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 z4), norm_algebraMap'] at z1
  exact z1.not_ge this
end ProPGrothendieck.CurvesOverTowers
