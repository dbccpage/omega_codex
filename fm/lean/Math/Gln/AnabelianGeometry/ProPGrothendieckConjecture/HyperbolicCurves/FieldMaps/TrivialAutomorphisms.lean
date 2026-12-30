import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EqualKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CohomologyDimension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.ConjugationGraph.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Places.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem hom_pow_ne_zero_of_pow_ne_zero {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {x : Q} {k j : ℕ} (hk : x ^ k ∈ O) (n : l (x ^ k) ≠ 0) (j0 : j ≠ 0) (hj : x ^ j ∈ O) : l (x ^ j) ≠ 0 := fun e => by
  have a := additive_cocycle_pow z hk j
  rw [← pow_mul, mul_comm, pow_mul, additive_cocycle_pow z hj, e, mul_zero] at a
  exact mul_ne_zero (Nat.cast_ne_zero.2 j0) n a.symm
theorem exists_openSubgroup_smul_div_eq_zpow_mul (hp : p ≠ 2) (A : Cu X Q) {y : Q} (hy : y ∈ O) (H : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ IsProportionalOnHoms p O (κ y) y) {a b : ℕ} {l m} (wl : A.HasWeight₂ O a l) (wm : A.HasWeight₂ O b m) (n : m y ≠ 0) :
    ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ ∈ U, σ • (l y / m y) = cyclotomicCharValue₂ σ ^ ((b : ℤ) - a) * (l y / m y) := by
  obtain ⟨S, fS, hS⟩ := nearOne_inter H (nearOne_inter wl.2 wm.2)
  obtain ⟨V, hV⟩ := (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.1 0).1
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer hV.1 fS
  refine ⟨U, fun σ hσ => ?_⟩
  obtain ⟨s, hs, -, rfl⟩ := hU σ hσ
  obtain ⟨⟨κ, g, pp⟩, w0, w1⟩ := hS s hs
  have e := pp l m wl.1 wm.1
  rw [w0 κ g y hy, w1 κ g y hy] at e
  change cyclotomicCharValue₂ (X.res s) ^ a * galoisRingHom₂ _ _ * _ = _ * (cyclotomicCharValue₂ (X.res s) ^ b * galoisRingHom₂ _ _) at e
  have n1 := character_ne_zero₂ (X.res s)
  have n2 : galoisRingHom₂ (X.res s) (m y) ≠ 0 := (map_ne_zero _).2 n
  rw [smul_eq_galoisRingHom, map_div₀, zpow_sub₀ n1, zpow_natCast, zpow_natCast]
  field_simp
  linear_combination e
variable [IsTopologicalGroup Q]
theorem map_mem_topologicalClosure_zpowers_of_zpow {x y v : Q} {f : Q → Q} (c : Continuous f) (h : ∀ k : ℤ, f (x ^ k) ∈ Subgroup.zpowers y) (m : v ∈ (Subgroup.zpowers x).topologicalClosure) :
    f v ∈ (Subgroup.zpowers y).topologicalClosure := map_mem_closure c m (by rintro _ ⟨k, rfl⟩; exact h k)
def autTrivialModSubgroup (W : Subgroup Q) : Subgroup (MulAut Q) where
  carrier := {α | ∀ x, x⁻¹ * α x ∈ W}
  one_mem' := fun x => by simp [W.one_mem]
  mul_mem' := fun {a b} h k x => by simpa [mul_assoc] using mul_mem (k x) (h (b x))
  inv_mem' := fun {a} h x => by simpa using inv_mem (h (a⁻¹ x))
variable [CompactSpace Q]
theorem relIndex_zy_T_ne_zero (W : OpenSubgroup Q) (ch : SubgroupLayerCondition W.toSubgroup) {N : Subgroup (MulAut Q)} (c : ∀ n ∈ N, Continuous n) : (autTrivialModSubgroup W.toSubgroup).relIndex N ≠ 0 := by
  have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
  have : Finite (N ⧸ (autTrivialModSubgroup W.toSubgroup).subgroupOf N) := Finite.of_injective (fun n (q : Q ⧸ W.toSubgroup) => (n.out.1 q.out : Q ⧸ W.toSubgroup)) fun n m e => by
    refine Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 fun u => (ch _ (c _ n.out.2) _).1 ?_)
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W.toSubgroup u
    have a := QuotientGroup.eq.1 (congrFun e u)
    rw [hw] at a
    simpa [mul_assoc] using mul_mem (mul_mem ((ch _ (c _ n.out.2) _).2 w.2) a) (inv_mem ((ch _ (c _ m.out.2) _).2 w.2))
  exact Subgroup.index_ne_zero_of_finite
theorem exists_openSubgroup_isProportionalOnHoms [TotallyDisconnectedSpace Q] (o : IsOpen (O : Set Q)) {y : Q} (hy : y ∈ O) (G : Q → Prop) (H : ∀ f : ℕ → Q, (∀ k, G (f k)) → ∃ k m, k ≠ m ∧ IsProportionalOnHoms p O (f k) (f m)) :
    ∃ W : OpenSubgroup Q, ∀ u, G u → y⁻¹ * u ∈ W → IsProportionalOnHoms p O u y := by
  by_contra! n
  obtain ⟨f, a, b⟩ := exists_seq_of_forall_finset_exists (fun u => G u ∧ ¬ IsProportionalOnHoms p O u y) (fun v u => ¬ IsProportionalOnHoms p O v u) fun s hs => by
    have : ∀ᶠ w in 𝓝 1, ∀ v ∈ s, ¬ IsProportionalOnHoms p O v (y * w) := (eventually_all_finset s).2 fun v hv => by
      have t := (hs v hv).2
      simp only [IsProportionalOnHoms, not_forall] at t
      obtain ⟨l, m, zl, zm, e⟩ := t
      have c : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → ContinuousAt (fun w => l (y * w)) 1 := fun l z =>
        ContinuousAt.comp (g := l) (by simpa using z.2.1.continuousAt (o.mem_nhds hy)) (continuous_const.mul continuous_id).continuousAt
      filter_upwards [(((continuousAt_const (y := l v)).mul (c m zm)).sub ((c l zl).mul (continuousAt_const (y := m v)))).eventually_ne (y := 0) (by simpa [sub_eq_zero] using e)] with w hw k
      exact hw (sub_eq_zero.2 (k l m zl zm))
    obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 this)
    obtain ⟨u, g, m, e⟩ := n K.toOpenSubgroup
    exact ⟨u, ⟨g, e⟩, by simpa using interior_subset (hK m)⟩
  obtain ⟨k, m, ne, e⟩ := H f fun k => (a k).1
  rcases ne.lt_or_gt with c | c
  · exact b _ _ c e
  · exact b _ _ c fun l m zl zm => (e l m zl zm).symm
end
section
variable {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V)
include S tg nc
theorem exists_subgroup_Ky_Nz_pow (qc : AnalyticAlgebraDomainProperties) (ga : GaloisActionAndLayers) (dq : ProperPointwiseDichotomy) (wf : FinitelyManyWalls) (gc : GoodLayersCofinal₂) {N : Subgroup (MulAut Y.Q)} {x : Y.Q} {T : Set X.Ω} (fT : T.Finite) (cN : ∀ n ∈ N, Continuous n) (inf : MulAut.conj.range.relIndex N = 0)
    (nm : ∀ κ ∈ galoisInducedSubgroup A T, ∀ n ∈ N, κ * n * κ⁻¹ ∈ N) (kp : ∀ n ∈ N, ∃ q, q * n x * q⁻¹ ∈ (Subgroup.zpowers x).topologicalClosure) (x1 : x ≠ 1) (V : OpenSubgroup Y.Q) :
    ∃ O : OpenSubgroup Y.Q, O ≤ V ∧ SubgroupLayerCondition O.toSubgroup ∧ CurveLayerCondition A O.toSubgroup ∧ ∃ j ≠ 0, IsSeenByHom p O.toSubgroup (x ^ j) ∧ HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ IsProportionalOnHoms p O.toSubgroup (κ (x ^ j)) (x ^ j) := by
  have nm' : ∀ O, A.AutomorphismSubgroupCondition₂ O N := fun O => ⟨T, fT, fun s hs κ g n hn => ⟨1, O.one_mem, by rw [map_one, one_mul]; exact nm κ ⟨s, hs, g⟩ n hn⟩⟩
  obtain ⟨O₀, l, m0, zl, l0⟩ := (gr_holds p Y x 1).1 x1
  obtain ⟨O, le, ch, ky, n, hn, tv, sc⟩ := gc p X Y S A tg nc N cN (nm' _) inf (V ⊓ O₀)
  obtain ⟨h, z, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨r, i, e, -, en⟩ := exists_en_of_two_le (h := h) (by obtain ⟨-, _, -, f⟩ := sx; exact f.1)
  obtain ⟨δ, d1, d2, d3⟩ := (dq p Y S O h z sx ch X A tg nc ky r i e (trivialOnHomsSubgroup₂ (p := p) ch _ cN) en (fun n h => h.1) (normalizes_trivialOnHomsSubgroup ch cN (nm' _))).resolve_left fun h => sc (h n ⟨tv, hn⟩)
  obtain ⟨ζ, so⟩ : ∃ ζ : CharacterSpace₂ p O.toSubgroup, MatricesSpanTop O.toSubgroup z i e (trivialOnHomsSubgroup₂ (p := p) ch _ cN) ζ := by
    by_contra k
    exact (qc p Y S O h z sx ch).2.1 ⟨δ, d1, d2, fun ζ t d => k ⟨ζ, d3 ζ t d⟩⟩
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  obtain ⟨j, j0, -, hj⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
  have zl' := d1_mono (N := O.toSubgroup) (fun u hu => (le hu).2) zl fun _ _ => rfl
  have l1 := hom_pow_ne_zero_of_pow_ne_zero zl (k := 1) (by rwa [pow_one]) (by rwa [pow_one]) j0.ne' (le hj).2
  obtain ⟨W, hW⟩ := exists_openSubgroup_isProportionalOnHoms O.isOpen hj (fun u => IsSeenByHom p O.toSubgroup u ∧ ∀ n ∈ trivialOnHomsSubgroup₂ (p := p) ch _ cN, ∃ q, q * n u * q⁻¹ ∈ (Subgroup.zpowers u).topologicalClosure) fun f hf => wf p Y S O h z sx ch r i e _ ζ f en so (fun n h => h.1) hf
  refine ⟨O, fun u hu => (le hu).1, ch, ky, j, j0.ne', ⟨hj, l, zl', l1⟩, nearOne_mono (nearOne_inter ((ga p X Y.odd _ A tg).2.2.1 W).1 (R' := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, fT, fun _ => id⟩) ?_⟩
  rintro s ⟨⟨κ, g, t⟩, hs⟩
  have ci := continuous_mulAut_inv₃ g.1
  refine ⟨κ, g, hW _ ⟨⟨(ch κ g.1 _).2 hj, _, zc_comp_mulAut_of_mapsTo zl' ci fun u => (ch _ ci u).2, by simpa using l1⟩, fun n hn => ?_⟩ (t _)⟩
  obtain ⟨q, hq⟩ := kp _ (nm _ (inv_mem ⟨s, hs, g⟩) n hn.2)
  refine ⟨κ q, ?_⟩
  simpa [conj_pow] using map_mem_topologicalClosure_zpowers_of_zpow (y := κ (x ^ j)) (f := fun u => κ (u ^ j)) (g.1.comp (continuous_pow j)) (fun k => ⟨k, by
    beta_reduce
    rw [← map_zpow, ← zpow_natCast, ← zpow_natCast, zpow_comm]⟩) hq
omit S tg nc in
theorem bz_eq_sum_ev (O : OpenSubgroup Y.Q) {m n : ℕ} {e : Fin m → Y.Q → ℂ_[p]} {l : Fin n → Y.Q → ℂ_[p]} {G : Fin n → X.Ω} (he : ∀ i, A.HasWeight₂ O.toSubgroup 0 (e i) ∧ A.bz 1 (e i) = 0)
    (hl : ∀ i, A.HasWeight₂ O.toSubgroup 1 (l i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (G i)) {c : Y.Q → ℂ_[p]} {a : Fin m → ℂ_[p]} {b : Fin n → ℂ_[p]} (h : ∀ u ∈ O, c u = ∑ i, a i * e i u + ∑ i, b i * l i u) (V : A.P) :
    A.bz 1 c V = ∑ i, b i * X.ev V.1 (G i) := by
  obtain ⟨s1, s2⟩ := q3_sum Y.odd A O.isOpen (d1_zero _) (Sum.elim a b) (Sum.elim e l) (fun i => i.rec (fun i => (he i).1.1) fun i => (hl i).1.1) .univ
  rw [← show A.bz 1 _ = A.bz 1 c from ((co_holds p X Y.odd _ _ _ _ _ A.mp O).2 1 _ s1).1 1 c (fun _ _ => rfl) fun u hu => by simp [h u hu], s2]
  simp [(he _).2, (hl _).2]
omit S tg nc in
theorem weightZero_eq_zero_of_isProportionalOnHoms (tt : TT) {O : Subgroup Y.Q} {y} (hy : y ∈ O) (H : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ IsProportionalOnHoms p O (κ y) y) {e l} (we : A.HasWeight₂ O 0 e) (wl : A.HasWeight₂ O 1 l) (n : l y ≠ 0) : e y = 0 := by
  obtain ⟨U, hU⟩ := exists_openSubgroup_smul_div_eq_zpow_mul Y.odd A hy H we wl n
  exact (div_eq_zero_iff.1 ((tt p U _ Y.odd).1 _ hU (by simp))).resolve_right n
theorem exists_good_form_hom_eq_zero (tt : TT) (ga : GaloisActionAndLayers) (we : WeightsZeroAndOne₂) (g1 : G1) (ax : AxSenTateInvariants) (O : OpenSubgroup Y.Q) (ch : SubgroupLayerCondition O.toSubgroup) {x y : Y.Q} (hx : x ∉ O) (hy : y ∈ O) (cm : x⁻¹ * y * x = y)
    (H : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ IsProportionalOnHoms p O.toSubgroup (κ y) y) {l₀} (w₀ : A.HasWeight₂ O.toSubgroup 1 l₀) (n₀ : l₀ y ≠ 0) :
    ∃ G l, A.Gd O.toSubgroup G ∧ NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ (∀ V, A.bz 1 l V = X.ev V G) ∧ l y = 0 := by
  have hp := Y.odd
  obtain ⟨m, n, e, l, G, li, lw, he, hl, ex⟩ := we p X hp _ A tg ⟨O, ⟨fun u hu q => (ch _ (continuous_mulAut_conj q) u).2 hu⟩⟩
  have Gm : ∀ i, ∀ V : A.P, G i ∈ V.1 := fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1
  have : ∀ i, ∃ a : Qb p, l i y / l₀ y = a := fun i => by
    obtain ⟨U, hU⟩ := exists_openSubgroup_smul_div_eq_zpow_mul hp A hy H (hl i).1 w₀ n₀
    exact ax p U _ fun σ h => by simpa using hU σ h
  choose r hr using this
  obtain ⟨g, hg⟩ := (Fintype.linearCombination (Qb p) G).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a h => funext (Fintype.linearIndependent_iff.1 li a h))
  have la : ∀ a : Fin n → Qb p, (Fintype.linearCombination (Qb p) r ∘ₗ g) (∑ i, a i • G i) = 0 ↔ ∑ i, (a i : ℂ_[p]) * l i y = 0 := fun a => by
    rw [LinearMap.comp_apply, show g (∑ i, a i • G i) = a from LinearMap.congr_fun hg a, Fintype.linearCombination_apply, ← (algebraMap (Qb p) ℂ_[p]).injective.eq_iff, map_sum, map_zero,
      ← mul_eq_zero_iff_right n₀, Finset.sum_mul, Finset.sum_congr rfl]
    intro i _
    rw [smul_eq_mul, map_mul, mul_assoc, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← hr, div_mul_cancel₀ _ n₀]
  have ev : ∀ (a : Fin n → Qb p) (V : A.P), (X.ev V.1 (∑ i, a i • G i) : ℂ_[p]) = ∑ i, (a i : ℂ_[p]) * X.ev V.1 (G i) := fun a V => by
    simp only [Algebra.smul_def, PadicComplex.coe_eq, ← map_mul, ← map_sum]
    exact congrArg _ ((place_ev_sum V.2.1 _ _ fun i _ => mul_mem (c_mem_valuationSubring V.2.1 _) (Gm i V)).trans (Finset.sum_congr rfl fun i _ => place_ev_c_mul V.2.1 _ (Gm i V)))
  have K : ∀ F, A.Lw O.toSubgroup F → (Fintype.linearCombination (Qb p) r ∘ₗ g) F = 0 → ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ (∀ V, A.bz 1 l V = X.ev V F) ∧ l y = 0 := fun F f o => by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((lw F).1 f)
    exact ⟨_, (q3_sum hp A O.isOpen (d1_zero _) (fun i => (a i : ℂ_[p])) l (fun i => (hl i).1.1) .univ).1,
      fun V => (bz_eq_sum_ev O he hl (a := 0) (fun u _ => by simp) V).trans (ev a V).symm, by simpa using (la a).1 o⟩
  obtain ⟨s, hs, rfl⟩ := (ga p X hp _ A tg).1 x
  obtain ⟨h, z, sx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨F, f, o⟩ := g1 p Y S O h z sx ch X A tg nc _ s hs hx fun F f o => by
    obtain ⟨c, zc, bc, c0⟩ := K F f o
    have fx : ∀ s ∈ A.J, s ∈ X.PointwiseFixingSubgroup (insert A.t X.ConstantField₃) := fun s m => mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (A.mp.ft m) _ rfl, mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 m)⟩
    obtain ⟨⟨a, b⟩, hb, -⟩ := ex _ (zc_comp_mulAut_of_mapsTo zc (continuous_mulAut_conj (A.π s)⁻¹) fun u => (ch _ (continuous_mulAut_conj _) u).2)
    simp only [Function.comp_apply, MulAut.conj_apply, inv_inv] at hb
    have E : ∀ W : A.P, s F ∈ W.1 ∧ (X.ev W.1 (s F) : ℂ_[p]) = ∑ i, b i * X.ev W.1 (G i) := fun W => by
      let V : A.P := ⟨_, smul_mem_PP_of_mem_Fx_insert_Cs (fx _ (inv_mem hs)) W.2⟩
      have w : W.1 = s • V.1 := (smul_inv_smul s _).symm
      refine ⟨w ▸ apply_mem_smul_valuationSubring_iff.2 (f.2.1 V), ?_⟩
      rw [← bz_eq_sum_ev O he hl hb W, show A.bz 1 _ W = _ from ((co_holds p X hp _ _ _ _ _ A.mp O).2 1 c zc).2.2.2 s hs V W w, w, ev_smul_apply_of_fixes_c V.2.1 (mem_Fx_insert_Cs_iff.1 (fx s hs)).2 (f.2.1 V)]
      exact (bc V).symm
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (show s F ∈ Submodule.span (Qb p) (Set.range G) from by_contra fun k => by
      simpa using congrFun (eq_zero_of_sum_eval_eq_zero hp A.mp.rc.1 A.mp.rc.2.1 (li.finCons k) (Fin.cases (fun V => (E V).1) Gm) (a := Fin.cons (-1) b) fun V => by
        simp [Fin.sum_univ_succ, (E V).2]) 0)
    have : (fun i => (d i : ℂ_[p])) - b = 0 := eq_zero_of_sum_eval_eq_zero hp A.mp.rc.1 A.mp.rc.2.1 li Gm fun V => by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ← ev, hd, (E V).2, sub_self]
    have t := hb y hy
    rw [cm, c0, Finset.sum_eq_zero fun i _ => by rw [weightZero_eq_zero_of_isProportionalOnHoms tt hy H (he i).1 w₀ n₀, mul_zero], zero_add, ← sub_eq_zero.1 this] at t
    rw [← hd, la, ← t]
  obtain ⟨c, k⟩ := K F f.1 o
  exact ⟨F, c, f, k⟩
theorem eq_one_of_stable_cyclic_subgroup_class (qc : AnalyticAlgebraDomainProperties) (tt : TT) (ga : GaloisActionAndLayers) (we : WeightsZeroAndOne₂) (dq : ProperPointwiseDichotomy) (wf : FinitelyManyWalls) (gc : GoodLayersCofinal₂) (y0 : Y0) (g1 : G1) (y1 : Y1) (ax : AxSenTateInvariants) {N : Subgroup (MulAut Y.Q)} {x : Y.Q} (U : OpenSubgroup Y.Q)
    (cN : ∀ n ∈ N, Continuous n) (inf : MulAut.conj.range.relIndex N = 0) (nm : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ n ∈ N, κ * n * κ⁻¹ ∈ N)
    (kp : ∀ n ∈ N, (∀ u, u⁻¹ * n u ∈ U) → ∃ q, q * n x * q⁻¹ ∈ (Subgroup.zpowers x).topologicalClosure) : x = 1 := by
  by_contra x1
  have hp := Y.odd
  obtain ⟨T, fT, nm⟩ := nm
  obtain ⟨W, lW, cW⟩ := ((ga p X hp _ A tg).2.2.1 U).2.1
  have L := exists_subgroup_Ky_Nz_pow S tg nc qc ga dq wf gc (N := autTrivialModSubgroup W.toSubgroup ⊓ N) fT (fun n h => cN n h.2) ((mul_eq_zero.1 ((Subgroup.relIndex_inf_mul_relIndex _ _ _).trans
    (Subgroup.relIndex_eq_zero_of_le_left inf_le_left inf))).resolve_right (relIndex_zy_T_ne_zero W cW cN))
    (fun κ ⟨s, hs, g⟩ n h => ⟨fun u => by simpa using (cW κ g.1 _).2 (h.1 (κ⁻¹ u)), nm s hs κ g n h.2⟩) (fun n h => kp n h.2 fun u => lW (h.1 u)) x1
  have sy := fun O : OpenSubgroup Y.Q => (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨O, -, ch, ky, j, -, nz, -⟩ := L ⊤
  obtain ⟨h, z, sx⟩ := sy O
  obtain ⟨N₁, k, l, m1, wl, n1⟩ := y0 p Y S O h z sx ch X A tg nc ky _ nz
  rw [← pow_mul] at m1 n1
  have R : ∀ O : OpenSubgroup Y.Q, O ≤ N₁.toOpenSubgroup → A.HasWeight₂ O.toSubgroup 1 l := fun O le =>
    ⟨d1_mono le wl.1 fun _ _ => rfl, nearOne_mono wl.2 fun s a κ g u hu => a κ g u (le hu)⟩
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {x}ᶜ) isOpen_compl_singleton (Ne.symm x1)
  obtain ⟨O, le, ch, -, j, j0, nz, H⟩ := L (N₁.toOpenSubgroup ⊓ K.toOpenSubgroup)
  obtain ⟨G, c, gd, zc, bc, c0⟩ := exists_good_form_hom_eq_zero S tg nc tt ga we g1 ax O ch (fun m => hK (a := x) (le m).2 rfl) nz.1 (by group) H (R O fun u hu => (le hu).1) (hom_pow_ne_zero_of_pow_ne_zero wl.1 m1 n1 j0 (le nz.1).1)
  obtain ⟨h, z, sx⟩ := sy O
  obtain ⟨N₂, k, m, m2, zm, bm, n2⟩ := y1 p Y S O h z sx ch X A tg nc _ G c nz gd zc bc c0
  rw [← pow_mul] at m2 n2
  obtain ⟨O, le, ch, -, j, j0, nz, H⟩ := L (N₁.toOpenSubgroup ⊓ N₂.toOpenSubgroup)
  obtain ⟨_, _, e, l', G, li, lw, he, hl, ex⟩ := we p X hp _ A tg ⟨O, ⟨fun u hu q => (ch _ (continuous_mulAut_conj q) u).2 hu⟩⟩
  obtain ⟨⟨a, b⟩, hb, -⟩ := ex m (d1_mono (fun u hu => (le hu).2) zm fun _ _ => rfl)
  obtain rfl : b = 0 := eq_zero_of_sum_eval_eq_zero hp A.mp.rc.1 A.mp.rc.2.1 li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) fun V => (bz_eq_sum_ev O he hl hb V).symm.trans (congrFun bm V)
  refine hom_pow_ne_zero_of_pow_ne_zero zm m2 n2 j0 (le nz.1).2 ?_
  simp [hb _ nz.1, fun i => weightZero_eq_zero_of_isProportionalOnHoms tt nz.1 H (he i).1 (R O fun u hu => (le hu).1) (hom_pow_ne_zero_of_pow_ne_zero wl.1 m1 n1 j0 (le nz.1).1)]
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem noStableCyclicSubgroupClass_of_axSenTateInvariants (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (dq : ProPGrothendieck.HyperbolicCurves.ProperPointwiseDichotomy) (wf : ProPGrothendieck.HyperbolicCurves.FinitelyManyWalls) (gc : ProPGrothendieck.HyperbolicCurves.GoodLayersCofinal₂)
    (y0 : ProPGrothendieck.HyperbolicCurves.Y0) (g1 : ProPGrothendieck.HyperbolicCurves.G1) (y1 : ProPGrothendieck.HyperbolicCurves.Y1) (ax2 : ProPGrothendieck.HyperbolicCurves.AxSenTateInvariants) : ProPGrothendieck.HyperbolicCurves.NoStableCyclicSubgroupClass := by
  obtain ⟨-, -, -, qc, tt, -, ga, we, -⟩ := hY
  intro p _ Ω Q _ _ _ _ _ _ _ _ _ M h N x S U hp G na cN _ inf nm kp
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨_, _, t, B, π, mp, i⟩ := existsUnramifiedContinuousMap_holds p X hp M ∅ Q h G
  let A : Cu X Q := ⟨t, B, _, π, mp⟩
  have tg : A.IsProPGroupOfCurve₂ := ⟨M, ∅, h, G, rfl, i⟩
  have pi := mem_J_and_proj_eq (A := A) rfl i
  have nm' : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ n ∈ N, κ * n * κ⁻¹ ∈ N := ⟨S, S.finite_toSet, fun s m κ g => nm s κ (mem_Fx_iff_forall_apply_eq.1 m) fun u => by
    obtain ⟨a, -, c⟩ := g.2 _ (pi u).1
    obtain ⟨v, e⟩ := exists_galois_elem_eq_of_mem_J (A := A) i a
    rw [e, (pi v).2, (pi u).2] at c
    exact ⟨v, fun x => (AlgEquiv.congr_fun e (s x)).symm.trans (congrArg (fun y => s (u.1 y)) (s.symm_apply_apply x)), c⟩⟩
  have nc : ∀ V, ¬ A.IsCuspPlace V := by
    rintro V ⟨v, s, m, b, n⟩
    obtain ⟨w, rfl⟩ := exists_galois_elem_eq_of_mem_J (A := A) i m
    have : w ∈ h.ker := G.2.2.2 ▸ Subgroup.mem_sInf.2 fun N hN => hN.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v) id _ ((inertia_iff_decomposition v _).2 fun z => (smul_valuationSubring_eq_iff₂.1 b z).symm)
    exact n ((pi w).2.trans this)
  obtain ⟨g, a, b, hQ, s, ⟨T⟩⟩ := isProPSurfaceGroup_of_complete_curve hp tg (by
    obtain ⟨x, y, n⟩ := na
    obtain ⟨x, rfl⟩ := G.2.2.1 x
    obtain ⟨y, rfl⟩ := G.2.2.1 y
    exact ⟨_, (pi x).1, _, (pi y).1, by rwa [(pi x).2, (pi y).2]⟩) nc
  exact eq_one_of_stable_cyclic_subgroup_class (Y := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hQ, sf := s }) T tg nc qc tt ga we dq wf gc y0 g1 y1 ax2 U cN inf nm' kp
end ProPGrothendieck.HyperbolicCurves
