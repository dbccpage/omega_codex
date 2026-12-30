import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Representatives
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GenericPoints

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {V : X.ValuationRings}
theorem eventually_norm_lt_one_of_rational_vanishing (ht : Transcendental (Qb p) t) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) {f : X.Ω} (h : f ∈ (Qb p)⟮t⟯) (k : f ∈ V) (e : X.ev V f = 0) :
    ∀ᶠ z in 𝓝 (X.ev V t), ∀ W ∈ X.PP t {z}, f ∈ W ∧ ‖X.ev W f‖ < 1 := by
  obtain ⟨P, Q, q, c, rfl⟩ := exists_monic_coprime_aeval_div ht h
  have n := denom_eval_ne_zero_of_mem_place ht v m q.ne_zero c k
  rw [(value_aeval_div v m P n).2] at e
  have a : ContinuousAt (fun z => ‖P.eval z / Q.eval z‖) (X.ev V t) := (P.continuous.continuousAt.div Q.continuous.continuousAt n).norm
  filter_upwards [Q.continuous.continuousAt.eventually_ne n, a.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [e])] with z h1 h2 W w
  obtain ⟨w1, w2, rfl⟩ := w
  rw [(value_aeval_div w1 w2 P h1).2]
  exact ⟨(value_aeval_div w1 w2 P h1).1, h2⟩
theorem eventually_norm_lt_one_of_vanishing_on_fibre (ht : Transcendental (Qb p) t) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (m : t ∈ V) {f : X.Ω} (h : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s f ∈ V ∧ X.ev V (s f) = 0) :
    ∀ᶠ z in 𝓝 (X.ev V t), ∀ W ∈ X.PP t {z}, f ∈ W ∧ ‖X.ev W f‖ < 1 := by
  obtain ⟨C, hC, e⟩ := prod_conjugates_eq_map_minpoly ht f
  have hc : ∀ y ∈ C, y ∈ V ∧ X.ev V y = 0 := fun y o => by obtain ⟨s, a, rfl⟩ := (hC y).1 o; exact h s a
  set P := ∏ y ∈ C, (Polynomial.X - Polynomial.C y) with hP
  have mo : P.Monic := Polynomial.monic_prod_X_sub_C _ _
  have dg : P.natDegree = C.card := by rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]; simp
  have z : f ^ C.card + ∑ i ∈ Finset.range C.card, P.coeff i * f ^ i = 0 := by
    have : P.eval f = 0 := by
      rw [hP, Polynomial.eval_prod]; exact Finset.prod_eq_zero ((hC f).2 ⟨1, one_mem _, rfl⟩) (by simp)
    rwa [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, mo.coeff_natDegree, dg, one_mul, add_comm] at this
  have A : ∀ i ∈ Finset.range C.card, ∀ᶠ z in 𝓝 (X.ev V t), ∀ W ∈ X.PP t {z}, P.coeff i ∈ W ∧ ‖X.ev W (P.coeff i)‖ < 1 := fun i o => by
    have := value_coeff_prod_X_sub_C v C id (fun y o => (hc y o).1) i
    refine eventually_norm_lt_one_of_rational_vanishing ht v m (by rw [e, Polynomial.coeff_map]; exact Subtype.prop _) this.1 (this.2.trans ?_)
    rw [Finset.prod_congr rfl (g := fun _ => Polynomial.X) fun y o => by simp [(hc y o).2]]
    simp [Polynomial.coeff_X_pow, (Finset.mem_range.1 o).ne]
  filter_upwards [(Finset.eventually_all _).2 A] with x hx W w
  have fw : f ∈ W := (W.valuation_le_one_iff _).1 (valuation_root_le_of_coeff_le W.valuation z fun i o => by
    rw [one_pow]; exact (W.valuation_le_one_iff _).2 (hx i (Finset.mem_range.2 o) W w).1)
  refine ⟨fw, not_le.1 fun l => ?_⟩
  have mm : ∀ i ∈ Finset.range C.card, P.coeff i * f ^ i ∈ W := fun i o => mul_mem (hx i o W w).1 (pow_mem fw i)
  have := congrArg (fun y => ‖X.ev W y‖) (eq_neg_of_add_eq_zero_left z)
  simp only [place_ev_neg w.1 (sum_mem mm), place_ev_sum w.1 _ _ mm, place_ev_pow w.1 fw, norm_neg, norm_pow] at this
  refine this.not_gt (Finset.sum_induction _ (fun y : Qb p => ‖y‖ < ‖X.ev W f‖ ^ C.card) (fun a b k k' => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt k k'))
    (by rw [norm_zero]; positivity) fun i o => ?_)
  rw [place_ev_mul w.1 (hx i o W w).1 (pow_mem fw i), place_ev_pow w.1 fw, norm_mul, norm_pow]
  exact (mul_lt_of_lt_one_left (by positivity) (hx i o W w).2).trans_le (pow_le_pow_right₀ l (Finset.mem_range.1 o).le)
theorem exists_separating_element (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (v : IsPlaceTrivialOnConstants ℚ_[p] V) {T : Set X.Ω} (i : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T))
    {σ : X.Au} (a : σ ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (n : σ ∉ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T)) :
    ∃ b, (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T), s b = b) ∧ (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s b ∈ V) ∧ X.ev V b = 1 ∧ X.ev V (σ b) = 0 := by
  have le : X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T) ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := Fx_le_Fx_of_subset Set.subset_union_left
  obtain ⟨f, hf, d⟩ : ∃ f, (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T), s f = f) ∧ ¬ (f ∈ V ↔ σ f ∈ V) := by
    by_contra! o
    have := isGalois_intermediateField_of_mem ev hp ht (subset_adjoin ℚ_[p] (insert t X.ConstantField₃ ∪ T) (.inl (.inl rfl)))
    obtain ⟨g, e⟩ := exists_smul_valuationSubring_eq (M := adjoin ℚ_[p] (insert t X.ConstantField₃ ∪ T)) V (σ⁻¹ • V) fun x => by
      rw [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv]; exact o _ fun s hs => apply_eq_self_of_mem_Fx_of_mem_adjoin hs x.2
    have j : (galEquivFixingSubgroup _ g).1 ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T) := Fx_adjoin_eq (X := X) _ ▸ (galEquivFixingSubgroup _ g).2
    have e' : (galEquivFixingSubgroup _ g).1 • V = σ⁻¹ • V := e
    exact n ((mul_mem_cancel_right j).1 (i _ (mul_mem a (le j)) (by rw [mul_smul, e', smul_inv_smul])))
  obtain ⟨c, hc⟩ := ((finite_orbit_Fx_singleton ev hp ht f).image (X.ev V)).exists_notMem
  have A : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s (f - X.c c)⁻¹ ∈ V ∧ (X.ev V (s (f - X.c c)⁻¹) = 0 ↔ s f ∉ V) := fun s hs => by
    rw [map_inv₀, map_sub, (mem_Fx_insert_Cs_iff.1 hs).2]
    by_cases o : s f ∈ V
    · have : X.ev V (s f - X.c c) ≠ 0 := by
        rw [place_ev_sub v o (c_mem_valuationSubring v c), placeValue_const v, sub_ne_zero]
        exact fun e => hc ⟨_, ⟨s, mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 hs).1, rfl⟩, e⟩
      have k := inv_mem_and_ev_inv v (sub_mem o (c_mem_valuationSubring v c)) this
      exact ⟨k.1, by simp [k.2, this, o]⟩
    · have k := inv_mem_and_ev_inv_eq_zero_of_notMem v (f := s f - X.c c) fun q => o (by simpa using add_mem q (c_mem_valuationSubring v c))
      exact ⟨k.1, by simp [k.2, o]⟩
  have hg : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T), s (f - X.c c)⁻¹ = (f - X.c c)⁻¹ := fun s hs => by rw [map_inv₀, map_sub, (mem_Fx_insert_Cs_iff.1 (le hs)).2, hf s hs]
  generalize (f - X.c c)⁻¹ = g at A hg
  have A1 : g ∈ V ∧ (X.ev V g = 0 ↔ f ∉ V) := A 1 (one_mem _)
  have ne : X.ev V g - X.ev V (σ g) ≠ 0 := fun e => d (not_iff_not.1 (by rw [← A1.2, ← (A σ a).2, sub_eq_zero.1 e]))
  refine ⟨X.c (X.ev V g - X.ev V (σ g))⁻¹ * (g - X.c (X.ev V (σ g))), fun s hs => ?_, fun s hs => ?_, ?_, ?_⟩
  · rw [map_mul, map_sub s, hg s hs, (mem_Fx_insert_Cs_iff.1 (le hs)).2, (mem_Fx_insert_Cs_iff.1 (le hs)).2]
  · rw [map_mul, map_sub s, (mem_Fx_insert_Cs_iff.1 hs).2, (mem_Fx_insert_Cs_iff.1 hs).2]
    exact mul_mem (c_mem_valuationSubring v _) (sub_mem (A s hs).1 (c_mem_valuationSubring v _))
  · rw [place_ev_c_mul v _ (sub_mem A1.1 (c_mem_valuationSubring v _)), place_ev_sub v A1.1 (c_mem_valuationSubring v _), placeValue_const v, inv_mul_cancel₀ ne]
  · rw [map_mul, map_sub σ, (mem_Fx_insert_Cs_iff.1 a).2, (mem_Fx_insert_Cs_iff.1 a).2, place_ev_c_mul v _ (sub_mem (A σ a).1 (c_mem_valuationSubring v _)), place_ev_sub v (A σ a).1 (c_mem_valuationSubring v _), placeValue_const v, sub_self, mul_zero]
theorem exists_element_separating_conjugates (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (v : IsPlaceTrivialOnConstants ℚ_[p] V) {T : Set X.Ω} (fT : T.Finite) {J : Subgroup X.Au} (hJ : J = X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T))
    (i : ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ J) :
    ∃ b, (∀ s ∈ J, s b = b) ∧ X.ev V b = 1 ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s b ∈ V ∧ (s ∉ J → X.ev V (s b) = 0) := by
  subst hJ
  have := finiteIndex_Fx_subgroupOf ev hp ht (J := X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (Fx_le_Fx_of_subset (by simp)) fT
  have := Fintype.ofFinite (X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⧸ (X.PointwiseFixingSubgroup T).subgroupOf _)
  have R := isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (X.PointwiseFixingSubgroup T)
  generalize (fun q : X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ⧸ (X.PointwiseFixingSubgroup T).subgroupOf _ => (q.out : X.Au)) = r at R
  have : ∀ q, ∃ b, (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T), s b = b) ∧ (∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s b ∈ V) ∧ X.ev V b = 1 ∧ (r q ∉ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T) → X.ev V (r q b) = 0) := fun q => by
    by_cases n : r q ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T)
    · exact ⟨1, fun s _ => map_one s, fun s _ => by rw [map_one]; exact one_mem _, placeValue_one v, fun o => (o n).elim⟩
    · exact (exists_separating_element ev hp ht v i (R.1 q) n).imp fun b h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩
  choose b b1 b2 b3 b4 using this
  refine ⟨∏ q, b q, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · rw [map_prod]; exact Finset.prod_congr rfl fun q _ => b1 q s hs
  · rw [place_ev_prod v _ b fun q _ => b2 q 1 (one_mem _)]; simp [b3]
  · rw [map_prod, place_ev_prod v _ _ fun q _ => b2 q s hs]
    refine ⟨prod_mem fun q _ => b2 q s hs, fun n => ?_⟩
    obtain ⟨q, hq, -⟩ := R.2 s hs
    have j : (r q)⁻¹ * s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃ ∪ T) := by rw [Fx_union_eq_inf]; exact Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (R.1 q)) hs, hq⟩
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    rw [← b4 q fun o => n (by simpa using mul_mem o j)]
    conv_rhs => rw [← b1 q _ j, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
theorem one_le_norm_of_norm_sub_one_lt_one {x : Qb p} (h : ‖x - 1‖ < 1) : 1 ≤ ‖x‖ := not_lt.1 fun l => by
  have := IsUltrametricDist.norm_add_le_max x (-(x - 1))
  rw [norm_neg, show x + -(x - 1) = 1 by ring, norm_one] at this
  exact (max_lt l h).not_ge this
end
theorem exists_separating_at_place (ev : PlaceValuesAndConjugacy) : SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → J ≤ X.PointwiseFixingSubgroup {t} → ∀ V ∈ X.PP t Bᶜ, ∃ r b, IsSheetOverDisc X t B J V r b := by
  intro p _ X hp t B J n ρ ⟨ht, fB, j1, _, _, op, un⟩ j2 V ⟨v, m, vB⟩
  obtain ⟨S, fS, hS⟩ := op 1 one_pos
  have le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := by rw [Fx_insert_eq_inf]; exact le_inf j2 j1
  obtain ⟨T, fT, hJ, -⟩ := exists_finite_eq_Fx_union ev hp ht (Set.mem_insert t X.ConstantField₃) fS (U := J)
    (fun s hs => (hS s (Fx_le_Fx_of_subset (Set.union_subset Set.subset_union_right fun _ o => .inl (.inr o)) hs)).1) le
  obtain ⟨b, b1, b2, b3⟩ := exists_element_separating_conjugates ev hp ht v fT hJ fun s hs e => (un V ⟨v, m, vB⟩ s hs e).1
  obtain ⟨C, hC, -⟩ := prod_conjugates_eq_map_minpoly ht b
  have E1 := eventually_norm_lt_one_of_vanishing_on_fibre ht v m (f := b * (b - 1)) fun s hs => by
    have k := sub_mem (b3 s hs).1 (one_mem V)
    rw [map_mul, map_sub, map_one, place_ev_mul v (b3 s hs).1 k, place_ev_sub v (b3 s hs).1 (one_mem _), placeValue_one v]
    refine ⟨mul_mem (b3 s hs).1 k, ?_⟩
    by_cases o : s ∈ J
    · rw [b1 s o, b2, sub_self, mul_zero]
    · rw [(b3 s hs).2 o, zero_mul]
  have E2 := eventually_norm_lt_one_of_vanishing_on_fibre ht v m (f := ∏ y ∈ C, (y - 1)) fun s hs => by
    have k : ∀ y ∈ C, s (y - 1) ∈ V := fun y o => by
      obtain ⟨u, a, rfl⟩ := (hC y).1 o
      rw [map_sub, map_one]; exact sub_mem (b3 _ (mul_mem hs a)).1 (one_mem _)
    rw [map_prod, place_ev_prod v _ _ k]
    refine ⟨prod_mem k, Finset.prod_eq_zero ((hC _).2 ⟨s⁻¹, inv_mem hs, rfl⟩) ?_⟩
    rw [map_sub, map_one, ← AlgEquiv.mul_apply, mul_inv_cancel, place_ev_sub v (b3 _ (one_mem _)).1 (one_mem _), placeValue_one v]
    exact sub_eq_zero.2 b2
  have E3 : ∀ y ∈ C, ∀ᶠ z in 𝓝 (X.ev V t), y ≠ b → ∀ W ∈ X.PP t {z}, b * y ∈ W ∧ ‖X.ev W (b * y)‖ < 1 := fun y o => by
    obtain ⟨u, a, rfl⟩ := (hC y).1 o
    by_cases o : u ∈ J
    · exact .of_forall fun _ h => (h (b1 u o)).elim
    refine (eventually_norm_lt_one_of_vanishing_on_fibre ht v m fun s hs => ?_).mono fun _ h _ => h
    have k := b3 _ (mul_mem hs a)
    rw [map_mul, ← AlgEquiv.mul_apply, place_ev_mul v (b3 s hs).1 k.1]
    refine ⟨mul_mem (b3 s hs).1 k.1, ?_⟩
    by_cases o' : s ∈ J
    · rw [k.2 (mt (mul_mem_cancel_left o').1 o), mul_zero]
    · rw [(b3 s hs).2 o', zero_mul]
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (E1.and (E2.and (((Finset.eventually_all _).2 E3).and (fB.isClosed.isOpen_compl.mem_nhds vB))))
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) e0
  have H := fun z (hz : z ∈ Metric.closedBall (X.ev V t) ‖r‖) => hε ((Metric.mem_closedBall.1 hz).trans_lt r1)
  have M : ∀ z ∈ Metric.closedBall (X.ev V t) ‖r‖, ∀ W ∈ X.PP t {z}, b ∈ W := fun z hz W w => by
    have := (W.valuation_le_one_iff _).2 ((H z hz).1 W w).1
    refine (W.valuation_le_one_iff _).1 (not_lt.1 fun l => this.not_gt ?_)
    rw [map_mul, W.valuation.map_sub_eq_of_lt_left (by rwa [map_one])]
    exact one_lt_mul'' l l
  have M' : ∀ z ∈ Metric.closedBall (X.ev V t) ‖r‖, ∀ W ∈ X.PP t {z}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s⁻¹ b ∈ W ∧ X.ev (s • W) b = X.ev W (s⁻¹ b) := fun z hz W w s hs => by
    have k := mem_smul_valuationSubring_iff_inv_apply_mem.1 (M z hz _ (smul_mem_PP_of_mem_Fx_insert_Cs hs w))
    exact ⟨k, by rw [← ev_smul_apply_of_fixes_c w.1 (mem_Fx_insert_Cs_iff.1 hs).2 k, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
  refine ⟨r, b, norm_pos_iff.1 r0, ⟨⟨v, m, Metric.mem_closedBall_self r0.le⟩, by simp [b2]⟩, b1, fun z hz => ⟨(H z hz).2.2.2, ?_, fun W w => ⟨M z hz W w, ?_⟩⟩, fun s hs W w w' => ?_⟩
  · obtain ⟨W, w⟩ := (((ev p X hp).2 t ht).2.1 z).1
    have k : ∀ y ∈ C, y ∈ W := fun y o => by
      obtain ⟨u, a, rfl⟩ := (hC y).1 o
      simpa using (M' z hz W w _ (inv_mem a)).1
    have l := ((H z hz).2.1 W w).2
    rw [place_ev_prod w.1 _ _ fun y o => sub_mem (k y o) (one_mem _), norm_prod] at l
    obtain ⟨y, o, l⟩ : ∃ y ∈ C, ‖X.ev W (y - 1)‖ < 1 := by
      by_contra! q
      exact l.not_ge (Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl q)
    rw [place_ev_sub w.1 (k y o) (one_mem _), placeValue_one w.1] at l
    obtain ⟨u, a, rfl⟩ := (hC y).1 o
    have w' := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem a) w
    exact ⟨u⁻¹ • W, ⟨PP_mono (Set.singleton_subset_iff.2 hz) w', by rwa [(M' z hz W w _ (inv_mem a)).2, inv_inv]⟩, w'.2.2⟩
  · have l := ((H z hz).1 W w).2
    have k := M z hz W w
    rw [place_ev_mul w.1 k (sub_mem k (one_mem _)), place_ev_sub w.1 k (one_mem _), placeValue_one w.1, norm_mul] at l
    by_contra! q
    exact l.not_ge (one_le_mul_of_one_le_of_one_le q.1 q.2)
  · by_contra o
    have w0 : W ∈ X.PP t {X.ev W t} := ⟨w.1.1, w.1.2.1, rfl⟩
    have k := M' _ w.1.2.2 W w0 s hs
    have l := ((H _ w.1.2.2).2.2.1 _ ((hC _).2 ⟨_, inv_mem hs, rfl⟩) (fun e => by
      have := (b3 _ (inv_mem hs)).2 (mt inv_mem_iff.1 o)
      rw [e, b2] at this; exact one_ne_zero this) W w0).2
    rw [place_ev_mul w.1.1 (M _ w.1.2.2 W w0) k.1, norm_mul, ← k.2] at l
    exact l.not_ge (one_le_mul_of_one_le_of_one_le (one_le_norm_of_norm_sub_one_lt_one w.2) (one_le_norm_of_norm_sub_one_lt_one w'.2))
theorem re_sh : W0 → SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t B J n (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → J ≤ X.PointwiseFixingSubgroup {t} → ∀ V ∈ X.PP t Bᶜ, ∃ r b, IsSheetOverDisc X t B J V r b :=
  fun h => exists_separating_at_place h.2.2.2.2.2.2.1
end ProPGrothendieck.PadicSimpsonCocycles
