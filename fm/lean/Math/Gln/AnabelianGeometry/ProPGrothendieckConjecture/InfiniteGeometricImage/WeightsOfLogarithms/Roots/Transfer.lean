import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.DistinctWeightAnnihilator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.RootInclusion

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C MulAut
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb PreservesSubgroupFamily PowerHasSingleRoot IsIsotropicSubgroup PrimePowerUnipotentOnLayers)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {k s : MulAut Y.Q} {l m : Y.Q → ℂ_[p]} {e β : ℂ_[p]}
section
variable (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) {q : ℤ_[p]ˣ} (hq : HasMultiplier₂ s q) (nq : ¬ IsOfFinOrder q) (hk : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (k1 : HasMultiplier₂ k 1) (mv : OnlyWeightsMoveOnAllLayers {k} s (lm p (zC p q)) {1}) {a : ℕ → ℕ} {c : Y.Q} {α : ℂ_[p]}
  (tn : ∀ (m : ℕ) y, Tendsto (fun i => ((conj c * k ^ a i) ^ m) y) atTop (𝓝 (((s * k * s⁻¹) ^ m) y))) (al : Tendsto (fun i => (a i : ℂ_[p])) (hyperfilter ℕ) (𝓝 α))
  (ta : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (α ^ p ^ i - 1)) atTop (𝓝 (lm p (zC p q))))
include h hq nq hk k1 mv tn al ta
omit ta in
theorem log_comp_eq_of_log_eq_zero (cr : IsOpenCharacteristicSubgroup O) (u : IsZeroExtendedHom O l) (z : lg k l = 0) : lg s (l ∘ k) = lg s l ∘ k := by
  have := normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  obtain ⟨n, n0, -, -, n2, -⟩ := exists_pow_comp_eq_add_smul_log_and_conj_pow h hq nq hk k1 mv cr a c
  let V := fun l : Y.Q → ℂ_[p] => IsZeroExtendedHom O l ∧ lg k l = 0
  have ho : ∀ {l : Y.Q → ℂ_[p]} {g : MulAut Y.Q}, IsZeroExtendedHom O l → Continuous g → IsZeroExtendedHom O (l ∘ g) := fun u c => isForm_comp_of_isOpenInvariant u c (Ke_of_Cr cr c)
  have v1 : ∀ {l}, V l → V (l ∘ s) := fun v => ⟨ho v.1 h.1, by simpa [v.2] using log_comp_pow_eq_pow_smul h hq nq hk k1 mv tn al cr 1 _ v.1⟩
  have v2 : ∀ {l} (b : ℕ), V l → V (l ∘ ⇑(k ^ b)) := fun b v => ⟨ho v.1 (continuous_coe_pow hk.1 b), by rw [log_comp_eq_of_commute ((Commute.refl k).pow_right b), v.2]; rfl⟩
  have v3 : ∀ {l} x, V l → V (l ∘ conj x) := fun x v => ⟨ho v.1 (hasMultiplier_conj_one x).1, by rw [log_comp_conj hk cr.1 v.1, v.2]; rfl⟩
  have md : ∀ {l} (b : ℕ), V l → l ∘ ⇑(k ^ b) = l ∘ ⇑(k ^ (b % n)) := fun {l} b v => by
    conv_lhs => rw [← Nat.div_add_mod b n, pow_add, pow_mul, MulAut.coe_mul, ← Function.comp_assoc, n2 _ l v.1, v.2, smul_zero, add_zero]
  let D := fun g : MulAut Y.Q => ∃ (b : ℕ) (x : Y.Q), ∀ l, V l → ∀ y, l (g y) = l (conj x ((k ^ b) y))
  have d1 : ∀ {g g'}, D g → D g' → D (g * g') := fun ⟨b, x, e⟩ ⟨b', x', e'⟩ => ⟨b + b', x * (k ^ b) x', fun l v y => ((e l v _).trans (e' _ (v2 b (v3 x v)) y)).trans (by simp [pow_add, mul_assoc])⟩
  have d2 : D (s * k * s⁻¹) := by
    obtain ⟨b, e⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ) (P := fun (b : Fin n) i => a i % n = b)).1 (.of_forall fun i => ⟨⟨_, Nat.mod_lt _ (Nat.pos_of_ne_zero n0)⟩, rfl⟩)
    exact ⟨b, c, fun l v y => by simpa using tendsto_nhds_unique_of_eventuallyEq (((v.1.1.tendsto _).comp (tn 1 y)).mono_left Nat.hyperfilter_le_atTop) tendsto_const_nhds (e.mono fun i o => by
      rw [Function.comp_apply, pow_one, ← o]; exact congrFun (md _ (v3 c v)) y)⟩
  have d3 : ∀ m : ℕ, D (s ^ m * k * (s ^ m)⁻¹) := fun m => by
    induction m with
    | zero => exact ⟨1, 1, by simp⟩
    | succ m i =>
      obtain ⟨b, x, e⟩ := i
      obtain ⟨b', x', e'⟩ : D (conj (s x) * (s * k * s⁻¹) ^ b) := d1 ⟨0, s x, by simp⟩ (b.rec ⟨0, 1, by simp⟩ fun b i => pow_succ (s * k * s⁻¹) b ▸ d1 i d2)
      exact ⟨b', x', fun l v y => by rw [← e' l v, pow_succ']; simpa using e _ (v1 v) (s⁻¹ y)⟩
  obtain ⟨⟨b, x⟩, e⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ) (P := fun (z : Fin n × Y.Q ⧸ O) i => ∀ l, V l → ∀ y, l ((s ^ p ^ i) (k y)) = l (conj z.2.out ((k ^ z.1.1) ((s ^ p ^ i) y))))).1 (.of_forall fun i => by
    obtain ⟨b, x, e⟩ := d3 (p ^ i)
    obtain ⟨o, t⟩ := QuotientGroup.mk_out_eq_mul O x
    refine ⟨(⟨_, Nat.mod_lt b (Nat.pos_of_ne_zero n0)⟩, x), fun l v y => ?_⟩
    rw [t, map_mul]
    simpa using (e l v ((s ^ p ^ i) y)).trans ((congrFun (md b (v3 x v)) _).trans (congrFun (form_comp_conj (v3 x v).1 o.2) _).symm))
  have t := fun y => (tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf h y).mono_left Nat.hyperfilter_le_atTop
  have e1 : ∀ y, l (k y) = l (conj x.out ((k ^ b.1) y)) := fun y => tendsto_nhds_unique_of_eventuallyEq ((u.1.tendsto _).comp (t _)) (((v2 b (v3 x.out ⟨u, z⟩)).1.1.tendsto _).comp (t y)) (e.mono fun i o => o l ⟨u, z⟩ y)
  exact funext fun y => tendsto_nhds_unique_of_eventuallyEq (((continuous_log_and_tendsto_difference_quotient h cr.1 (ho u hk.1)).2 y).mono_left Nat.hyperfilter_le_atTop) (((continuous_log_and_tendsto_difference_quotient h cr.1 u).2 _).mono_left Nat.hyperfilter_le_atTop)
    (e.mono fun i o => by simp only [Function.comp_apply, o l ⟨u, z⟩ y, ← e1])
omit hq nq hk k1 mv in
set_option maxHeartbeats 400000 in
theorem mul_inv_mem_otherWeightAnnihilator (cr : IsOpenCharacteristicSubgroup O) {n : ℕ} (kb : Kb O (k ^ n) (otherWeightAnnihilator s (lm p (zC p q)) O)) (n3 : ∀ i, ∃ d ∈ O, (conj c * k ^ a i) ^ n = conj d * (k ^ n) ^ a i) {r} {t : Fin r → O} (rt : SO.U.HasRootsOnCharacters O (k ^ n) (otherWeightAnnihilator s (lm p (zC p q)) O) t) (i j) :
    (t i).1 * (t j).1⁻¹ ∈ otherWeightAnnihilator s (lm p (zC p q)) O := by
  generalize he : lm p (zC p q) = e at *
  by_contra y0
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  choose d d1 d2 using n3
  have lm : ∀ f : ℕ → O, ∃ u, Tendsto f (hyperfilter ℕ) (𝓝 u) := fun f => (isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (by simp)).imp fun _ a => a.2
  choose u hu using fun i => lm fun ν => ⟨d ν, d1 ν⟩ * t i ^ a ν
  obtain ⟨δ, hδ⟩ := lm fun ν => ⟨d ν, d1 ν⟩
  let s' : O →* O := (s.toMonoidHom.comp O.subtype).codRestrict O fun y => cr.2 s h.1 _ y.2
  have cs : Continuous s' := (h.1.comp continuous_subtype_val).subtype_mk _
  have ss : Function.Surjective s' := fun y => ⟨⟨s⁻¹ y, cr.2 _ (continuous_inv_mulAut_of_t2 h.1) _ y.2⟩, Subtype.ext (apply_inv_self _ s _)⟩
  let κ : O → O := fun y => ⟨(k ^ n) y, (kb.2 y).1.2 y.2⟩
  obtain ⟨ψ, c1, c2, c3⟩ := exists_continuous_character_separating_finset₂ cr.1 (otherWeightAnnihilator_saturated (s := s) (e := e)) (insert (t i * (t j)⁻¹) (Finset.univ.image₂ (fun i j => u i * (s' (t j))⁻¹) Finset.univ))
  have c4 : ψ (t i * (t j)⁻¹) ≠ 1 := fun o => y0 (c3 _ (by simp) o)
  have ψκ : ∀ y, ψ (κ y) = ψ y := fun y => by rw [← inv_mul_cancel_right (κ y) y, map_mul, show ψ (κ y * y⁻¹) = 1 from c2 ((kb.2 y).2 y.2), one_mul]
  obtain ⟨i₀, j₀, c4⟩ : ∃ i j, ψ (t i * (t j)⁻¹) ≠ 1 := ⟨i, j, c4⟩
  have : ∀ i, ∃ j, ∀ l, isFormOfOtherWeight O s e l → l (s (t j)) = l δ + α * l (t i) := fun i => by
    obtain ⟨f, f1, f2, b, f3⟩ := (tfE_iff_exists_eq_apply cr.1 kb rt (k' := κ) (fun _ => rfl) c1 (fun o => c4 (by rw [o]; rfl)) c2 _).2 ⟨i, rfl⟩
    obtain ⟨g1, g2⟩ := mem_Zc_iff_continuous_cocycle.1 f1
    have bc : ∀ {b : ℂ_[p]}, (fun y => b * (ψ y - 1)) ∈ TwistedCoboundaries ψ := Submodule.mem_span_singleton.2 ⟨_, rfl⟩
    have pw : ∀ m : ℕ, ∃ b, ∀ y, f (κ^[m] y) = ψ (t i) ^ m * f y + b * (ψ y - 1) ∧ ψ (κ^[m] y) = ψ y ∧ (κ^[m] y : Y.Q) = ((k ^ n) ^ m) y := fun m => by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m o => exact o.elim fun b' o => ⟨ψ (t i) * b' + b, fun y => by
          rw [Function.iterate_succ_apply', f3, ψκ, (o y).1, (o y).2.1, pow_succ' (k ^ n), MulAut.mul_apply, ← (o y).2.2]; exact ⟨by ring, rfl, rfl⟩⟩
    have : FiniteDimensional ℂ_[p] (TwistedCoboundaries ψ) := FiniteDimensional.span_singleton ℂ_[p] fun y => ψ y - 1
    obtain ⟨b, e1⟩ := Submodule.mem_span_singleton.1 ((TwistedCoboundaries ψ).closed_of_finiteDimensional.mem_of_tendsto (b := hyperfilter ℕ) (f := fun ν (y : O) => lex f (((conj c * k ^ a ν) ^ n) y) - ψ (⟨d ν, d1 ν⟩ * t i ^ a ν) * f y) (x := fun y : O => lex f (((s * k * s⁻¹) ^ n) y) - ψ (u i) * f y)
      (tendsto_pi_nhds.2 fun y => ((((continuous_extension_by_zero cr.1 g1).tendsto _).comp (tn n y)).mono_left Nat.hyperfilter_le_atTop).sub (((c1.tendsto _).comp (hu i)).mul_const _)) (.of_forall fun ν => by
        obtain ⟨b, o⟩ := pw (a ν)
        refine Set.mem_of_eq_of_mem (funext fun y => ?_) (bc (b := ψ ⟨_, d1 ν⟩ * b - f ⟨_, d1 ν⟩))
        have e := g2 (⟨_, d1 ν⟩ * κ^[a ν] y * ⟨_, d1 ν⟩⁻¹) ⟨_, d1 ν⟩
        rw [inv_mul_cancel_right, g2, map_mul, map_mul, mul_right_comm (ψ ⟨_, d1 ν⟩), ← map_mul, mul_inv_cancel, map_one, one_mul, (o y).1, (o y).2.1] at e
        rw [d2, MulAut.mul_apply, ← (o y).2.2, show lex f (conj (d ν) _) = _ from lex_in f (⟨_, d1 ν⟩ * κ^[a ν] y * ⟨_, d1 ν⟩⁻¹), map_mul, map_pow]
        linear_combination -e))
    obtain ⟨j, e2⟩ := (tfE_iff_exists_eq_apply cr.1 kb rt (k' := κ) (fun _ => rfl) (ψ := ψ.comp s') (c1.comp cs) (fun o => c4 ((ss (t i₀ * (t j₀)⁻¹)).elim fun y e => e ▸ DFunLike.congr_fun o y))
      (fun y m => c2 ⟨(s' y).2, fun l w => m.2 _ (isFormOfOtherWeight_comp h cr w)⟩) (ψ (u i))).1 ⟨f ∘ s', mem_Zc_iff_continuous_cocycle.2 ⟨g1.comp cs, fun x y => by simp [g2]⟩, fun o => f2 (by
        obtain ⟨b, e⟩ := Submodule.mem_span_singleton.1 o
        exact Submodule.mem_span_singleton.2 ⟨b, funext (ss.forall.2 (congrFun e))⟩), b, fun y => by
        have := congrFun e1 (s' y)
        rw [show ((s * k * s⁻¹) ^ n) (s' y).1 = (s' (κ y)).1 by simp [s', κ], lex_in] at this
        exact eq_add_of_sub_eq' this.symm⟩
    refine ⟨j, fun l w => ?_⟩
    have := (c3 _ (Finset.mem_insert_of_mem (Finset.mem_image₂_of_mem (Finset.mem_univ i) (Finset.mem_univ j))) (by rw [map_mul, e2, MonoidHom.comp_apply, ← map_mul, mul_inv_cancel, map_one])).2 l w
    rw [Subgroup.coe_mul, w.1.2.2 _ (u i).2 _ (s' (t j))⁻¹.2, Subgroup.coe_inv, form_apply_inv w.1 (s' (t j)).2, add_neg_eq_zero] at this
    have cl := w.1.1.comp (continuous_subtype_val (p := (· ∈ O)))
    exact this.symm.trans (tendsto_nhds_unique ((cl.tendsto _).comp (hu i)) ((((cl.tendsto _).comp hδ).add (al.mul_const _)).congr fun ν => by
      simp only [Function.comp_apply, Subgroup.coe_mul, w.1.2.2 _ (d1 ν) _ (pow_mem (t i).2 _), Subgroup.coe_pow, SO.U.u_n w.1 (t i).2, nsmul_eq_mul]))
  choose π hπ using this
  have it : ∀ (m : ℕ) l i j, isFormOfOtherWeight O s e l → l ((s ^ m) (t (π^[m] i))) - l ((s ^ m) (t (π^[m] j))) = α ^ m * (l (t i) - l (t j)) := fun m => by
    induction m with
    | zero => simp
    | succ m o => intro l i j w; rw [pow_succ' s]; exact (o _ (π i) (π j) (isFormOfOtherWeight_comp h cr w)).trans (by rw [Function.comp_apply, Function.comp_apply, hπ i l w, hπ j l w]; ring)
  obtain ⟨⟨i', j'⟩, e1⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ) (P := fun (z : Fin r × Fin r) ν => π^[p ^ ν] i = z.1 ∧ π^[p ^ ν] j = z.2)).1 (.of_forall fun ν => ⟨(_, _), rfl, rfl⟩)
  have t1 := fun y => (tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf h y).mono_left Nat.hyperfilter_le_atTop
  have e2 : ∀ l, isFormOfOtherWeight O s e l → l (t i') - l (t j') = l (t i) - l (t j) := fun l w => tendsto_nhds_unique_of_eventuallyEq (((w.1.1.tendsto _).comp (t1 _)).sub ((w.1.1.tendsto _).comp (t1 _)))
    (by simpa using ((tendsto_sub_nhds_zero_iff.1 (le_lim (p := p) (f := fun i => α ^ p ^ i - 1) ta)).mono_left Nat.hyperfilter_le_atTop).mul_const (l (t i) - l (t j))) (e1.mono fun ν o => by simpa [o.1, o.2] using it (p ^ ν) l i j w)
  have e3 : ∀ l, isFormOfOtherWeight O s e l → lg s l (t i') - lg s l (t j') = e * (l (t i') - l (t j')) := fun l w => tendsto_nhds_unique_of_eventuallyEq ((((continuous_log_and_tendsto_difference_quotient h cr.1 w.1).2 _).sub ((continuous_log_and_tendsto_difference_quotient h cr.1 w.1).2 _)).mono_left Nat.hyperfilter_le_atTop)
    ((ta.mono_left Nat.hyperfilter_le_atTop).mul_const _) (e1.mono fun ν o => by
      have := it (p ^ ν) l i j w
      rw [o.1, o.2, ← e2 l w] at this
      beta_reduce
      linear_combination ((p : ℂ_[p]) ^ ν)⁻¹ * this)
  refine y0 ⟨(t i * (t j)⁻¹).2, fun l w => ?_⟩
  rw [w.1.2.2 _ (t i).2 _ (inv_mem (t j).2), form_apply_inv w.1 (t j).2, ← sub_eq_add_neg, ← e2 l w]
  obtain ⟨v, β, b, m, w⟩ := w
  induction m generalizing l with
  | zero => simp [show l = 0 from w]
  | succ m o =>
    have := o _ ((formSubmodule O).sub_mem (log_form_isForm h cr.1 v) ((formSubmodule O).smul_mem β v)) w
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.1 (show (e - β) * _ = 0 by linear_combination this - e3 l ⟨v, β, b, _, w⟩)).resolve_left (sub_ne_zero.2 b.symm)
end
theorem transfer_statement_of (lf : LF) (inn : InnerOverFieldAtAllDepths) (rt : SO.U.UnipotentRoots) : PositiveWeightTower := by
  rintro p hp Y s k q _ a c h hk hq nq k1 rfl - w1 mv ni H
  have tn := tendsto_pow_apply_of_eventually_mem (g := s * k * s⁻¹) (f := fun i => conj c * k ^ a i) ((h.1.comp hk.1).comp (continuous_inv_mulAut_of_t2 h.1)) fun N => (H N).mono fun i o y => by simpa using o (s⁻¹ y)
  obtain ⟨α, -, al⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map fun i => (a i : ℤ_[p])) (by simp)
  replace al : Tendsto (fun i => (a i : ℂ_[p])) (hyperfilter ℕ) (𝓝 (zC p α)) := ((SurfaceActionWeightCriterion.continuous_zC.tendsto _).comp al).congr fun i => map_natCast _ _
  have N := fun {O} cr => exists_pow_comp_eq_add_smul_log_and_conj_pow (O := O) h hq nq hk k1 mv cr a c
  obtain ⟨O₁, l₁, c₁, u₁, n₁⟩ : ∃ (O : _) (l : Y.Q → ℂ_[p]), IsOpenCharacteristicSubgroup O ∧ IsZeroExtendedHom O l ∧ lg k l ≠ 0 := by
    by_contra! z
    obtain ⟨n, n0, y, e⟩ := lf p Y k hk.1 fun O cr => (N cr).imp fun n o => ⟨o.1, fun l u => by
      have := o.2.2.2.1 1 l u
      rw [z O l cr u, smul_zero, add_zero, pow_one] at this
      exact this⟩
    refine ni (inn p Y k hk fun d => ⟨.single y (n : ℂ_[p])⁻¹, fun f u v => ?_⟩)
    obtain ⟨_, o⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero hk (O := ⊤) ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ d
    rw [Finsupp.sum_single_index (by simp), e]
    exact funext fun x => (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 n0)).2 ((o f ⟨u, fun l a _ => v l a⟩).2.1 n x).limUnder_eq.symm
  have ta := tendsto_inv_pow_mul_pow_sub_one_of_lg_ne_zero h hq nq hk k1 mv tn al w1 c₁ u₁ n₁
  refine ⟨otherWeightAnnihilator s _, branchedGaloisCover_otherWeightAnnihilator h, ks_otherWeightAnnihilator hk.1 fun U o o' l β b u w => ?_, fun U o => ?_, fun U => otherWeightAnnihilator_isotropic h hq nq⟩
  · obtain ⟨O, le, cr⟩ := exists_cr_le_of_isOpen (U := U ⊓ U.map k.toMonoidHom) (o.inter o')
    have v := (Ho_indicator_and_eq_zero_of_restrict u cr.1 (le.trans inf_le_right)).1
    have w' := (hasGeneralizedWeight_indicator_iff h o' cr.1 (le.trans inf_le_right) u).2 w
    rw [← hasGeneralizedWeight_indicator_iff h o cr.1 (le.trans inf_le_left) (form_comp_of_form_map hk.1 u), show Set.indicator O (l ∘ k) = Set.indicator O l ∘ k from funext fun y => by simp [Set.indicator_apply, (Ke_of_Cr cr hk.1).2]]
    refine hasGeneralizedWeight_comp (P := fun l => IsZeroExtendedHom O l ∧ lg k l = 0) (fun l u => ⟨(formSubmodule O).sub_mem (log_form_isForm h cr.1 u.1) ((formSubmodule O).smul_mem β u.1), ?_⟩) (fun l u => log_comp_eq_of_log_eq_zero h hq nq hk k1 mv tn al cr u.1 u.2) ⟨v, lg_eq_zero_of_isFormOfOtherWeight h hk mv cr.1 ⟨v, β, b, w'⟩⟩ w'
    rw [sub_eq_add_neg, ← neg_smul, lg_add_smul_of_form hk cr.1 (log_form_isForm h cr.1 u.1) u.1, lg_lg_eq_lg_lg_add_smul h hq nq hk k1 mv w1 cr u.1, u.2, log_zero_form]; simp
  obtain ⟨O, le, cr⟩ := exists_cr_le_of_isOpen o
  obtain ⟨n, n0, n1, -, n2, n3⟩ := N cr
  have cn := continuous_coe_pow hk.1 n
  have L2 : ∀ {U : Subgroup Y.Q} {g : MulAut Y.Q}, (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (l ∘ g - l) ∘ g - (l ∘ g - l) = 0) → ∃ N, IsUnipotentLogarithm U g N := fun z => ⟨_, 2, fun l u => z l u, rfl⟩
  have un : ∀ {O : Subgroup Y.Q} {g : MulAut Y.Q} {t : ℂ_[p]}, IsOpenCharacteristicSubgroup O → (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ g = l + t • lg k l) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → (l ∘ g - l) ∘ g - (l ∘ g - l) = 0 := fun {O g t} cr z l u => by
    rw [z l u, add_sub_cancel_left, show (t • lg k l) ∘ g = t • (lg k l ∘ g) from rfl, z _ (log_form_isForm hk cr.1 u), log_log_form_eq_zero h hq nq hk k1 mv cr.1 u]; simp
  have vp : PrimePowerUnipotentOnLayers (k ^ n) := fun O cr => let ⟨_, _, _, ⟨j, o⟩, _⟩ := N cr; ⟨j, L2 (un cr fun l u => by rw [← pow_mul, mul_comm]; exact o n l u)⟩
  have X : ∀ {U : Subgroup Y.Q}, IsOpen (U : Set Y.Q) → O ≤ U → Kb U (k ^ n) (otherWeightAnnihilator s (lm p (zC p q)) U) ∧ ∃ N, IsUnipotentLogarithm U (k ^ n) N := fun {U} o le => by
    have ke : IsOpenInvariant (k ^ n) U := ⟨o, fun y => by rw [← U.mul_mem_cancel_left (inv_mem (le (n1 y)))]; simp⟩
    have f : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ ⇑(k ^ n) = l + (n : ℂ_[p]) • lg k l := fun l u => sub_eq_zero.1 ((Ho_indicator_and_eq_zero_of_restrict ((formSubmodule U).sub_mem (isForm_comp_of_isOpenInvariant u cn ke) ((formSubmodule U).add_mem u ((formSubmodule U).smul_mem _ (log_form_isForm hk o u)))) cr.1 le).2 fun y m => by
      have := congrFun (n2 1 _ (Ho_indicator_and_eq_zero_of_restrict u cr.1 le).1) y
      rw [lg_indicator₂ hk cr.1] at this
      simpa [m, cr.2 _ cn y m, sub_eq_zero] using this)
    refine ⟨⟨cn, fun y => ⟨ke.2 y, fun m => ⟨le (n1 y), fun l w => ?_⟩⟩⟩, L2 fun l u => ?_⟩
    · rw [w.1.2.2 _ ((ke.2 y).2 m) _ (inv_mem m), form_apply_inv w.1 m, show l _ = _ from congrFun (f l w.1) y, lg_eq_zero_of_isFormOfOtherWeight h hk mv o w]; simp
    · rw [f l u, add_sub_cancel_left, show ((n : ℂ_[p]) • lg k l) ∘ ⇑(k ^ n) = (n : ℂ_[p]) • (lg k l ∘ ⇑(k ^ n)) from rfl, f _ (log_form_isForm hk o u), log_log_form_eq_zero h hq nq hk k1 mv o u]; simp
  obtain ⟨kb, _, g⟩ := X o le
  obtain ⟨kb', _, g'⟩ := X cr.1 le_rfl
  obtain ⟨r, t, rU⟩ := rt p Y U _ _ _ o otherWeightAnnihilator_saturated kb g vp
  obtain ⟨r', t', rO⟩ := rt p Y O _ _ _ cr.1 otherWeightAnnihilator_saturated kb' g' vp
  obtain ⟨τ, hτ⟩ : ∃ τ : O, ∀ i, (t' i).1 * τ.1⁻¹ ∈ otherWeightAnnihilator s (lm p (zC p q)) O := (isEmpty_or_nonempty (Fin r')).elim (fun z => ⟨1, z.elim⟩) fun ⟨j⟩ => ⟨t' j, fun i => mul_inv_mem_otherWeightAnnihilator h tn al ta cr kb' n3 rO i j⟩
  exact ⟨n, n0, r, _, kb, liesOverRationalPointOutside_inclusion o cr le (((branchedGaloisCover_otherWeightAnnihilator h).1 U o).2 O le cr.1) kb kb' g' rU rO τ hτ⟩
end ProPGrothendieck.SO.F
