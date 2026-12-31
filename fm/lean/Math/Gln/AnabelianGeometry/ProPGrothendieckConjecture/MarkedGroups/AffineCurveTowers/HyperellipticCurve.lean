import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.InertiaAtGoodPlace

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open scoped Classical
section
variable {k L L' : Type} [Field k] [Field L] [Algebra k L] [Field L'] {x y : L} {R : ValuationSubring L}
theorem fn_val (R : ValuationSubring L') (φ : L →+* L') (z : L) : (R.comap φ).valuation z < 1 ↔ R.valuation (φ z) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, map_eq_zero, ← map_inv₀]; rfl
theorem fn_cst (c : ∀ a, algebraMap k L a ∈ R) {a b : k} (h : R.valuation (x - algebraMap k L a) < 1) (h' : R.valuation (x - algebraMap k L b) < 1) : a = b := by
  have := R.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right fun n => n (c _)
theorem fn_mem (c : ∀ a, algebraMap k L a ∈ R) {a : k} (h : R.valuation (x - algebraMap k L a) < 1) : x ∈ R := by
  simpa using add_mem ((R.valuation_le_one_iff _).1 h.le) (c a)
theorem fn_one (c : ∀ a, algebraMap k L a ∈ R) {a : k} (h : R.valuation (x - algebraMap k L a) < 1) (n : a ≠ 0) : R.valuation x = 1 :=
  ((R.valuation_le_one_iff _).2 (fn_mem c h)).eq_or_lt.resolve_right fun o => n (fn_cst c h (by simpa using o))
theorem fn_mul (c : ∀ a, algebraMap k L a ∈ R) {a b : k} (h : R.valuation (x - algebraMap k L a) < 1) (h' : R.valuation (y - algebraMap k L b) < 1) :
    R.valuation (x * y - algebraMap k L (a * b)) < 1 := by
  rw [show x * y - algebraMap k L (a * b) = x * (y - algebraMap k L b) + algebraMap k L b * (x - algebraMap k L a) by rw [map_mul]; ring]
  refine R.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' ((R.valuation_le_one_iff _).2 (fn_mem c h))).trans_lt h'
  · exact (mul_le_of_le_one_left' ((R.valuation_le_one_iff _).2 (c b))).trans_lt h
theorem fn_add {a b : k} (h : R.valuation (x - algebraMap k L a) < 1) (h' : R.valuation (y - algebraMap k L b) < 1) : R.valuation (x + y - algebraMap k L (a + b)) < 1 := by
  rw [map_add, add_sub_add_comm]; exact R.valuation.map_add_lt h h'
theorem fn_ev (c : ∀ a, algebraMap k L a ∈ R) {a : k} (h : R.valuation (x - algebraMap k L a) < 1) (f : k[X]) : R.valuation (aeval x f - algebraMap k L (f.eval a)) < 1 := by
  induction f using Polynomial.induction_on with
  | C b => simp
  | add _ _ u v => rw [map_add, eval_add]; exact fn_add u v
  | monomial n b u => simpa only [pow_succ, ← mul_assoc, map_mul (aeval x), eval_mul, aeval_X, eval_X] using fn_mul c u h
theorem place_unique_over_unbranched_point [CharZero k] {f : k[X]} (e : y ^ 2 = aeval x f) (tp : k⟮x, y⟯ = ⊤) {a r : k} (xa : x - algebraMap k L a ≠ 0) (r0 : r ≠ 0) (z : L) : ∃ S : Prop, ∀ R : ValuationSubring L,
    (∀ a, algebraMap k L a ∈ R) → R.valuation (x - algebraMap k L a) < 1 → R.valuation (y - algebraMap k L r) < 1 → (z ∈ R ↔ S) := by
  let N : L → Prop := fun w => w = 0 ∨ ∃ n : ℕ, ∀ R : ValuationSubring L, (∀ a, algebraMap k L a ∈ R) → R.valuation (x - algebraMap k L a) < 1 → R.valuation (y - algebraMap k L r) < 1 →
    R.valuation w = R.valuation (x - algebraMap k L a) ^ n
  have n1 : ∀ p : k[X], N (aeval x p) := fun p => by
    by_cases p0 : p = 0
    · exact .inl (by simp [p0])
    obtain ⟨q, h, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 a
    refine .inr ⟨p.rootMultiplicity a, fun R c u _ => ?_⟩
    conv_lhs => rw [h]
    simp [fn_one c (fn_ev c u q) (mt dvd_iff_isRoot.2 n)]
  have n2 : ∀ u v, N u → N v → N (u * v) := by
    rintro u v (rfl | ⟨n, h⟩) (rfl | ⟨m, h'⟩)
    iterate 3 exact .inl (by simp)
    exact .inr ⟨n + m, fun R c u v => by rw [map_mul, h R c u v, h' R c u v, pow_add]⟩
  have nf : ∀ w ∈ Algebra.adjoin k {x, y}, N w := by
    intro w hw
    obtain ⟨p, q, rfl⟩ : ∃ p q : k[X], w = aeval x p + aeval x q * y := by
      induction hw using Algebra.adjoin_induction with
      | mem w hw => exact hw.elim (fun h => ⟨X, 0, by simp [h]⟩) fun h => ⟨0, 1, by simpa using h⟩
      | algebraMap r => exact ⟨C r, 0, by simp⟩
      | add _ _ _ _ a b => obtain ⟨⟨p, q, rfl⟩, r, s, rfl⟩ := And.intro a b; exact ⟨p + r, q + s, by simp only [map_add]; ring⟩
      | mul _ _ _ _ a b => obtain ⟨⟨p, q, rfl⟩, r, s, rfl⟩ := And.intro a b; exact ⟨p * r + q * s * f, p * s + q * r, by simp only [map_add, map_mul, ← e]; ring⟩
    obtain ⟨p', q', h1, h2, h3⟩ := extract_gcd p q
    rw [show aeval x p + aeval x q * y = aeval x (gcd p q) * (aeval x p' + aeval x q' * y) by rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, ← h1, ← h2]]
    refine n2 _ _ (n1 _) ?_
    have u : ∀ p q : k[X], p.eval a + q.eval a * r ≠ 0 → ∀ R : ValuationSubring L, (∀ a, algebraMap k L a ∈ R) → R.valuation (x - algebraMap k L a) < 1 → R.valuation (y - algebraMap k L r) < 1 →
      R.valuation (aeval x p + aeval x q * y) = 1 := fun p q n R c u v => fn_one c (fn_add (fn_ev c u p) (fn_mul c (fn_ev c u q) v)) n
    by_cases o : p'.eval a + q'.eval a * r = 0
    swap
    · exact .inr ⟨0, fun R c v w => (u _ _ o R c v w).trans (pow_zero _).symm⟩
    have o' : p'.eval a + (-q').eval a * r ≠ 0 := fun o' => by
      have a1 : p'.eval a = 0 := by rw [eval_neg] at o'; linear_combination (o + o') / 2
      rw [a1, zero_add, mul_eq_zero] at o
      simpa [a1, o.resolve_right r0] using aeval_ne_zero_of_isCoprime ((gcd_isUnit_iff _ _).1 h3) a
    have k1 : aeval x (p' ^ 2 - q' ^ 2 * f) = (aeval x p' + aeval x q' * y) * (aeval x p' + aeval x (-q') * y) := by simp only [map_sub, map_mul, map_pow, map_neg, ← e]; ring
    rcases n1 (p' ^ 2 - q' ^ 2 * f) with h | ⟨n, h⟩
    · exact (mul_eq_zero.1 (k1 ▸ h)).imp_right fun h => ⟨0, fun R c v w => by simpa only [h, map_zero, zero_ne_one] using u _ _ o' R c v w⟩
    · exact .inr ⟨n, fun R c v w => by rw [← h R c v w, k1, map_mul, u _ _ o' R c v w, mul_one]⟩
  obtain ⟨u, hu, s, hs, rfl⟩ := mem_adjoin_iff_div.1 (tp.ge trivial : z ∈ _)
  rcases nf u hu with rfl | ⟨n, hn⟩
  · exact ⟨True, by simp⟩
  rcases nf s hs with rfl | ⟨m, hm⟩
  · exact ⟨True, by simp⟩
  refine ⟨m ≤ n, fun R c h h' => ?_⟩
  have v : 0 < R.valuation (x - algebraMap k L a) := zero_lt_iff.2 ((_root_.map_ne_zero _).2 xa)
  rw [← R.valuation_le_one_iff, map_div₀, hn R c h h', hm R c h h', div_le_one₀ (pow_pos v _), pow_le_pow_iff_right_of_lt_one₀ v h]
theorem exists_place_over_point_of_eval_ne_zero [IsAlgClosed k] {f : k[X]} (e : y ^ 2 = aeval x f) (h : Transcendental k x) {a : k} (n : f.eval a ≠ 0) :
    ∃ (V : Place k L) (r : k), r ≠ 0 ∧ V.1.valuation (x - algebraMap k L a) < 1 ∧ V.1.valuation (y - algebraMap k L r) < 1 := by
  obtain ⟨V, v, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k L).toSubring) (x := (x - algebraMap k L a)⁻¹) fun i =>
    h (by simpa using (IsAlgebraic.inv_iff.1 i.isAlgebraic).add (isAlgebraic_algebraMap a))
  have c : ∀ a, algebraMap k L a ∈ V := fun a => v isIntegral_algebraMap
  have u := valuation_lt_one_iff_eq_zero_or_inv_notMem₂.2 (.inr m)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f.eval a) two_pos
  have r0 : r ≠ 0 := fun o => n (by simp [← hr, o])
  have := fn_ev c u f
  rw [← e, ← hr, map_pow, sq_sub_sq, map_mul] at this
  by_cases o : V.valuation (y - algebraMap k L r) < 1
  · exact ⟨⟨V, c, fun t => m (t ▸ trivial)⟩, r, r0, u, o⟩
  · exact ⟨⟨V, c, fun t => m (t ▸ trivial)⟩, -r, neg_ne_zero.2 r0, u, by simpa using (le_mul_of_one_le_right' (not_lt.1 o)).trans_lt this⟩
variable [CharZero k] [IsAlgClosed k]
def isHyperellipticModel (g : ℕ) (B : Finset k) (x y : L) : Prop := IsFunctionFieldOfGenus k L g ∧ y ≠ 0 ∧ y ^ 2 = ∏ b ∈ B, (x - algebraMap k L b) ∧ k⟮x, y⟯ = ⊤ ∧ Module.finrank k⟮x⟯ L = 2 ∧ IsUnramifiedOutside₄ x B ∧ IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))) ∧
  ∀ (σ : k ≃+* k) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ θ : RingAut L, (∀ a, θ (algebraMap k L a) = algebraMap k L (σ a)) ∧ θ x = x ∧ θ y = (u : ℤ) • y
theorem fn_tr [Algebra k L'] (μ : L ≃ₐ[k] L') {g B} (h : isHyperellipticModel (k := k) g B x y) : isHyperellipticModel g B (μ x) (μ y) := by
  obtain ⟨gn, y0, ey, tp, rk, e1, e2, th⟩ := h
  have t : (⊤ : IntermediateField k L).map μ.toAlgHom = ⊤ := top_unique fun z _ => ⟨μ.symm z, trivial, μ.apply_symm_apply z⟩
  refine ⟨((genusBasicProperties_holds k L L' g gn).1 (.refl k) μ.toRingEquiv μ.commutes g).2 rfl, by simpa using y0, by simpa using congrArg μ ey, ?_, ?_, eo_map_algEquiv μ e1, by simpa using eo_map_algEquiv μ e2, fun σ u o => ?_⟩
  · rw [← t, ← tp, adjoin_map, Set.image_pair]; rfl
  · rw [← rk, ← relfinrank_top_right, ← relfinrank_top_right, ← t, ← relfinrank_map_map _ _ μ.toAlgHom, adjoin_map, Set.image_singleton]; rfl
  · obtain ⟨θ, a, b, c⟩ := th σ u o
    exact ⟨(μ.symm.toRingEquiv.trans θ).trans μ.toRingEquiv, by simp [a], by simp [b], by simp [c, -zsmul_eq_mul]⟩
end
section
variable {p : ℕ} [Fact p.Prime] {Q R : Type} [Group Q] [TopologicalSpace Q] [Group R] [TopologicalSpace R] {g n : ℕ} {a b : Fin g → Q} {x : Fin (n + 1) → Q} {q : Q →* R}
  (h : MarkSys p a b x) (h' : MarkSys p (q ∘ a) (q ∘ b) ![q (x 0)]) (c : Continuous q) (o : ∀ c ≠ 0, q (x c) = 1)
include h h' c o
omit [Fact p.Prime] in
theorem fn_fac {P : Type} [Group P] [Finite P] (i : IsPGroup p P) {f : Q →* P} (l : IsLocallyConstant f) (u : ∀ c ≠ 0, f (x c) = 1) : q.ker ≤ f.ker := by
  have r := (CurveSurfaceGroup.as_rel_map f a b x).symm.trans ((congrArg f h.2.2.1).trans f.map_one)
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, -⟩ := h'.2.2.2 P i (fun i => f (a i)) (fun i => f (b i)) ![f (x 0)] (by simpa [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, u _ (Fin.succ_ne_zero _)] using r)
  rw [(h.2.2.2 P i _ _ _ r).unique ⟨l, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ (y₂ := t.comp q) ⟨t1.comp_continuous c, t2, t3, fun j => ?_⟩]
  · exact fun v (m : q v = 1) => show t (q v) = 1 by rw [m, map_one]
  · obtain rfl | n := eq_or_ne j 0
    · exact t4 0
    · rw [MonoidHom.comp_apply, o j n, u j n, map_one]
theorem ker_le_ker_of_proP_of_marks_eq_one [IsTopologicalGroup R] [CompactSpace R] [TotallyDisconnectedSpace R] (i : ProP p R) {f : Q →* R} (l : Continuous f) (u : ∀ c ≠ 0, f (x c) = 1) : q.ker ≤ f.ker := fun v m => by
  by_contra n
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {f v}ᶜ) isOpen_compl_singleton fun e => n e.symm
  obtain ⟨e, he⟩ := i U.toSubgroup U.isOpen inferInstance
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := QuotientGroup.discreteTopology U.isOpen
  exact hU ((QuotientGroup.eq_one_iff _).1 (fn_fac h h' c o (.of_card he) (f := (QuotientGroup.mk' U.toSubgroup).comp f)
    ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp l)) (fun c n => by simp [u c n]) m)) rfl
theorem ker_le_ker_of_mem_closedSurfaceCharacters {f : Q →* Multiplicative ℤ_[p]} (l : f ∈ ClosedSurfaceCharacters p x) : q.ker ≤ f.ker := fun v hv => PadicInt.ext_of_toZModPow.1 fun m => by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let π : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ m)) := (PadicInt.toZModPow m).toAddMonoidHom.toMultiplicative
  have lc : IsLocallyConstant π := show IsLocallyConstant (PadicInt.toZModPow (p := p) m) from (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (a := (p : ℝ)) (by exact_mod_cast (Fact.out : p.Prime).pos) (-m : ℤ))] with z hz
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact mem_closedBall_iff_norm.1 hz
  exact (fn_fac h h' c o (.of_card (n := m) (by simp)) (f := π.comp f) (lc.comp_continuous l.1) (fun c _ => by simp [l.2 c]) hv).trans π.map_one.symm
end
end ProPGrothendieck.MarkedSurfaceGroups
