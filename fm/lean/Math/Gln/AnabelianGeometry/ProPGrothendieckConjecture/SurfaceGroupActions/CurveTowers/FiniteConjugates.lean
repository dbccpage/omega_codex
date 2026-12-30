import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SignPullback
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.QuadraticTwistReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Pointwise
theorem exists_fibre_product_extension {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group H] [TopologicalSpace H] [CompactSpace H]
    (ι : H →* G) (ic : Continuous ι) (ii : Function.Injective ι) [ι.range.Normal] (N : Subgroup H) (cN : IsClosed (N : Set H)) [(N.map ι).Normal] :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (π : E →* G) (h : H →* π.ker),
      Continuous π ∧ Function.Surjective π ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = N ∧ (∀ u, ∃ e, π e = ι u ∧ ∀ q : π.ker, e * q = q * e) ∧
      ∀ e, ∃ g, g * (π e)⁻¹ ∈ ι.range ∧ ∀ u v, ι v = g * ι u * g⁻¹ → (h v : E) = e * h u * e⁻¹ := by
  have c1 : IsClosed (N.map ι : Set G) := ic.isClosedMap _ cN
  have c2 : IsClosed (ι.range : Set G) := (isCompact_range ic).isClosed
  let m := QuotientGroup.mk' (N.map ι)
  let n := QuotientGroup.mk' ι.range
  have hn : ∀ u, n (ι u) = 1 := fun u => (QuotientGroup.eq_one_iff _).2 ⟨u, rfl⟩
  let φ : G ⧸ N.map ι →* G ⧸ ι.range := QuotientGroup.lift _ n (by rintro _ ⟨u, -, rfl⟩; exact hn u)
  have φc : Continuous φ := Continuous.quotient_lift QuotientGroup.continuous_mk _
  let E : Subgroup ((G ⧸ N.map ι) × G) := (φ.comp (MonoidHom.fst _ _)).eqLocus (n.comp (MonoidHom.snd _ _))
  have cl : IsClosed (E : Set ((G ⧸ N.map ι) × G)) := isClosed_eq (φc.comp continuous_fst) (QuotientGroup.continuous_mk.comp continuous_snd)
  let π : E →* G := (MonoidHom.snd _ _).comp E.subtype
  let h : H →* π.ker := (((m.comp ι).prod 1).codRestrict E fun u => (hn u).trans (map_one n).symm).codRestrict _ fun _ => rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 cl.isCompact, inferInstance, π, h, continuous_snd.comp continuous_subtype_val,
    fun s => ⟨⟨(m s, s), rfl⟩, rfl⟩, (((QuotientGroup.continuous_mk.comp ic).prodMk continuous_const).subtype_mk _).subtype_mk _, ?_, ?_,
    fun u => ⟨⟨(1, ι u), (map_one φ).trans (hn u).symm⟩, rfl, ?_⟩, ?_⟩
  · rintro ⟨⟨⟨⟨g⟩, s⟩, a⟩, rfl : s = 1⟩
    obtain ⟨u, rfl⟩ := (QuotientGroup.eq_one_iff g).1 (a.trans (map_one n))
    exact ⟨u, rfl⟩
  · ext u
    refine ⟨fun a => ?_, fun a => Subtype.ext (Subtype.ext (Prod.ext ((QuotientGroup.eq_one_iff _).2 ⟨u, a, rfl⟩) rfl))⟩
    exact (Subgroup.mem_map_iff_mem ii).1 ((QuotientGroup.eq_one_iff _).1 (congrArg (·.1.1.1) a))
  · rintro ⟨⟨⟨g, s⟩, a⟩, rfl : s = 1⟩
    exact Subtype.ext (Prod.ext (by simp) (by simp))
  · rintro ⟨⟨⟨g⟩, s⟩, a : n g = n s⟩
    refine ⟨g, (QuotientGroup.eq_one_iff _).1 (show n (g * s⁻¹) = 1 by rw [map_mul, map_inv, a, mul_inv_cancel]), fun u v e => Subtype.ext (Prod.ext ?_ ?_)⟩
    · show m (ι v) = m g * m (ι u) * (m g)⁻¹
      rw [e, map_mul, map_mul, map_inv]
    · show 1 = s * 1 * s⁻¹
      simp
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {f r : X.Ω} {V : X.ValuationRings} {s : X.Au}
def isFiniteAvoidingZeroOneNegOne (f : X.Ω) (V : X.ValuationRings) : Prop := f + f⁻¹ ∈ V ∧ ((f + f⁻¹) ^ 2 - 4)⁻¹ ∈ V
theorem ne_zero_of_transcendental (hf : Transcendental (Qb p) f) : f ≠ 0 := fun h => hf (h ▸ isAlgebraic_zero)
theorem finiteAvoiding_iff_eval (hf : Transcendental (Qb p) f) (v : IsPlaceTrivialOnConstants ℚ_[p] V) : isFiniteAvoidingZeroOneNegOne f V ↔ f ∈ V ∧ X.ev V f ≠ 0 ∧ X.ev V f ≠ (X.ev V f)⁻¹ := by
  have z := ne_zero_of_transcendental hf
  have e : (f + f⁻¹) ^ 2 - 4 = (f - f⁻¹) ^ 2 := by field_simp; ring
  have n : (f - f⁻¹) ^ 2 ≠ 0 := fun h => hf (IsAlgebraic.of_pow two_pos (by
    rw [sq, (mul_eq_one_iff_eq_inv₀ z).2 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))]; exact isAlgebraic_one))
  have k : f ∈ V → X.ev V f ≠ 0 → (((f - f⁻¹) ^ 2)⁻¹ ∈ V ↔ X.ev V f ≠ (X.ev V f)⁻¹) := fun a b => by
    have c := inv_mem_and_ev_inv v a b
    have := ev_eq_zero_iff_valuation_lt_one v (pow_mem (sub_mem a c.1) 2)
    rw [Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, or_iff_right n, place_ev_pow v (sub_mem a c.1), place_ev_sub v a c.1, c.2, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at this
    exact iff_not_comm.1 this
  rw [isFiniteAvoidingZeroOneNegOne, e]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b, c⟩ => ⟨add_mem a (inv_mem_and_ev_inv v a b).1, (k a b).2 c⟩⟩
  have c : f ∈ V := (V.mem_or_inv_mem f).elim id fun c => by simpa using sub_mem a c
  have d : X.ev V f ≠ 0 := fun h => (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one v c).1 h)).elim z fun h => h (by simpa using sub_mem a c)
  exact ⟨c, d, (k c d).1 b⟩
theorem transcendental_add_inv (hf : Transcendental (Qb p) f) : Transcendental (Qb p) (f + f⁻¹) := fun h => by
  obtain ⟨V, v, a, b⟩ := PP_singleton_nonempty hf 0
  exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((ev_eq_zero_iff_valuation_lt_one v a).1 b)).elim (ne_zero_of_transcendental hf) fun n => n (by simpa using sub_mem ((Pl_Qb_iff_Pl_padic.2 v).2 _ h) a)
theorem eq_or_eq_inv_of_fixes_add_inv (z : f ≠ 0) (h : s (f + f⁻¹) = f + f⁻¹) : s f = f ∨ s f = f⁻¹ := by
  rw [map_add, map_inv₀] at h
  have : s f ≠ 0 := by simpa
  have : (s f - f) * (s f - f⁻¹) = 0 := by
    rw [show (s f - f) * (s f - f⁻¹) = s f * (s f + (s f)⁻¹ - (f + f⁻¹)) by field_simp; ring, h, sub_self, mul_zero]
  simpa only [mul_eq_zero, sub_eq_zero] using this
theorem fixes_of_fixes_add_inv_and_place (hf : Transcendental (Qb p) f) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (g : isFiniteAvoidingZeroOneNegOne f V) (h : s (f + f⁻¹) = f + f⁻¹) (a : ∀ y, s y ∈ V ↔ y ∈ V)
    (b : s (X.c (X.ev V f)) = X.c (X.ev V f)) : s f = f := by
  obtain ⟨c, d, e⟩ := (finiteAvoiding_iff_eval hf v).1 g
  refine (eq_or_eq_inv_of_fixes_add_inv (ne_zero_of_transcendental hf) h).resolve_right fun k => e ?_
  have := ev_smul_apply_eq_res_ev v s c
  rwa [smul_valuationSubring_eq_iff₂.2 a, k, (inv_mem_and_ev_inv v c d).2, X.c.injective ((c_res_eq_apply_c _ _).trans b), eq_comm] at this
theorem exists_fixes_and_moves_of_pp_subset {x y : X.Ω} (hx : Transcendental (Qb p) x) (hy : Transcendental (Qb p) y) {a b z : Qb p} (n : a ≠ b) (h : X.PP x {a, b} ⊆ X.PP y {z}) :
    ∃ s : X.Au, s y = y ∧ (∀ a, s (X.c a) = X.c a) ∧ s x ≠ x := by
  obtain ⟨V, v, c, d⟩ := PP_singleton_nonempty hx a
  obtain ⟨W, w, e, g⟩ := PP_singleton_nonempty hx b
  obtain ⟨s, hs, rfl⟩ := exists_smul_eq_of_mem_PP_singleton hy (h ⟨v, c, .inl d⟩) (h ⟨w, e, .inr g⟩)
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
  refine ⟨s, s1, s2, fun k => n ?_⟩
  have := ev_smul_apply_of_fixes_c v s2 c
  rw [k] at this
  exact d.symm.trans (this.symm.trans g)
theorem exists_aut_apply_eq_inv (hf : Transcendental (Qb p) f) : ∃ s : X.Au, s (f + f⁻¹) = f + f⁻¹ ∧ (∀ a, s (X.c a) = X.c a) ∧ s f = f⁻¹ := by
  obtain ⟨s, a, b, c⟩ := exists_fixes_and_moves_of_pp_subset hf (transcendental_add_inv hf) (a := 2) (b := 2⁻¹) (z := 2 + 2⁻¹) (by norm_num) fun V ⟨v, c, d⟩ => by
    have e := inv_mem_and_ev_inv v c (by rcases d with d | d <;> rw [d] <;> norm_num)
    refine ⟨v, add_mem c e.1, ?_⟩
    rw [place_ev_add v c e.1, e.2]
    rcases d with d | d <;> rw [d] <;> norm_num
  exact ⟨s, a, b, (eq_or_eq_inv_of_fixes_add_inv (ne_zero_of_transcendental hf) a).resolve_left c⟩
theorem mem_of_pow_prime_mem (h : r ^ p ∈ V) : r ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff (Fact.out : p.Prime).ne_zero, V.valuation_le_one_iff] at h
theorem exists_inertia_moves_root (hr : Transcendental (Qb p) r) : ∃ (V : X.ValuationRings) (s : X.Au), IsPlaceTrivialOnConstants ℚ_[p] V ∧ s (r ^ p) = r ^ p ∧ (∀ a, s (X.c a) = X.c a) ∧ s r ≠ r ∧
    ∀ x ∈ V, V.valuation (s x - x) < 1 := by
  have hp : p.Prime := Fact.out
  have z := (X.ep 1).1
  rw [pow_one] at z
  obtain ⟨s, a, b, c⟩ := exists_fixes_and_moves_of_pp_subset hr (hr.pow hp.pos) (z := 1) (z.ne_one hp.one_lt) fun V ⟨v, c, d⟩ => ⟨v, pow_mem c p, by
    rw [place_ev_pow v c]
    rcases d with d | d <;> rw [d]
    exacts [z.pow_eq_one, one_pow p]⟩
  obtain ⟨V, v, d, e : _ = _⟩ := PP_singleton_nonempty hr 0
  obtain ⟨w, g, k : _ = _⟩ := smul_mem_PP_of_mem_Fx_insert_Cs (Z := {0}) (mem_Fx_insert_Cs_iff.2 ⟨a, b⟩) ⟨v, pow_mem d p, show _ = _ by rw [place_ev_pow v d, e, zero_pow hp.ne_zero]⟩
  rw [place_ev_pow w (mem_of_pow_prime_mem g), pow_eq_zero_iff hp.ne_zero] at k
  obtain ⟨t, ht, l⟩ := exists_smul_eq_of_mem_PP_singleton hr ⟨w, mem_of_pow_prime_mem g, k⟩ ⟨v, d, e⟩
  obtain ⟨t1, t2⟩ := mem_Fx_insert_Cs_iff.1 ht
  have m : ∀ a, (t * s) (X.c a) = X.c a := fun a => by rw [AlgEquiv.mul_apply, b, t2]
  rw [← mul_smul] at l
  refine ⟨V, t * s, v, by rw [AlgEquiv.mul_apply, a, map_pow, t1], m, fun q => c (t.injective (q.trans t1.symm)), fun x hx => ?_⟩
  have o := ev_smul_apply_of_fixes_c v m hx
  have q := (smul_valuationSubring_eq_iff₂.1 l x).2 hx
  rw [l] at o
  rw [← ev_eq_zero_iff_valuation_lt_one v (sub_mem q hx), place_ev_sub v q hx, o, sub_self]
theorem exists_const_eq_of_pow_eq_one {x : X.Ω} (h : x ^ p = 1) : ∃ a, X.c a = x := isAlgebraic_padic_iff_mem_Cs.1 (IsAlgebraic.of_pow (Fact.out : p.Prime).pos (h ▸ isAlgebraic_one))
theorem eq_root_of_valuation_sub_lt_one (hr : Transcendental (Qb p) r) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (g : isFiniteAvoidingZeroOneNegOne (r ^ p) V) {y : X.Ω} (a : y ^ p = r ^ p) (b : r ∈ V → V.valuation (y - r) < 1) : y = r := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, d, -⟩ := (finiteAvoiding_iff_eval (hr.pow hp.pos) v).1 g
  have e := mem_of_pow_prime_mem c
  obtain ⟨z, hz⟩ := exists_const_eq_of_pow_eq_one (x := y / r) (by rw [div_pow, a, div_self (ne_zero_of_transcendental (hr.pow hp.pos))])
  obtain rfl := (eq_div_iff (ne_zero_of_transcendental hr)).1 hz
  have k := b e
  rw [← sub_one_mul, ← map_one X.c, ← map_sub, ← ev_eq_zero_iff_valuation_lt_one v (mul_mem (c_mem_valuationSubring v _) e), place_ev_c_mul v _ e, mul_eq_zero, sub_eq_zero] at k
  rw [k.resolve_right fun k => d (by rw [place_ev_pow v e, k, zero_pow hp.ne_zero]), map_one, one_mul]
variable (f) (L : Type) [Field L] [Algebra L X.Ω]
def placesBelowFourPoints : Set (ValuationSubring L) := (fun V : X.ValuationRings => V.comap (algebraMap L X.Ω)) '' {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ ¬ isFiniteAvoidingZeroOneNegOne f V}
variable {f L}
theorem comap_notMem_placesBelowFourPoints_iff (t : L) (ht : algebraMap L X.Ω t = f + f⁻¹) (v : IsPlaceTrivialOnConstants ℚ_[p] V) : V.comap (algebraMap L X.Ω) ∉ placesBelowFourPoints f L ↔ isFiniteAvoidingZeroOneNegOne f V := by
  refine ⟨fun h => by_contra fun n => h ⟨V, ⟨v, n⟩, rfl⟩, fun g ⟨W, w, e⟩ => w.2 ?_⟩
  have k : ∀ x, algebraMap L X.Ω x ∈ W ↔ algebraMap L X.Ω x ∈ V := SetLike.ext_iff.1 e
  have a := k t
  have b := k (t ^ 2 - 4)⁻¹
  simp only [map_inv₀, map_sub, map_pow, map_ofNat, ht] at a b
  exact ⟨a.2 g.1, b.2 g.2⟩
theorem finite_placesBelowFourPoints (hf : Transcendental (Qb p) f) (h : ∀ s : X.Au, s f = f → (∀ a, s (X.c a) = X.c a) → ∀ x, s (algebraMap L X.Ω x) = algebraMap L X.Ω x) : (placesBelowFourPoints f L).Finite := by
  have k : ∀ x z, Transcendental (Qb p) x → (∀ s : X.Au, s x = x → s f = f) → ((fun V : X.ValuationRings => V.comap (algebraMap L X.Ω)) '' X.PP x {z}).Finite := fun x z a b => by
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨V, v, rfl⟩ _ ⟨W, w, rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_smul_eq_of_mem_PP_singleton a v w
    ext y
    show algebraMap L X.Ω y ∈ V ↔ algebraMap L X.Ω y ∈ s • V
    rw [← apply_mem_smul_valuationSubring_iff (s := s), h s (b s (mem_Fx_insert_Cs_iff.1 hs).1) (mem_Fx_insert_Cs_iff.1 hs).2]
  refine (((k f 0 hf fun _ => id).union (k f 1 hf fun _ => id)).union ((k f (-1) hf fun _ => id).union
    (k f⁻¹ 0 (fun h => hf (IsAlgebraic.inv_iff.1 h)) fun s h => by rwa [map_inv₀, inv_inj] at h))).subset ?_
  rintro _ ⟨V, ⟨v, n⟩, rfl⟩
  by_cases a : f ∈ V
  · by_cases b : X.ev V f = 0
    · exact .inl (.inl ⟨V, ⟨v, a, b⟩, rfl⟩)
    have c := not_not.1 fun c => n ((finiteAvoiding_iff_eval hf v).2 ⟨a, b, c⟩)
    exact (mul_self_eq_one_iff.1 ((mul_eq_one_iff_eq_inv₀ b).2 c)).imp (fun c => .inr ⟨V, ⟨v, a, c⟩, rfl⟩) fun c => .inl ⟨V, ⟨v, a, c⟩, rfl⟩
  · exact .inr (.inr ⟨V, ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v a⟩, rfl⟩)
end ProPGrothendieck.TowerLevels₃
