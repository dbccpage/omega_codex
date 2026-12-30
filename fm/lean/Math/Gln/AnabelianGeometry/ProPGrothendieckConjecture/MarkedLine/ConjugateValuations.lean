import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ResidueValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Polynomial
theorem continuous_hom_trivial_of_characters_trivial (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {G : Type} [Group G] [TopologicalSpace G]
    (o : ∀ κ : G →* Ωˣ, IsLocallyConstant κ → (∀ g, ∃ n, κ g ^ p ^ n = 1) → ∀ g, κ g = 1) : ForallProPGroups p fun Q _ _ _ => ∀ h : G →* Q, Continuous h → ∀ s, h s = 1 := by
  intro Q _ _ _ _ _ _ hP h c s
  by_contra n
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := h s)) (Ne.symm n)
  obtain ⟨e, i⟩ := hP U.1
  let t := (QuotientGroup.mk' U.toSubgroup).comp h
  have : Finite (Q ⧸ U.toSubgroup) := Nat.finite_of_card_ne_zero (i.trans_ne (NeZero.ne _))
  have P := (IsPGroup.of_card (G := Q ⧸ U.toSubgroup) i).to_subgroup t.range
  have := P.isNilpotent
  have : Nontrivial t.range := ⟨t.rangeRestrict s, 1, fun a => u ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val a)) rfl⟩
  obtain ⟨y, -, a⟩ := SetLike.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial t.range)
  obtain ⟨g, rfl⟩ := t.rangeRestrict_surjective y
  obtain ⟨φ, b⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization t.range) Ω (a := .of (t.rangeRestrict g)) fun b => a ((QuotientGroup.eq_one_iff _).1 b)
  have : DiscreteTopology (Q ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  exact b (o ((φ.comp Abelianization.of).comp t.rangeRestrict) (((IsLocallyConstant.iff_continuous t.rangeRestrict).2 ((QuotientGroup.continuous_mk.comp c).subtype_mk _)).comp (φ.comp Abelianization.of))
    (fun g => (P (t.rangeRestrict g)).imp fun n a => by rw [MonoidHom.comp_apply, ← map_pow, a, map_one]) g)
variable {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω] {V W : ValuationSubring Ω}
theorem isLocallyConstant_algEquiv_apply₃ [Algebra.IsAlgebraic A Ω] (y : Ω) : IsLocallyConstant fun s : Ω ≃ₐ[A] Ω => s y := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
  (((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)).eventually (FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq y)).mono fun _ e => g.symm_apply_eq.1 e
theorem exists_ringEquiv_extending_base_equiv [IsAlgClosed Ω] [a : Algebra.IsAlgebraic A Ω] {B : Type} [Field B] [Algebra B Ω] [b : Algebra.IsAlgebraic B Ω] (e : A ≃+* B) : ∃ f : Ω ≃+* Ω, ∀ s, f (algebraMap A Ω s) = algebraMap B Ω (e s) :=
  have : IsAlgClosure A Ω := ⟨‹_›, a⟩
  have : IsAlgClosure B Ω := ⟨‹_›, b⟩
  ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e⟩
theorem exists_valuation_pow_eq_of_isAlgebraic₃ {r : Ω} (a : IsAlgebraic A r) (r0 : r ≠ 0) : ∃ e ≠ 0, ∃ c : A, V.valuation r ^ e = V.valuation (algebraMap A Ω c) := by
  classical
  obtain ⟨q, q0, z⟩ := a
  have n : ∀ i ∈ q.support, V.valuation (algebraMap A Ω (q.coeff i)) ≠ 0 := by simp
  have w : ∀ i j, i < j → j ∈ q.support → V.valuation (algebraMap A Ω (q.coeff i) * r ^ i) = V.valuation (algebraMap A Ω (q.coeff j) * r ^ j) →
      ∃ e ≠ 0, ∃ c : A, V.valuation r ^ e = V.valuation (algebraMap A Ω c) := fun i j l m e => ⟨j - i, by omega, q.coeff i / q.coeff j, by
    rw [map_div₀, map_div₀, eq_div_iff (n j m), ← mul_left_inj' (c := V.valuation r ^ i) (by simp [r0]), mul_right_comm, pow_sub_mul_pow _ l.le, mul_comm]
    simpa using e.symm⟩
  obtain ⟨j, m, l⟩ := q.support.exists_max_image (fun i => V.valuation (algebraMap A Ω (q.coeff i) * r ^ i)) (by simpa using q0)
  by_contra o
  have := V.valuation.map_sum_eq_of_lt m fun i b => (l i (Finset.mem_sdiff.1 b).1).lt_of_ne fun e => o ((lt_or_gt_of_ne (a := i) (b := j) (by simpa using (Finset.mem_sdiff.1 b).2)).elim
    (w i j · m e) (w j i · (Finset.mem_sdiff.1 b).1 e.symm))
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum] at z
  rw [z, map_zero, map_mul] at this
  exact mul_ne_zero (n j m) (by simp [r0]) this.symm
variable (d : Algebra.trdeg A Ω = 1) {u t : Ω} (n : Transcendental A u)
include d n
theorem isAlgebraic_over_simple_adjoin : Algebra.IsAlgebraic A⟮u⟯ Ω := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero d _ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen A u, fun o => n (isAlgebraic_iff.1 o :)⟩⟩)
variable (v : ∀ c, algebraMap A Ω c ∈ V) (l : V.valuation u < 1)
include v l
theorem exists_valuation_pow_eq_pow_div_pow {r : Ω} (r0 : r ≠ 0) : ∃ e ≠ 0, ∃ a b : ℕ, V.valuation r ^ e = V.valuation u ^ a / V.valuation u ^ b := by
  obtain ⟨e, e0, c, o⟩ := exists_valuation_pow_eq_of_isAlgebraic₃ (V := V) ((isAlgebraic_over_simple_adjoin d n).1 r) r0
  obtain ⟨a, b, f⟩ := (mem_adjoin_simple_iff A c.1).1 c.2
  rw [show algebraMap _ Ω c = _ from f, map_div₀] at o
  have z := FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ V u 0 v (by simpa using l)
  rw [z a (by rintro rfl; simp [r0] at o), z b (by rintro rfl; simp [r0] at o)] at o
  exact ⟨e, e0, _, _, by simpa using o⟩
theorem exists_ringEquiv_conj_valuationSubring [CharZero A] [IsAlgClosed Ω] (m : Transcendental A t) (w : ∀ c, algebraMap A Ω c ∈ W) (o : W.valuation t < 1) :
    ∃ g : Ω ≃+* Ω, (∀ c, g (algebraMap A Ω c) = algebraMap A Ω c) ∧ g u = t ∧ ∀ y, g y ∈ W ↔ y ∈ V := by
  have := isAlgebraic_over_simple_adjoin d n
  have := isAlgebraic_over_simple_adjoin d m
  have := hs_gal A⟮u⟯
  let e := (RatFunc.algEquivOfTranscendental u n).symm.trans (RatFunc.algEquivOfTranscendental t m)
  obtain ⟨f, a⟩ : ∃ f : Ω ≃+* Ω, ∀ s : A⟮u⟯, f s = e s := exists_ringEquiv_extending_base_equiv e.toRingEquiv
  have b : ∀ c, f (algebraMap A Ω c) = algebraMap A Ω c := fun c => (a (algebraMap A _ c)).trans (congrArg _ (e.commutes c))
  have c : f u = t := by simpa [e] using a (RatFunc.algEquivOfTranscendental u n .X)
  have z : ∀ {U : ValuationSubring Ω} {x}, Transcendental A x → U.valuation x < 1 → x⁻¹ ∉ U := fun n l => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).resolve_left fun e => n (e ▸ isAlgebraic_zero)
  obtain ⟨g, h⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := A⟮u⟯) V (W.comap f.toRingHom) ((existsUnique_place_at_natCast n rfl (u := AdjoinSimple.gen A u) rfl 0).unique ⟨v, by simpa using z n l⟩
    ⟨fun x => show f (algebraMap A Ω x) ∈ W from (b x).symm ▸ w x, by simpa [c] using z m o⟩)
  exact ⟨g.toRingEquiv.trans f, fun x => (congrArg f (g.commutes (algebraMap A _ x))).trans (b x), (congrArg f (g.commutes (AdjoinSimple.gen A u))).trans c, h⟩
end ProPGrothendieck.MarkedLine
