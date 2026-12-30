import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.V
open IntermediateField ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)} {x r c : Ω}
variable (p C) in
def AuxiliaryElementCondition (x : Ω) : Prop := x ≠ 0 ∧ (∀ s ∈ MaxProPUnramifiedKernel L C p, s.1 x = x) ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → x ∈ V ∧ x⁻¹ ∈ V
section
omit hp [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω]
theorem un_neg₃ (h : AuxiliaryElementCondition p C x) : AuxiliaryElementCondition p C (-x) := ⟨neg_ne_zero.2 h.1, fun s m => by rw [map_neg, h.2.1 s m], fun V v o => ⟨neg_mem (h.2.2 V v o).1, inv_neg (a := x) ▸ neg_mem (h.2.2 V v o).2⟩⟩
theorem un_sub_of_un_pow_sub_pow (h : AuxiliaryElementCondition p C x) (a : IsAlgebraic K c) {n : ℕ} (k : AuxiliaryElementCondition p C (x ^ n - c ^ n)) : AuxiliaryElementCondition p C (x - c) := by
  have e := (Commute.all x c).geom_sum₂_mul n
  have o : x - c ≠ 0 := fun o => k.1 (by rw [← e, o, mul_zero])
  refine ⟨o, fun s m => by rw [map_sub, h.2.1 s m, (mem_Ge_iff_fixes_algebraic _ _).1 s.2 c a], fun V v q => ⟨sub_mem (h.2.2 V v q).1 (v.2 c a), ?_⟩⟩
  rw [show (x - c)⁻¹ = (x ^ n - c ^ n)⁻¹ * _ from (eq_inv_mul_iff_mul_eq₀ k.1).2 (by rw [← e, mul_inv_cancel_right₀ o])]
  exact mul_mem (k.2.2 V v q).2 (sum_mem fun i _ => mul_mem (pow_mem (h.2.2 V v q).1 _) (pow_mem (v.2 c a) _))
theorem exists_rootOfUnity_apply_eq_mul (s : Ω ≃ₐ[L] Ω) {n : ℕ} (n0 : n ≠ 0) (r0 : r ≠ 0) (e : s (r ^ n) = r ^ n) : ∃ ε, ε ^ n = 1 ∧ IsAlgebraic K ε ∧ s r = ε * r :=
  have a : (s r / r) ^ n = 1 := by rw [div_pow, ← map_pow, e, div_self (pow_ne_zero n r0)]
  ⟨_, a, .of_pow n0.bot_lt (a ▸ isAlgebraic_one), (div_mul_cancel₀ _ r0).symm⟩
end
theorem un_of_un_pow {k : ℕ} (h : AuxiliaryElementCondition p C (r ^ p ^ k)) : AuxiliaryElementCondition p C r := by
  have n0 : p ^ k ≠ 0 := NeZero.ne _
  have r0 : r ≠ 0 := fun o => h.1 (by rw [o, zero_pow n0])
  have pw : ∀ (V : ValuationSubring Ω) y, y ^ p ^ k ∈ V → y ∈ V := fun V y m => (V.valuation_le_one_iff y).1 ((pow_le_one_iff n0).1 (map_pow V.valuation y _ ▸ (V.valuation_le_one_iff _).2 m))
  have u : ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → r ∈ V ∧ r⁻¹ ∈ V := fun V v o => ⟨pw V _ (h.2.2 V v o).1, pw V _ (inv_pow r _ ▸ (h.2.2 V v o).2)⟩
  have := isGalois_of_isAlgClosed_of_charZero L
  have := compactSpace_Ge L
  have nN : (MaxProPUnramifiedKernel L C p).Normal := proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C hp.1 ▸ ProSigmaSurfaceGroups.NuS_normal L C {p}
  have : IsClosed (MaxProPUnramifiedKernel L C p : Set (Ge L)) := proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C hp.1 ▸ ProSigmaSurfaceGroups.isClosed_NuS L C {p}
  have qt : IsStableUnramifiedProPQuotient L C p (QuotientGroup.mk' (MaxProPUnramifiedKernel L C p)) := ⟨continuous_quot_mk, QuotientGroup.mk'_surjective _, (QuotientGroup.ker_mk' _).ge, (QuotientGroup.ker_mk' (MaxProPUnramifiedKernel L C p)).symm ▸ normal_map_Nu L C p⟩
  obtain ⟨_, _, P⟩ := compact_totallyDisconnected_proP_of_qt L qt
  let H := (MulAction.stabilizer _ r).comap (Ge L).subtype
  have o : IsOpen (H : Set (Ge L)) := (isOpen_stabilizer_algEquiv L r).preimage continuous_subtype_val
  have := H.quotient_finite_of_isOpen o
  have := H.finiteIndex_of_finite_quotient
  have o' := H.normalCore.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen o))
  refine ⟨r0, fun s m => H.normalCore_le (Subgroup.mem_sInf.1 m _ ⟨inferInstance, o', IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun g => ?_), fun V v q s i g => ?_⟩), u⟩
  · have := (inferInstance : H.normalCore.Normal).map _ (QuotientGroup.mk'_surjective (MaxProPUnramifiedKernel L C p))
    obtain ⟨e, q⟩ := exists_index_openSubgroup_eq_pow_of_proP hp.1 P ⟨H.normalCore.map (QuotientGroup.mk' _), QuotientGroup.isOpenMap_coe _ o'⟩
    obtain ⟨a, b, d⟩ := (H.normalCore.map (QuotientGroup.mk' (MaxProPUnramifiedKernel L C p))).pow_index_mem g
    rw [show Subgroup.index _ = _ from q] at d
    refine ⟨e + k, ?_⟩
    rw [pow_add, pow_mul, ← QuotientGroup.mk_pow, ← mul_inv_cancel_left a (g ^ p ^ e), QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).2 b, one_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    intro f
    rw [← conj_pow]
    have := nN.conj_mem _ (QuotientGroup.eq.1 d) f
    generalize f * _ * f⁻¹ = n at this
    obtain ⟨ε, x, y, z⟩ := exists_rootOfUnity_apply_eq_mul n.1 n0 r0 (h.2.1 n this)
    have : ∀ j : ℕ, (n.1 ^ j) r = ε ^ j * r := fun j => j.rec (by simp) fun j i => by rw [pow_succ', AlgEquiv.mul_apply, i, map_mul, map_pow, (mem_Ge_iff_fixes_algebraic _ _).1 n.2 ε y, z, pow_succ, mul_assoc]
    exact (this _).trans (by rw [x, one_mul])
  obtain ⟨a, b⟩ := u (V.comap (g.1.symm : Ω →+* Ω)) ⟨fun o => v.1 (eq_top_iff.2 fun y _ => by simpa using (o.ge trivial : g.1 y ∈ _)), fun y o => v.2 _ (isAlgebraic_algEquiv_apply L _ o)⟩ fun o => q (by convert o using 1; ext y; exact iff_of_eq (congrArg (· ∈ V) (g.1.symm.commutes y).symm))
  replace a : g.1.symm r ∈ V := a
  replace b : (g.1.symm r)⁻¹ ∈ V := map_inv₀ g.1.symm r ▸ b
  have w := (map_ne_zero g.1.symm).2 r0
  obtain ⟨ε, -, y, z⟩ := exists_rootOfUnity_apply_eq_mul s.1 n0 w (by rw [← map_pow]; exact g.1.eq_symm_apply.2 (h.2.1 _ (nN.conj_mem s (Subgroup.mem_sInf.2 fun U j => j.2.2.2 V v q s i) g)))
  refine g.1.eq_symm_apply.1 (z.trans (mul_eq_right₀ w |>.2 (by_contra fun n => ?_)))
  have := mul_lt_one_of_lt_of_le (i _ a) ((V.valuation_le_one_iff _).2 (mul_mem b (v.2 _ (y.sub isAlgebraic_one).inv)))
  rw [← map_mul, show s.1 _ = _ from z, show (_ : Ω) * _ = 1 by have := sub_ne_zero.2 n; field_simp, map_one] at this
  exact this.false
omit [Algebra.IsAlgebraic L Ω]
variable {t : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω] {D : Set (ValuationSubring K⟮t⟯)} (d : Algebra.trdeg (algebraicClosure K Ω) Ω = 1) {g : Ω ≃ₐ[K⟮t⟯] Ω} (cm : ∀ u ∈ Ge K⟮t⟯, g * u * g⁻¹ * u⁻¹ ∈ (MaxProPUnramifiedKernel _ D p).map (Ge _).subtype) (fx : ∀ ε, ε ^ p = 1 → g ε = ε)
include d cm fx
theorem apply_eq_mul_of_transcendental_scaling (tr : Transcendental K x) (f : ∀ u : Ω →+* Ω, u x = x → u t = t) (a : IsAlgebraic K c) (h : AuxiliaryElementCondition p D (x - c)) {ε} (b : IsAlgebraic K ε) (e : g x = ε * x) : g c = ε * c := by_contra fun n => by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨r, q⟩ := IsAlgClosed.exists_pow_nat_eq (x - c) hp.1.pos
  have R : AuxiliaryElementCondition p D r := un_of_un_pow (k := 1) (by rwa [pow_one, q])
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  have za : IsAlgebraic K ζ := .of_pow hp.1.pos (z.pow_eq_one ▸ isAlgebraic_one)
  have ga := isAlgebraic_algEquiv_apply _ g a
  have n' := sub_ne_zero.2 (Ne.symm n)
  have E : x = c + (ε * c - g c) / ((g r / r) ^ p - ε) := by
    have := h.1
    rw [div_pow, ← map_pow, q, map_sub, e, show (ε * x - g c) / (x - c) - ε = (ε * c - g c) / (x - c) by field_simp; ring, div_div_cancel₀ n', add_sub_cancel]
  have T : Transcendental K (g r / r) := fun o => tr (E ▸ a.add (div_eq_mul_inv (_ : Ω) _ ▸ ((b.mul a).sub ga).mul ((o.pow p).sub b).inv))
  obtain ⟨u, w⟩ := exists_algEquiv_map_transcendental_eq d (t := g r / r) (u := ζ * (g r / r)) (mt (isAlgebraic_algebraicClosure_iff_base _).1 T) fun o => T (by simpa [z.ne_zero hp.1.ne_zero] using za.inv.mul ((isAlgebraic_algebraicClosure_iff_base _).1 o))
  have k : ∀ y, IsAlgebraic K y → u y = y := fun y o => u.commutes ⟨y, mem_algebraicClosure_iff.2 o⟩
  have ux : u x = x := by rw [E, map_add, map_div₀, map_sub, map_sub, map_pow, w, mul_pow, z.pow_eq_one, one_mul, map_mul, k _ a, k _ b, k _ ga]
  let v : Ω ≃ₐ[K⟮t⟯] Ω := .ofRingEquiv (f := u.toRingEquiv) fun y => ringEquiv_fixes_adjoin_of_fixes_generators u.toRingEquiv {t} (fun y => k _ (isAlgebraic_algebraMap y)) (by rintro _ rfl; exact f (u : Ω →+* Ω) ux) y y.2
  have m : v ∈ Ge _ := (mem_Ge_iff_fixes_algebraic _ _).2 k
  obtain ⟨η, i, -, j⟩ := exists_rootOfUnity_apply_eq_mul v hp.1.ne_zero R.1 (by rw [q]; exact (map_sub u x c).trans (by rw [ux, k _ a]))
  obtain ⟨s, s1, s2⟩ := (normal_map_Nu _ D p).conj_mem' _ (cm v m) (v * g)
  have y : g (v r) = v (g r) := by
    have := R.2.1 s s1
    rw [show s.1 = (v * g)⁻¹ * (g * v) from s2.trans (by group)] at this
    exact (v * g).symm_apply_eq.1 this
  rw [j, map_mul, fx η i] at y
  replace w : v (g r / r) = _ := w
  rw [map_div₀, ← y, j, mul_div_mul_left _ _ (fun o => by simp [o, hp.1.ne_zero] at i), eq_comm, mul_eq_right₀ (div_ne_zero ((map_ne_zero g).2 R.1) R.1)] at w
  exact z.ne_one hp.1.one_lt w
theorem fixes_root_of_one_sub_zeta (tp : IsThreePointSet t D) {ζ : Ω} {n m : ℕ} (z : ζ ^ p ^ n = 1) (e : c ^ p ^ m = 1 - ζ) : g c = c := by
  have U : AuxiliaryElementCondition p D t ∧ AuxiliaryElementCondition p D (1 - t) := by
    have a : t ≠ 0 := fun o => tp.1 (o ▸ isAlgebraic_zero)
    have b : 1 - t ≠ 0 := fun o => tp.1 (sub_eq_zero.1 o ▸ isAlgebraic_one)
    have f : ∀ s : Ge K⟮t⟯, s.1 t = t := fun s => s.1.commutes (AdjoinSimple.gen _ t)
    have k : ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap _ Ω) ∉ D → t ∈ V ∧ (t * (1 - t))⁻¹ ∈ V := fun V v o => have q := (tp.2 V v).1 o
      ⟨(V.valuation_le_one_iff t).1 (not_lt.1 fun l => by rw [map_mul, V.valuation.map_sub_eq_of_lt_right (by rwa [map_one])] at q; exact (one_lt_mul'' l l).ne' q), (V.valuation_le_one_iff _).1 (by rw [map_inv₀, q, inv_one])⟩
    exact ⟨⟨a, fun s _ => f s, fun V v o => ⟨(k V v o).1, by convert mul_mem (k V v o).2 (sub_mem V.one_mem (k V v o).1) using 1; field_simp⟩⟩,
      b, fun s _ => by rw [map_sub, map_one, f], fun V v o => ⟨sub_mem V.one_mem (k V v o).1, by convert mul_mem (k V v o).2 (k V v o).1 using 1; field_simp⟩⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ n))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - y) (NeZero.pos (p ^ m))
  have ty : Transcendental K y := fun o => tp.1 (hy ▸ o.pow _)
  have tw : Transcendental K w := fun o => ty (by simpa [hw] using isAlgebraic_one.sub (o.pow (p ^ m)))
  have fy : ∀ u : Ω →+* Ω, u y = y → u t = t := fun u o => by rw [← hy, map_pow, o]
  have fw : ∀ u : Ω →+* Ω, u w = w → u t = t := fun u o => fy u (by have := map_pow u w (p ^ m); rwa [o, hw, map_sub, map_one, sub_right_inj] at this)
  have za : IsAlgebraic K ζ := .of_pow (NeZero.pos _) (z ▸ isAlgebraic_one)
  have ca : IsAlgebraic K c := .of_pow (NeZero.pos _) (e ▸ isAlgebraic_one.sub za)
  have Y : AuxiliaryElementCondition p D y := un_of_un_pow (k := n) (by rw [hy]; exact U.1)
  have Y1 : AuxiliaryElementCondition p D (y - 1) := un_sub_of_un_pow_sub_pow Y isAlgebraic_one (n := p ^ n) (by simpa [hy] using un_neg₃ U.2)
  have W : AuxiliaryElementCondition p D w := un_of_un_pow (k := m) (by simpa [hw] using un_neg₃ Y1)
  obtain ⟨ε, -, a, b⟩ := exists_rootOfUnity_apply_eq_mul g (NeZero.ne (p ^ n)) Y.1 (by rw [hy]; exact g.commutes (AdjoinSimple.gen _ t))
  obtain rfl : 1 = ε := by simpa using apply_eq_mul_of_transcendental_scaling d cm fx ty fy isAlgebraic_one Y1 a b
  obtain ⟨ε, -, a, b⟩ := exists_rootOfUnity_apply_eq_mul g (NeZero.ne (p ^ m)) W.1 (by rw [hw, map_sub, map_one, b, one_mul])
  obtain rfl : 1 = ε := by simpa using apply_eq_mul_of_transcendental_scaling d cm fx tw fw isAlgebraic_one (un_sub_of_un_pow_sub_pow W isAlgebraic_one (n := p ^ m) (by simpa [hw] using un_neg₃ Y)) a b
  simpa using apply_eq_mul_of_transcendental_scaling d cm fx tw fw ca (un_sub_of_un_pow_sub_pow W ca (n := p ^ m) (by simpa [hw, e] using un_neg₃ (un_sub_of_un_pow_sub_pow Y za (n := p ^ n) (by simpa [hy, z] using un_neg₃ U.2)))) a b
end ProPGrothendieck.CurvesOverTowers.V
