import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
theorem pow_appr_prod_eq_prod_pow_appr {p : ℕ} [Fact p.Prime] {K I : Type} [CommMonoid K] {z : K} {m : ℕ} (h : z ^ p ^ m = 1) (s : Finset I) (a : I → Multiplicative ℤ_[p]) :
    z ^ (∏ i ∈ s, a i).toAdd.appr m = ∏ i ∈ s, z ^ (a i).toAdd.appr m := by
  rw [Finset.prod_pow_eq_pow_sum]
  refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) h
  rw [Nat.cast_sum, toAdd_prod]
  exact map_sum (PadicInt.toZModPow m) _ s
theorem logDeriv_mul_prod_eq_add_sum {k K I : Type} [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (s : Finset I) {a : I → K} (h : ∀ i, a i ≠ 0) {w : K} (o : w ≠ 0) :
    D (w * ∏ i ∈ s, a i) / (w * ∏ i ∈ s, a i) = D w / w + ∑ i ∈ s, D (a i) / a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s n u =>
    have := mul_ne_zero o (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ s) => h i)
    have := h i
    rw [Finset.prod_insert n, Finset.sum_insert n, add_left_comm, ← u, mul_left_comm, D.leibniz (a i), smul_eq_mul, smul_eq_mul]
    generalize w * ∏ i ∈ s, a i = b at *
    field_simp
    ring
theorem leadingTermTraces_of (ls : AllLayersSmoothWithCoordinate) (ku : KummerFormExists) : LeadingTermTraces := by
  intro p _ Y T v D ζ t x na vc hζ rt va it sm dx H O e ξ nm o hO v1 ⟨ce, ld⟩
  obtain ⟨l1, l2⟩ := ls p Y T v D ζ t x na vc hζ rt va it sm dx
  have ku := ku p Y T v D ζ t x na vc hζ rt va it sm dx O e
  have : CompactSpace t.range := isCompact_iff_compactSpace.1 (isCompact_range rt.1)
  have := Subgroup.quotient_finite_of_isOpen H o
  have := Fintype.ofFinite (t.range ⧸ H)
  have := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N : OpenSubgroup Y.Q := ⟨O.toSubgroup.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O.toSubgroup.normalCore_isClosed O.isClosed)⟩
  have nN : N.toSubgroup.Normal := O.toSubgroup.normalCore_normal
  have c1 : Continuous fun d => d * (t d)⁻¹ := continuous_id.mul rt.1.inv
  let U : OpenSubgroup Y.Q := ⟨⟨⟨⟨{d | d * (t d)⁻¹ ∈ N.toSubgroup}, fun {a b} h k => by simpa [mul_assoc] using mul_mem h (nN.conj_mem _ k (t a))⟩, by simp⟩,
    fun {a} h => by simpa [mul_assoc] using nN.conj_mem' _ (inv_mem h) a⟩, N.isOpen.preimage c1⟩
  let ψ : Y.Q → U.toSubgroup → O.toSubgroup := fun g d => ⟨g⁻¹ * (d * (t d)⁻¹) * g⁻¹⁻¹, d.2 g⁻¹⟩
  let e' : U.toSubgroup →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ∏ q : t.range ⧸ H, e (ψ q.out d)) fun a b => by
    rw [← Equiv.prod_comp (Equiv.mulLeft ((t.rangeRestrict a)⁻¹ : t.range ⧸ H)) fun q => e (ψ q.out b), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    obtain ⟨h, k⟩ := QuotientGroup.mk_out_eq_mul H ((t.rangeRestrict a)⁻¹ * q.out)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.mk_inv] at k
    simp only [Equiv.coe_mulLeft]
    rw [k, ← mul_inv_cancel_comm (e ⟨_, hO _ h.2⟩) (e (ψ _ b)), ← map_inv e, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg e (Subtype.ext (by simp [ψ, mul_assoc]))
  have sl : ∀ a : t.range ⧸ H → T.KK, (∀ q, v (a q) < 1) → v (∑ q, a q) < 1 := fun a h => Finset.sum_induction a (v · < 1) (fun a b h k => (na a b).trans_lt (max_lt h k)) (by simp) fun q _ => h q
  rw [finsum_eq_sum_of_fintype]
  refine ⟨Finset.sum_induction _ (v · ≤ 1) (fun a b h k => (na a b).trans (max_le h k)) (by simp) fun q _ => (va _ _).trans_le v1, U, e', ?_, ?_,
    continuous_finsetProd _ fun q _ => ce.comp (((continuous_const.mul (c1.comp continuous_subtype_val)).mul continuous_const).subtype_mk _), ?_⟩
  · rintro _ ⟨d, rfl⟩
    change _ * _ ∈ N.toSubgroup
    rw [rt.2.1, mul_inv_cancel]
    exact one_mem _
  · rintro ⟨_, m⟩ ⟨d, rfl⟩
    exact Finset.prod_eq_one fun q _ => (congrArg e (Subtype.ext (by simp [ψ, rt.2.1]))).trans e.map_one
  obtain ⟨s₀, s1⟩ := (l2 O).1
  obtain ⟨⟨s, s2⟩, s3⟩ := l2 N
  have vp : v (p : T.KK) < 1 := by
    rw [← map_natCast (algebraMap (Qb p) T.KK), vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have ev := ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) vp).mul_const (v (D s))).eventually_lt_const (show 0 * v (D s) < 1 by simp)
  filter_upwards [ld, ev] with m ld ev y' k'
  obtain ⟨y, k⟩ := (ku s₀ m ce s1).1
  have y0 : ∀ q : t.range ⧸ H, T.af q.out y ≠ 0 := fun q => (map_ne_zero _).2 k.1
  have Y0 := Finset.prod_ne_zero_iff.2 fun q (_ : q ∈ Finset.univ) => y0 q
  obtain ⟨w, rfl⟩ : ∃ w, y' = w * ∏ q : t.range ⧸ H, T.af q.out y := ⟨_, (div_mul_cancel₀ _ Y0).symm⟩
  have w0 := left_ne_zero_of_mul k'.1
  have sa : ∀ d (c : Qb p) z, T.af d (c • z) = c • T.af d z := fun d c z => by rw [Algebra.smul_def, map_mul, T.lin.1, Algebra.smul_def]
  let S : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer (RingAut T.KK) w).comap T.af, T.lin.2 w⟩
  have fw : N.toSubgroup ⊓ t.ker ≤ (N ⊓ S).toSubgroup := fun d h => ⟨h.1, by
    have d1 : t d = 1 := h.2
    let u : U.toSubgroup := ⟨d, show d * (t d)⁻¹ ∈ N.toSubgroup by simpa [d1] using h.1⟩
    have a := k'.2 u
    have b : ∀ q : t.range ⧸ H, T.af d (T.af q.out y) = ζ m ^ (e (ψ q.out u)).toAdd.appr m • T.af q.out y := fun q => by
      rw [← sa, ← k.2, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
      simp [ψ, u, d1, mul_assoc]
    rw [map_mul, map_prod, Finset.prod_congr rfl fun q _ => b q, Finset.prod_smul, ← pow_appr_prod_eq_prod_pow_appr (hζ m).1.pow_eq_one, mul_smul_comm] at a
    exact mul_right_cancel₀ Y0 (smul_right_injective _ (pow_ne_zero _ ((hζ m).1.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))) a)⟩
  have dw := ((s3 _ inf_le_left fw s s2).2.2.2.2 w (IntermediateField.subset_adjoin _ _ fun d h => h.2)).2
  rw [mul_div_assoc, logDeriv_mul_prod_eq_add_sum D _ y0 w0, mul_add, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (na _ _).trans_lt (max_lt (lt_of_le_of_lt ?_ ev) (sl _ fun q => ?_))
  · rw [map_mul, map_pow, map_div₀]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (v.pos w0)).2 dw) (by positivity)
  · convert (va q.out _).trans_lt (ld y k)
    simp [l1, mul_div_assoc]
end ProPGrothendieck.CurveTowers.F
