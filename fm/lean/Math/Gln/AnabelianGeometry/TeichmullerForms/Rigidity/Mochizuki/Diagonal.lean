import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Parameters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open WithZero Algebra.TensorProduct
open scoped TensorProduct IntermediateField

section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [IsFunctionField k L] {t : L}
  [IsParameter k t] {v : Place k L}

def evalAt (hv : t ∈ v.ring) : regular k t .univ →ₐ[k] k :=
  have mem (a : regular k t .univ) := mem_regular_univ.1 a.2 v hv
  have near (a : regular k t .univ) := (v.eval_eq_iff (mem a)).1 rfl
  { toFun a := v.eval a.1
    map_one' := (v.eval_eq_iff (mem _)).2 (by simp)
    map_zero' := (v.eval_eq_iff (mem _)).2 (by simp)
    commutes' _ := (v.eval_eq_iff (mem _)).2 (by simp)
    map_add' a b := (v.eval_eq_iff (mem _)).2 <| by
      simpa [add_sub_add_comm] using v.valuation.map_add_lt (near a) (near b)
    map_mul' a b := (v.eval_eq_iff (mem _)).2 <| by
      have mul {x y : L} (hx : x ∈ v.ring) (hy : v.valuation y < 1) : v.valuation (x * y) < 1 :=
        map_mul v.valuation x y ▸ (mul_le_of_le_one_left' (v.valuation_le_one_iff.2 hx)).trans_lt hy
      convert v.valuation.map_add_lt (mul (mem a) (near b)) (mul (v.algebraMap_mem (v.eval b.1)) (near a)) using 2
      simp only [Subalgebra.coe_mul, map_mul]
      ring }

theorem evalAt_eq_zero (hv : t ∈ v.ring) {a : regular k t .univ} : evalAt hv a = 0 ↔ v.valuation a.1 < 1 :=
  (v.eval_eq_iff (mem_regular_univ.1 a.2 v hv)).trans (by simp)

theorem evalAt_ne_zero (hv : t ∈ v.ring) {a : regular k t .univ} : evalAt hv a ≠ 0 ↔ v.valuation a.1 = 1 :=
  (evalAt_eq_zero hv).not.trans (v.valuation_le_one_iff.2 (mem_regular_univ.1 a.2 v hv)).not_lt_iff_eq

theorem evalAt_eq_zero_iff_ord_pos (hv : t ∈ v.ring) {a : regular k t .univ} (ha : a.1 ≠ 0) :
    evalAt hv a = 0 ↔ 0 < v.ord a.1 := by
  rw [evalAt_eq_zero, v.valuation_eq_exp ha, ← exp_zero, exp_lt_exp, neg_lt_zero]

end

theorem exists_norm_eval_le {k L : Type} [NormedField k] [IsAlgClosed k] [Field L] [Algebra k L]
    [IsFunctionField k L] {t a : L} [IsParameter k t] (ha : a ∈ regular k t .univ) :
    ∃ K, ∀ v : Place k L, t ∈ v.ring → ‖v.eval t‖ ≤ 1 → ‖v.eval a‖ ≤ K := by
  let j := Subalgebra.inclusion (Algebra.adjoin_singleton_le (self_mem_regular (k := k) (t := t) (S := .univ)))
  have (b : Algebra.adjoin k {t}) :
      ∃ K, ∀ (v : Place k L) (hv : t ∈ v.ring), ‖v.eval t‖ ≤ 1 → ‖evalAt hv (j b)‖ ≤ K := by
    obtain ⟨Q, hQ⟩ := Algebra.adjoin_mem_exists_aeval k t b.2
    have e : j b = Polynomial.aeval ⟨t, self_mem_regular⟩ Q :=
      Subtype.ext (by rw [Polynomial.aeval_subalgebra_coe, hQ]; rfl)
    refine ⟨∑ i ∈ .range (Q.natDegree + 1), ‖Q.coeff i‖, fun v hv h => ?_⟩
    rw [e, Polynomial.aeval_eq_sum_range, map_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [map_smul, map_pow, norm_smul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)
  choose K hK using this
  obtain ⟨Q, hQ, root⟩ := mem_regular_iff_isIntegral.1 ha
  replace root : Q.eval₂ (j : _ →+* regular k t .univ) ⟨a, ha⟩ = 0 :=
    Subtype.ext ((Q.hom_eval₂ _ (regular k t .univ).val.toRingHom _).trans root)
  refine ⟨max 1 (∑ i ∈ .range Q.natDegree, K (Q.coeff i)), fun v hv h =>
    le_max_iff.2 ((le_total _ 1).imp_right fun h₁ => ?_)⟩
  have e := congrArg (evalAt hv) root
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hQ.coeff_natDegree] at e
  simp only [map_add, map_sum, map_mul, map_pow, map_one, one_mul, map_zero] at e
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le h₁) Q.natDegree)
  calc _ = ‖∑ i ∈ .range Q.natDegree, evalAt hv (j (Q.coeff i)) * v.eval a ^ (i + 1)‖ := by
        simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, norm_mul]
        rw [mul_comm, ← norm_pow, ← norm_neg]
        exact congrArg (‖·‖ * _) (neg_eq_of_add_eq_zero_left e)
    _ ≤ _ := by
        rw [Finset.sum_mul]
        refine norm_sum_le_of_le _ fun i hi => norm_mul_le_of_le (hK _ v hv h) ?_
        rw [norm_pow]
        exact pow_le_pow_right₀ h₁ (Finset.mem_range.1 hi)

variable (k : Type) {L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L]
  [IsFunctionField k L] (t : L) [IsParameter k t]

omit [IsAlgClosed k] [CharZero k] in
theorem exists_zero_of_ne_top {I : Ideal (regular k t .univ)} (hI : I ≠ ⊤) :
    ∃ v : Place k L, t ∈ v.ring ∧ ∀ a ∈ I, v.valuation a.1 < 1 := by
  obtain ⟨V, le, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (regular k t .univ).toSubring) I hI
  have h (a : regular k t .univ) (ha : a ∈ I) : a.1 = 0 ∨ a.1⁻¹ ∉ V := V.mem_nonunits_iff_or.1 (hV ⟨a, ha, rfl⟩)
  by_cases e : V = ⊤
  · obtain ⟨v, hv⟩ := Place.exists_notMem (IsParameter.transcendental (k := k) (t := t⁻¹))
    exact ⟨v, (v.ring.mem_or_inv_mem t).resolve_right hv, fun a ha => by
      simp [(h a ha).resolve_right (not_not.2 (e.ge trivial))]⟩
  let v : Place k L := ⟨V, e, fun c => le ((regular k t .univ).algebraMap_mem c)⟩
  refine ⟨v, le (self_mem_regular (k := k)), fun a ha => (h a ha).elim (by simp +contextual) fun h => ?_⟩
  contrapose! h
  exact v.valuation_le_one_iff.1 (map_inv₀ v.valuation _ ▸ inv_le_one_of_one_le₀ h)

theorem exists_mul_mem_regular {v : Place k L} (hv : t ∈ v.ring) {x : L} (hx : x ∈ v.ring) :
    ∃ d ∈ regular k t .univ, v.valuation d = 1 ∧ d * x ∈ regular k t .univ := by
  obtain ⟨u, hu⟩ := Place.exists_notMem (IsParameter.transcendental (k := k) (t := t))
  let E : Divisor k L := .single u (2 * genus k L + (principalDivisor k x)⁻.degree)
  have hE {w : Place k L} (hw : t ∈ w.ring) : E w = 0 := Finsupp.single_eq_of_ne (by rintro rfl; exact hu hw)
  have mem {y} (hy : y ∈ sections E) : y ∈ regular k t .univ :=
    mem_regular_univ.2 fun w hw => w.valuation_le_one_iff.1 (by simpa [hE hw] using hy w)
  obtain ⟨d, hd, h⟩ := exists_mem_sections_valuation_eq (D := E - (principalDivisor k x)⁻)
    (by rw [map_sub, Finsupp.degree_single, add_sub_cancel_right]) v
  refine ⟨d, mem (sections_mono (sub_le_self _ (negPart_nonneg _)) hd), ?_,
    mem (by simpa using mul_mem_sections hd (mem_sections_negPart x))⟩
  simp [h, hE hv, negPart_principalDivisor_apply, v.ord_nonneg_iff.2 hx]

theorem exists_regular_ord_eq_one {v : Place k L} (hv : t ∈ v.ring) : ∃ s : regular k t .univ, v.ord s.1 = 1 := by
  obtain ⟨x, hx⟩ := v.exists_ord_eq_one
  obtain ⟨d, -, hd, h⟩ := exists_mul_mem_regular k t hv (x := x) (v.ord_nonneg_iff.1 (by omega))
  exact ⟨⟨_, h⟩, by rwa [Place.ord, map_mul, hd, one_mul]⟩

theorem eq_of_evalAt_eq {v w : Place k L} (hv : t ∈ v.ring) (hw : t ∈ w.ring)
    (h : ∀ a, evalAt hw a = evalAt hv a) : v = w := by
  refine Place.eq_of_ring_le fun x hx => ?_
  obtain ⟨d, hd, unit, mem⟩ := exists_mul_mem_regular k t hv hx
  have : w.valuation d = 1 := (evalAt_ne_zero hw (a := ⟨d, hd⟩)).1 (h _ ▸ (evalAt_ne_zero hv).2 unit)
  simpa [← w.valuation_le_one_iff, this] using mem_regular_univ.1 mem w hw

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem finiteType_regular : Algebra.FiniteType k (regular k t .univ) := by
  have ht := IsParameter.transcendental (k := k) (t := t)
  have := IsFunctionField.finiteDimensional_adjoin ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  let e := Polynomial.algEquivOfTranscendental k t ht
  have := IsPrincipalIdealRing.of_surjective e e.surjective
  let j := Subalgebra.inclusion (Algebra.adjoin_singleton_le (self_mem_regular (k := k) (t := t) (S := .univ)))
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k (Algebra.adjoin k {t}) (regular k t .univ) := .of_algebraMap_eq' rfl
  have : IsScalarTower (Algebra.adjoin k {t}) (regular k t .univ) L := .of_algebraMap_eq' rfl
  have : IsIntegralClosure (regular k t .univ) (Algebra.adjoin k {t}) L :=
    ⟨Subtype.val_injective, by simp [← mem_regular_iff_isIntegral]⟩
  have := IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ L (regular k t .univ)
  exact .trans (.equiv inferInstance e) inferInstance

section diagonal
variable {k} {A : Type} [CommRing A] [Algebra k A]
omit [IsAlgClosed k] [CharZero k]

def CutsDiagonal (s : A) (G : A ⊗[k] A) : Prop := ∀ a : A, 1 ⊗ₜ s - s ⊗ₜ 1 ∣ G * (1 ⊗ₜ a - a ⊗ₜ 1)

theorem exists_cutsDiagonal [Algebra.FiniteType k A] (f : A →ₐ[k] k) {s : A} (hs : f s = 0)
    (h : ∀ a, f a = 0 → ∃ d, f d ≠ 0 ∧ s ∣ d * a) : ∃ G : A ⊗[k] A, CutsDiagonal s G ∧ f (lmul' k G) = 1 := by
  let δ (a : A) : A ⊗[k] A := 1 ⊗ₜ a - a ⊗ₜ 1
  let I := RingHom.ker (f.comp (lmul' k (S := A)))
  let J := Ideal.span {δ s} ⊔ I • KaehlerDifferential.ideal k A
  have mem := KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k (S := A)
  have small (x y a : A) (h : f (x * y) = 0) : x ⊗ₜ y * δ a ∈ J :=
    Submodule.mem_sup_right (Submodule.smul_mem_smul (show x ⊗ₜ y ∈ I from h) (mem a))
  have key (a) (ha : f a = 0) : δ a ∈ J := by
    obtain ⟨d, hd, b, e⟩ : ∃ d, f d = 1 ∧ s ∣ d * a := by
      obtain ⟨d, hd, e⟩ := h a ha
      exact ⟨algebraMap k A (f d)⁻¹ * d, by simp [hd], by rw [mul_assoc]; exact e.mul_left _⟩
    convert J.add_mem (J.sub_mem (J.add_mem (small (1 - d) 1 a (by simp [hd])) (small s 1 b (by simpa)))
      (small 1 a d (by simpa))) (J.mul_mem_left (1 ⊗ₜ b) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
    simp only [δ, mul_sub, sub_mul, TensorProduct.sub_tmul, tmul_mul_tmul, one_mul, mul_one, mul_comm a d,
      mul_comm b s, e]
    abel
  have le : KaehlerDifferential.ideal k A ≤ J := by
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    simpa [δ, TensorProduct.tmul_sub, TensorProduct.sub_tmul, TensorProduct.smul_tmul] using
      key (a - f a • 1) (by simp)
  obtain ⟨G, hG, h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (KaehlerDifferential.ideal_fg k A) le_rfl le
  exact ⟨G, fun a => Ideal.mem_span_singleton.1 (h ⟨_, mem a, rfl⟩), by simpa [I, sub_eq_zero] using hG⟩

theorem CutsDiagonal.exists_chainRule {s : A} {G : A ⊗[k] A} (h : CutsDiagonal s G) (a : A) :
    ∃ b : A, ∀ (V : Type) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
      (D : Derivation k A V), lmul' k G • D a = b • D s := by
  obtain ⟨H, e⟩ := h a
  exact ⟨lmul' k H, fun V _ _ _ _ D => by
    simpa [D.tensorProductTo_mul, D.tensorProductTo_tmul] using congrArg D.tensorProductTo e⟩

theorem CutsDiagonal.exists_slice {s : A} {G : A ⊗[k] A} (h : CutsDiagonal s G) (f : A →ₐ[k] k) :
    ∃ g : A, (∀ f' : A →ₐ[k] k, f' g = productMap f f' G) ∧
      ∀ a, s - algebraMap k A (f s) ∣ g * (a - algebraMap k A (f a)) := by
  let φ := productMap ((Algebra.ofId k A).comp f) (.id k A)
  refine ⟨φ G, fun f' => ?_, fun a => by simpa [φ] using map_dvd φ (h a)⟩
  exact DFunLike.congr_fun (show f'.comp φ = productMap f f' from ext' (by simp [φ])) G

end diagonal

theorem exists_sum_cutsDiagonal : ∃ (n : ℕ) (s : Fin n → regular k t .univ) (G : Fin n → _),
    (∀ i, Transcendental k (s i).1 ∧ CutsDiagonal (s i) (G i)) ∧ ∑ i, lmul' k (G i) = 1 := by
  have := finiteType_regular k t
  have top : Ideal.span {g | ∃ (s : regular k t .univ) (G : _),
      Transcendental k s.1 ∧ CutsDiagonal s G ∧ lmul' k G = g} = ⊤ := by
    by_contra h
    obtain ⟨v, hv, h⟩ := exists_zero_of_ne_top k t h
    obtain ⟨s, hs⟩ := exists_regular_ord_eq_one k t hv
    have h₀ := v.ne_zero_of_ord_ne_zero (hs ▸ one_ne_zero)
    obtain ⟨G, hG, e⟩ := exists_cutsDiagonal (evalAt hv) ((evalAt_eq_zero_iff_ord_pos hv h₀).2 (by omega))
      fun a ha => by
        obtain ⟨d, hd, unit, mem⟩ := exists_mul_mem_regular k t hv (x := a.1 * s.1⁻¹) <| by
          by_cases e : a.1 = 0
          · simp [e]
          have := (evalAt_eq_zero_iff_ord_pos hv e).1 ha
          rw [← v.ord_nonneg_iff, v.ord_mul e (inv_ne_zero h₀), v.ord_inv]
          omega
        exact ⟨⟨d, hd⟩, (evalAt_ne_zero hv).2 unit, ⟨_, mem⟩, Subtype.ext (by simp only [Subalgebra.coe_mul]; field_simp)⟩
    exact one_ne_zero (e.symm.trans ((evalAt_eq_zero hv).2
      (h _ (Ideal.subset_span ⟨s, G, v.transcendental_of_ord_ne_zero (by omega), hG, rfl⟩))))
  obtain ⟨n, c, g, h⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 top)
  choose s G hs hG e using fun i => (g i).2
  exact ⟨n, s, fun i => c i ⊗ₜ 1 * G i, fun i => ⟨hs i, fun a => (hG i a).trans (mul_dvd_mul_right (dvd_mul_left _ _) _)⟩,
    by simpa [e] using h⟩

theorem sum_smul_derivation_eq_zero {V : Type} [AddCommGroup V] [Module k V]
    [Module (regular k t .univ) V] [IsScalarTower k (regular k t .univ) V]
    (D : Derivation k (regular k t .univ) V) {ι : Type} [Fintype ι] (a b : ι → regular k t .univ)
    (h : ∑ i, (a i).1 * derivative k t (b i).1 = 0) : ∑ i, a i • D (b i) = 0 := by
  obtain ⟨n, s, G, hG, e⟩ := exists_sum_cutsDiagonal k t
  rw [← one_smul (regular k t .univ) (∑ i, a i • D (b i)), ← e, Finset.sum_smul]
  refine Finset.sum_eq_zero fun j _ => ?_
  choose c hc using (hG j).2.exists_chainRule
  have key (V : Type) [AddCommGroup V] [Module k V] [Module (regular k t .univ) V]
      [IsScalarTower k (regular k t .univ) V] (D : Derivation k (regular k t .univ) V) :
      lmul' k (G j) • ∑ i, a i • D (b i) = (∑ i, a i * c (b i)) • D (s j) := by
    simp only [Finset.smul_sum, Finset.sum_smul, mul_smul, smul_comm (lmul' k (G j)) (a _), hc]
  have : (∑ i, a i * c (b i)).1 * derivative k t (s j).1 = 0 :=
    (key L ((derivative k t).compAlgebraMap _)).symm.trans (smul_eq_zero_of_right _ h)
  rw [key, show ∑ i, a i * c (b i) = 0 from Subtype.ext ((mul_eq_zero.1 this).resolve_right
    ((derivative_ne_zero_iff IsParameter.transcendental).2 (hG j).1)), zero_smul]

open Classical in
theorem CutsDiagonal.mul_ord {s : regular k t .univ} {G} (h : CutsDiagonal s G) (hs : Transcendental k s.1)
    {v w : Place k L} (hv : t ∈ v.ring) (hw : t ∈ w.ring) :
    productMap (evalAt hv) (evalAt hw) G * w.ord (s.1 - algebraMap k L (v.eval s.1)) =
      if v = w then evalAt hv (lmul' k G) else 0 := by
  obtain ⟨g, hg, dvd⟩ := h.exists_slice (evalAt hv)
  have diag : (evalAt hv).comp (lmul' k) = productMap (evalAt hv) (evalAt hv) := ext' (by simp)
  rw [← AlgHom.comp_apply, diag, ← hg, ← hg]
  set z := s - algebraMap k _ (evalAt hv s)
  have hz : z.1 ≠ 0 := sub_ne_zero.2 fun e => hs (e ▸ isAlgebraic_algebraMap (evalAt hv s))
  change _ * (w.ord z.1 : k) = _
  split_ifs with e
  · subst e
    refine mul_right_eq_self₀.2 (or_iff_not_imp_right.2 fun unit => ?_)
    have pos := (evalAt_eq_zero_iff_ord_pos hv hz).1 (by simp [z])
    obtain ⟨a, ha⟩ := exists_regular_ord_eq_one k t hv
    obtain ⟨b, e⟩ := dvd a
    rw [(evalAt_eq_zero_iff_ord_pos hv (v.ne_zero_of_ord_ne_zero (ha ▸ one_ne_zero))).2 (by omega), map_zero,
      sub_zero] at e
    have one : v.ord (z.1 * b.1) = 1 := by
      rwa [← Subalgebra.coe_mul, ← e, Subalgebra.coe_mul, Place.ord, map_mul, (evalAt_ne_zero hv).1 unit, one_mul]
    have := v.ord_mul hz (right_ne_zero_of_mul (v.ne_zero_of_ord_ne_zero (one ▸ one_ne_zero)))
    have := v.ord_nonneg_iff.2 (mem_regular_univ.1 b.2 v hv)
    exact Int.cast_eq_one.2 (by omega)
  by_cases unit : evalAt hw z = 0
  · refine mul_eq_zero_of_left (of_not_not fun h => e (eq_of_evalAt_eq k t hv hw fun a => ?_)) _
    simpa [unit, h, sub_eq_zero] using map_dvd (evalAt hw) (dvd a)
  · simp [Place.ord, (evalAt_ne_zero hw).1 unit]

open Classical in
theorem exists_cauchyKernel : ∃ (ι : Type) (_ : Fintype ι) (a b s : ι → regular k t .univ),
    (∀ i, Transcendental k (s i).1) ∧ ∀ v w : Place k L, t ∈ v.ring → t ∈ w.ring →
      ∑ i, v.eval (a i).1 * w.eval (b i).1 * w.ord ((s i).1 - algebraMap k L (v.eval (s i).1)) =
        if v = w then 1 else 0 := by
  obtain ⟨n, s, G, hG, e⟩ := exists_sum_cutsDiagonal k t
  choose m a b h using fun i => TensorProduct.exists_sum_tmul_eq (G i)
  refine ⟨Σ i, Fin (m i), inferInstance, fun i => a i.1 i.2, fun i => b i.1 i.2, (s ·.1), fun i => (hG _).1,
    fun v w hv hw => ?_⟩
  calc _ = ∑ i, if v = w then evalAt hv (lmul' k (G i)) else 0 := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (hG i).2.mul_ord k t (hG i).1 hv hw, h i, map_sum, Finset.sum_mul]
        rfl
    _ = _ := by rw [Finset.sum_ite_irrel, ← map_sum, e, map_one, Finset.sum_const_zero]

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
