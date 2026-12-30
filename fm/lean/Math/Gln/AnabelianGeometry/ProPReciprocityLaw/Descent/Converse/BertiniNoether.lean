import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Gauss
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Valuations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent.Converse
open Filter IntermediateField Polynomial Forms.Rigidity Forms.Moduli.StableReduction AnabelianReciprocityLaw.Degeneration.Line

variable {k F E ι : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra k E]

open scoped algebraAdjoinAdjoin in
theorem exists_relation (hF : Algebra.trdeg k F = 1) {z : F} (hz : Transcendental k z) (t : F) :
    ∃ Φ : k[X][X], Φ ≠ 0 ∧ Φ.eval₂ (aeval z).toRingHom t = 0 := by
  have := (trdeg_eq_one_iff_isAlgebraic hz).1 hF
  obtain ⟨Φ, Φ0, h⟩ := (Algebra.IsAlgebraic.trans (Algebra.adjoin k {z}) k⟮z⟯ F).isAlgebraic t
  let e := algEquivOfTranscendental k z hz
  obtain ⟨Φ, rfl⟩ := map_surjective e.toRingHom e.surjective Φ
  refine ⟨Φ, fun h => Φ0 (by simp [h]), ?_⟩
  rw [← h, aeval_def, eval₂_map]
  congr 1
  ext <;> simp [e]

section
variable [IsAlgClosed k] {U W W' : ValuationSubring F} {x π : F}

theorem rational_induction {q : F → Prop} (const : ∀ c, q (algebraMap k F c))
    (linear : ∀ c, q (x - algebraMap k F c)) (mul : ∀ a b, q a → q b → q (a * b))
    (inv : ∀ a, q a → q a⁻¹) {a : F} (ha : a ∈ k⟮x⟯) : q a := by
  have (f : k[X]) : q (aeval x f) := by
    induction f using linear_induction with
    | const c => simpa using const c
    | linear c f h => simpa using mul _ _ (linear c) h
  obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  exact div_eq_mul_inv (aeval x f) _ ▸ mul _ _ (this f) (inv _ (this g))

theorem mem_iff_of_isGauss (h : IsGauss k W.valuation x) (h' : IsGauss k W'.valuation x)
    (hk : ∀ c, algebraMap k F c ∈ W ↔ algebraMap k F c ∈ W') {a : F} (ha : a ∈ k⟮x⟯) : a ∈ W ↔ a ∈ W' := by
  simp only [← ValuationSubring.valuation_le_one_iff] at hk ⊢
  obtain ⟨c, e, e'⟩ := rational_induction (q := fun a => ∃ c, W.valuation a = W.valuation (algebraMap k F c) ∧
    W'.valuation a = W'.valuation (algebraMap k F c)) (fun c => ⟨c, rfl, rfl⟩) (fun c => by
      rw [h, h']
      by_cases hc : W.valuation (algebraMap k F c) ≤ 1
      · exact ⟨1, by simp [hc, (hk c).1 hc]⟩
      · exact ⟨c, max_eq_right (le_of_not_ge hc), max_eq_right (le_of_not_ge (mt (hk c).2 hc))⟩)
    (fun a b ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c * d, by simp [hc, hd]⟩) (fun a ⟨c, hc⟩ => ⟨c⁻¹, by simp [hc]⟩) ha
  rw [e, e', hk]

theorem exists_zero (h : IsGauss k W.valuation x) :
    ∃ U ≤ W, (∀ c, algebraMap k F c ∈ W → algebraMap k F c ∈ U) ∧ U.valuation x < 1 := by
  let O := W.comap (algebraMap k F)
  let j : O →+* W := ((algebraMap k F).comp O.subtype).codRestrict W fun c => c.2
  let f := (aeval x).toRingHom.comp (mapRingHom O.subtype)
  obtain ⟨U, le, hU⟩ := exists_valuationSubring_le (R := W) f
    ((IsLocalRing.maximalIdeal W).comap (j.comp constantCoeff)) (fun g => by
      change aeval x (g.map O.subtype) ∈ W
      rw [aeval_def, eval₂_map, eval₂_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (g.coeff i).2 (pow_mem (W.mem_of_valuation_le_one x h.eq_one.le) i))
    fun g hg => (W.valuation_lt_one_iff _).2 <| by
      have := (h.coeff_le (g.map O.subtype) 0).trans_lt hg
      rwa [coeff_map] at this
  exact ⟨U, le, fun c hc => by simpa [f] using (hU (C ⟨c, hc⟩)).1, by simpa [f] using (hU X).2⟩

theorem valuation_le_sum {n : ℕ} (le : U ≤ W) (hk : ∀ c, algebraMap k F c ∈ W → algebraMap k F c ∈ U)
    (hx : U.valuation x < 1) (hn : U.valuation x = U.valuation π ^ n) (hπ : W.valuation π = 1)
    (a : Fin n → k⟮x⟯) (j : Fin n) : W.valuation (a j) ≤ W.valuation (∑ i, a i • π ^ i.1) := by
  have π0 : π ≠ 0 := by rintro rfl; simp at hπ
  have u0 : U.valuation π ≠ 0 := by simpa
  have free (m : ℤ) (c : k) (h : U.valuation π ^ m = U.valuation (algebraMap k F c)) : m = 0 := by
    have e : W.valuation (algebraMap k F c) = 1 := by
      simpa [hπ] using congrArg (U.mapOfLE W le) h.symm
    have h₁ := hk c (W.mem_of_valuation_le_one _ e.le)
    have h₂ := hk c⁻¹ (W.mem_of_valuation_le_one _ (by simp [e]))
    simp only [← U.valuation_le_one_iff, map_inv₀, ← h] at h₁ h₂
    exact (zpow_eq_one_iff_right₀ zero_le fun h => by simp [hn, h] at hx).1
      (h₁.antisymm ((inv_le_one₀ (zpow_pos u0.pos m)).1 h₂))
  choose c m hc using fun i => rational_induction
    (q := fun a => ∃ (c : k) (m : ℤ), U.valuation a = U.valuation (algebraMap k F c) * U.valuation π ^ (n * m))
    (fun c => ⟨c, 0, by simp⟩) (fun c => by
      obtain h | h := lt_or_gt_of_ne (mt (free n c) (Nat.cast_ne_zero.2 j.pos.ne')) <;>
        rw [zpow_natCast, ← hn] at h
      · exact ⟨c, 0, by simpa using U.valuation.map_sub_eq_of_lt_right h⟩
      · exact ⟨1, 1, by simpa [hn] using U.valuation.map_sub_eq_of_lt_left h⟩)
    (fun a b ⟨c, m, h⟩ ⟨d, m', h'⟩ => ⟨c * d, m + m', by
      simp only [map_mul, h, h', mul_add, zpow_add₀ u0]; ac_rfl⟩)
    (fun a ⟨c, m, h⟩ => ⟨c⁻¹, -m, by simp [h, mul_comm]⟩) (a i).2
  have term (i : Fin n) : U.valuation (a i • π ^ i.1) =
      U.valuation (algebraMap k F (c i)) * U.valuation π ^ (n * m i + i) := by
    simp [Algebra.smul_def, hc, zpow_add₀ u0, mul_assoc]
  obtain ⟨i, -, max⟩ := Finset.univ.exists_max_image (fun i => U.valuation (a i • π ^ i.1)) ⟨j, by simp⟩
  suffices U.valuation (a i • π ^ i.1) ≤ U.valuation (∑ i, a i • π ^ i.1) by
    simpa [Algebra.smul_def, hπ] using valuation_le_of_le le ((max j (by simp)).trans this)
  by_cases c0 : c i = 0
  · simp [term, c0]
  refine (U.valuation.map_sum_eq_of_lt (Finset.mem_univ i) fun r hr => (max r (by simp)).lt_of_ne fun h => ?_).ge
  rw [term, term] at h
  have := free (n * m i + i - (n * m r + r)) (c r / c i) <| by
    rw [zpow_sub₀ u0, map_div₀, map_div₀, div_eq_div_iff (zpow_ne_zero _ u0) (by simpa), h, mul_comm]
  have := congrArg (· % (n : ℤ)) (sub_eq_zero.1 this)
  simp only [Int.mul_add_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt r.2,
    Nat.cast_inj, Fin.val_inj] at this
  simp [this] at hr

end

variable (k) in
structure IsGeneric (l : Filter ι) (W : ι → ValuationSubring F) : Prop where
  mem : ∀ z, ∀ᶠ i in l, z ∈ W i
  inv_mem : ∀ z, Transcendental k z → ∀ᶠ i in l, ∀ c, (z - algebraMap k F c)⁻¹ ∈ W i

variable {l : Filter ι} {W W' : ι → ValuationSubring F}

theorem valuation_eq_one {V : ValuationSubring F} {z : F} (hz : z ≠ 0) (h : z ∈ V) (h' : z⁻¹ ∈ V) :
    V.valuation z = 1 :=
  ((V.valuation_le_one_iff z).2 h).antisymm ((V.valuation.one_le_val_iff hz).2 ((V.valuation_le_one_iff _).2 h'))

theorem eventually_valuation_eq_one (h : ∀ z, ∀ᶠ i in l, z ∈ W i) {z : F} (hz : z ≠ 0) :
    ∀ᶠ i in l, (W i).valuation z = 1 := by
  filter_upwards [h z, h z⁻¹] with i using valuation_eq_one hz

theorem eventually_eval_congr (h : ∀ z, ∀ᶠ i in l, z ∈ W i) (z : F) (f : k[X]) :
    ∀ᶠ i in l, ∀ b, (W i).valuation (z - b) < 1 → (W i).valuation (aeval z f - aeval b f) < 1 := by
  induction f using Polynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
    filter_upwards [hf, hg] with i hf hg b hb
    simpa [add_sub_add_comm] using (W i).valuation.map_add_lt (hf b hb) (hg b hb)
  | monomial n c hf =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * X ^ n = f at hf
    filter_upwards [hf, h z, h (aeval z f)] with i hf hz hfz b hb
    rw [← (W i).valuation_le_one_iff] at hz hfz
    rw [show aeval z (f * X) - aeval b (f * X) = (aeval z f - aeval b f) * (z - (z - b)) + (z - b) * aeval z f by
      simp only [map_mul, aeval_X]; ring]
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    exacts [mul_lt_one_of_lt_of_le (hf b hb) (Valuation.map_sub_le _ hz hb.le), mul_lt_one_of_lt_of_le hb hfz]

namespace IsGeneric

theorem comap (h : IsGeneric k l W) (φ : E →ₐ[k] F) : IsGeneric k l fun i => (W i).comap φ.toRingHom :=
  ⟨fun z => h.mem (φ z), fun z hz => by
    simpa using h.inv_mem (φ z) (mt (isAlgebraic_algHom_iff φ φ.injective).1 hz)⟩

theorem isGauss (h : IsGeneric k l W) {x : F} (hx : Transcendental k x) :
    ∀ᶠ i in l, IsGauss k (W i).valuation x := by
  filter_upwards [h.mem x, h.inv_mem x hx] with i h h'
  exact .of_le ((W i).valuation_le_one ⟨x, h⟩) fun c => (Valuation.one_le_val_iff _
    (sub_ne_zero.2 fun e : x = algebraMap k F c => hx (e ▸ isAlgebraic_algebraMap c))).2 ((W i).valuation_le_one ⟨_, h' c⟩)

variable [IsAlgClosed k]

theorem of_isGauss (hF : Algebra.trdeg k F = 1) (h : ∀ z, ∀ᶠ i in l, z ∈ W i) {t : F}
    (ht : ∀ i, IsGauss k (W i).valuation t) : IsGeneric k l W := by
  refine ⟨h, fun z hz => ?_⟩
  obtain ⟨Φ, Φ0, hΦ⟩ : ∃ Φ : k[X][X], Φ ≠ 0 ∧ Φ.eval₂ (aeval z).toRingHom t = 0 := exists_relation hF hz t
  filter_upwards [Φ.support.eventually_all.2 fun m _ => eventually_eval_congr h z (Φ.coeff m),
    eventually_valuation_eq_one h (mt (transcendental_iff.1 hz _) (leadingCoeff_ne_zero.2 Φ0))] with i near one c
  by_contra hc
  replace near := fun m hm => near m hm _ ((W i).mem_nonunits_iff_or.2 (.inr hc))
  have : (W i).valuation (Φ.eval₂ (aeval z).toRingHom t - aeval t (Φ.map (evalRingHom c))) < 1 := by
    rw [aeval_def, eval₂_map, eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    simpa [← sub_mul, (ht i).eq_one, aeval_algebraMap_apply] using near m hm
  rw [hΦ, zero_sub, Valuation.map_neg] at this
  simpa [aeval_algebraMap_apply, one] using Valuation.map_add_lt _ (near _ (natDegree_mem_support_of_nonzero Φ0))
    (((ht i).coeff_le _ Φ.natDegree).trans_lt this)

variable [CharZero k] [IsFunctionField k F]

theorem exists_totallyRamified (P : Place k F) : ∃ x : F, Transcendental k x ∧
    P.ord x = Module.finrank k⟮x⟯ F ∧ ∀ Q : Place k F, x⁻¹ ∉ Q.ring → Q = P := by
  obtain ⟨f, hf, e⟩ := exists_mem_sections_valuation_eq (D := .single P (2 * genus k F + 1))
    (by rw [Finsupp.degree_single]; omega) P
  have pole : P.ord f < 0 := by rw [Place.ord, e, WithZero.log_exp, Finsupp.single_eq_same]; omega
  have regular (Q : Place k F) (h : Q ≠ P) : f ∈ Q.ring := Q.valuation_le_one_iff.1 (by simpa [h] using hf Q)
  have ht := P.transcendental_of_ord_ne_zero pole.ne
  have poles : (principalDivisor k f)⁻ = .single P (-P.ord f) := Finsupp.ext fun Q => by
    change (Q.ord f)⁻ = _
    obtain rfl | h := eq_or_ne Q P
    · simp [pole.le]
    · simp [h, Q.ord_nonneg_iff.2 (regular Q h)]
  have same : k⟮f⁻¹⟯ = k⟮f⟯ := eq_of_forall_ge_iff fun L => by simp
  refine ⟨f⁻¹, mt IsAlgebraic.inv_iff.1 ht, ?_, fun Q => not_imp_comm.1 (by simpa using regular Q)⟩
  rw [same, ← degree_negPart_principalDivisor ht, poles, Finsupp.degree_single, P.ord_inv]

theorem eventually_le (h : IsGeneric k l W) (h' : IsGeneric k l W')
    (hk : ∀ i c, algebraMap k F c ∈ W i ↔ algebraMap k F c ∈ W' i) : ∀ᶠ i in l, W i ≤ W' i := by
  refine mem_iff_ultrafilter.2 fun u hu => ?_
  obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨x, hx, order, unique⟩ := exists_totallyRamified P
  obtain ⟨π, hπ⟩ := P.exists_ord_eq_one
  have π0 := P.ne_zero_of_ord_ne_zero (hπ ▸ one_ne_zero)
  have x0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  obtain ⟨U, hU⟩ := (((h.isGauss hx).filter_mono hu).mono fun _ => exists_zero).choice
  let V : ValuationSubring F :=
    { carrier := {z | ∀ᶠ i in u, z ∈ U i}
      zero_mem' := .of_forall fun _ => zero_mem _
      one_mem' := .of_forall fun _ => one_mem _
      add_mem' ha hb := (Eventually.and ha hb).mono fun _ h => add_mem h.1 h.2
      mul_mem' ha hb := (Eventually.and ha hb).mono fun _ h => mul_mem h.1 h.2
      neg_mem' ha := Eventually.mono ha fun _ => neg_mem
      mem_or_inv_mem' z := Ultrafilter.eventually_or.1 (.of_forall fun i => (U i).mem_or_inv_mem z) }
  have zero : x⁻¹ ∉ V := fun hV =>
    let ⟨i, hi, hV⟩ := (hU.and hV).exists
    ((U i).mem_nonunits_iff_or.1 hi.2.2).resolve_left x0 hV
  have hV : V = P.ring := congrArg Place.ring <| unique ⟨V, fun e => zero (e.ge trivial),
    fun c => (hU.and (hu (h.mem (algebraMap k F c)))).mono fun _ h => h.1.2.1 c h.2⟩ zero
  have mem (z : F) (hz : P.ord z = 0) : ∀ᶠ i in u, z ∈ U i := hV.ge (P.ord_nonneg_iff.1 hz.ge)
  have unit : P.ord (x / π ^ Module.finrank k⟮x⟯ F) = 0 := by
    simp [div_eq_mul_inv, P.ord_mul, x0, π0, order, hπ]
  change ∀ᶠ i in u, W i ≤ W' i
  filter_upwards [hU, mem _ unit, mem _ ((P.ord_inv _).trans (neg_eq_zero.2 unit)), hu (h.isGauss hx),
    hu (h'.isGauss hx), hu (eventually_valuation_eq_one h.mem π0), hu (h'.mem π)]
    with i ⟨le, const, lt⟩ h₁ h₂ gauss gauss' one integral z hz
  have := valuation_eq_one (div_ne_zero x0 (pow_ne_zero _ π0)) h₁ h₂
  rw [map_div₀, map_pow] at this
  have key := valuation_le_sum le const lt (eq_of_div_eq_one this) one
  have := IsFunctionField.finiteDimensional_adjoin hx
  have free : LinearIndependent k⟮x⟯ fun j : Fin (Module.finrank k⟮x⟯ F) => π ^ j.1 :=
    Fintype.linearIndependent_iff.2 fun a ha j => by simpa [ha] using key a j
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    ((free.span_eq_top_of_card_eq_finrank' (by simp)).ge (Submodule.mem_top (x := z)))
  exact sum_mem fun j _ => mul_mem ((mem_iff_of_isGauss gauss gauss' (hk i) (a j).2).1 <|
    (W i).mem_of_valuation_le_one _ ((key a j).trans ((W i).valuation_le_one ⟨_, hz⟩))) (pow_mem integral _)

end IsGeneric
end MainClauses.AnabelianReciprocity.ProP.Descent.Converse
