import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open IntermediateField WithZero

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

class IsFunctionField : Prop where
  exists_transcendental : ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F

@[ext] structure Place where
  ring : ValuationSubring F
  ne_top : ring ≠ ⊤
  algebraMap_mem : ∀ c : k, algebraMap k F c ∈ ring

variable {k F} in
open scoped algebraAdjoinAdjoin in
theorem trdeg_eq_one_iff_isAlgebraic {x : F} (hx : Transcendental k x) :
    Algebra.trdeg k F = 1 ↔ Algebra.IsAlgebraic k⟮x⟯ F := by
  have hi : AlgebraicIndependent k fun _ : Unit => x := algebraicIndependent_unique_type_iff.2 hx
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic
  rw [← isAlgebraic_adjoin_iff_top, Set.range_const] at hb
  rw [← hb]
  exact ⟨fun h => hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [h]),
    fun h => by simpa using h.lift_cardinalMk_eq_trdeg.symm⟩

theorem isFunctionField_iff :
    IsFunctionField k F ↔ Algebra.EssFiniteType k F ∧ Algebra.trdeg k F = 1 := by
  refine ⟨fun ⟨x, hx, _⟩ => ?_, fun ⟨_, h⟩ => ?_⟩
  · have : Algebra.EssFiniteType k k⟮x⟯ := essFiniteType_iff.2 (fg_adjoin_of_finite (by simp))
    exact ⟨.comp k k⟮x⟯ F, (trdeg_eq_one_iff_isAlgebraic hx).2 inferInstance⟩
  · obtain ⟨x, hx⟩ : Algebra.Transcendental k F := trdeg_ne_zero_iff.1 (by simp [h])
    have := (trdeg_eq_one_iff_isAlgebraic hx).1 h
    have := Algebra.EssFiniteType.of_comp k k⟮x⟯ F
    exact ⟨x, hx, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

theorem IsFunctionField.of_finite [IsFunctionField k F] (E : Type*) [Field E] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] : IsFunctionField k E := by
  obtain ⟨_, h⟩ := (isFunctionField_iff k F).1 ‹_›
  exact (isFunctionField_iff k E).2
    ⟨.comp k F E, by simpa [h, trdeg_eq_zero] using lift_trdeg_add_eq k F E |>.symm⟩

theorem IsFunctionField.of_isAlgebraic (E : Type*) [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [IsFunctionField k E] [Algebra.IsAlgebraic F E] :
    IsFunctionField k F := by
  obtain ⟨_, hE⟩ := (isFunctionField_iff k E).1 ‹_›
  have h : Algebra.trdeg k F = 1 := by simpa [hE, trdeg_eq_zero] using lift_trdeg_add_eq k F E
  obtain ⟨x, hx⟩ : Algebra.Transcendental k F := trdeg_ne_zero_iff.1 (by simp [h])
  have := (trdeg_eq_one_iff_isAlgebraic hx).1 h
  have := Algebra.IsAlgebraic.trans k⟮x⟯ F E
  have := Algebra.EssFiniteType.of_comp k k⟮x⟯ E
  have : FiniteDimensional k⟮x⟯ E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact ⟨x, hx, .left k⟮x⟯ F E⟩

theorem IsFunctionField.finiteDimensional (E : Type*) [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] [IsFunctionField k F] [IsFunctionField k E] : FiniteDimensional F E := by
  obtain ⟨_, hE⟩ := (isFunctionField_iff k E).1 ‹_›
  obtain ⟨_, hF⟩ := (isFunctionField_iff k F).1 ‹_›
  have h := lift_trdeg_add_eq k F E
  rw [hE, hF, Cardinal.lift_one, Cardinal.lift_one, Cardinal.add_eq_left_iff] at h
  have : Algebra.IsAlgebraic F E :=
    trdeg_eq_zero_iff.1 (by simpa [Cardinal.one_lt_aleph0.not_ge] using h)
  have := Algebra.EssFiniteType.of_comp k F E
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable {k F}

theorem IsFunctionField.finiteDimensional_adjoin [IsFunctionField k F] {x : F}
    (hx : Transcendental k x) : FiniteDimensional k⟮x⟯ F := by
  obtain ⟨_, h⟩ := (isFunctionField_iff k F).1 ‹_›
  have := (trdeg_eq_one_iff_isAlgebraic hx).1 h
  have := Algebra.EssFiniteType.of_comp k k⟮x⟯ F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem transcendental_iff_notMem_range [IsAlgClosed k] {x : F} :
    Transcendental k x ↔ x ∉ Set.range (algebraMap k F) :=
  not_congr ⟨fun h => minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)),
    fun ⟨c, hc⟩ => hc ▸ isAlgebraic_algebraMap c⟩

section valuations
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

variable (Γ) in
theorem exists_valuation_eq_zpow {x : F} {a : k⟮x⟯} (ha : a ≠ 0) :
    ∃ d : ℤ, ∀ (w : Valuation F Γ) [w.IsTrivialOn k], 1 < w x → w a = w x ^ d := by
  obtain ⟨p, q, h⟩ := (mem_adjoin_simple_iff k _).1 a.2
  have ⟨hp, hq⟩ : p ≠ 0 ∧ q ≠ 0 := by constructor <;> rintro rfl <;> simp_all
  refine ⟨p.natDegree - q.natDegree, fun w _ hx => ?_⟩
  simp [h, Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx, hp,
    hq, zpow_sub₀ hx.ne_zero]

theorem linearIndependent_of_valuations {ι : Type*} (w : ι → Valuation F Γ) (z : ι → F) (x : F)
    (hk : ∀ a : k, a ≠ 0 → ∃ d : ℤ, ∀ i, w i (algebraMap k F a) = w i x ^ d)
    (h₁ : ∀ i, 1 ≤ w i (z i)) (h₂ : ∀ i j, w i (z j) < w i x)
    (h₃ : ∀ i j, j ≠ i → w j (z j) ≤ w i (z i) → w i (z j) < w i (z i)) :
    LinearIndependent k z := by
  classical
  choose! d hd using hk
  refine linearIndependent_iff.2 fun c hc => by_contra fun h => ?_
  obtain ⟨i, hi, hmax⟩ := c.support.exists_max_image (fun i => toLex (d (c i), w i (z i)))
    (Finsupp.support_nonempty_iff.2 h)
  have hx := (h₁ i).trans_lt (h₂ i i)
  have hpos (n : ℤ) : 0 < w i x ^ n := zpow_pos (zero_lt_one.trans hx) n
  have hw (j) (hj : j ∈ c.support) : w i (c j • z j) = w i x ^ d (c j) * w i (z j) := by
    rw [Algebra.smul_def, map_mul, hd _ (Finsupp.mem_support_iff.1 hj)]
  suffices w i (Finsupp.linearCombination k z c) = w i (c i • z i) by
    rw [hc, map_zero, hw i hi] at this
    exact (mul_pos (hpos _) (zero_lt_one.trans_le (h₁ i))).ne this
  refine (w i).map_sum_eq_of_lt (f := fun j => c j • z j) hi fun j hj => ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
  rw [hw i hi, hw j hj.1]
  obtain hlt | ⟨heq : d _ = d _, hle⟩ := Prod.Lex.toLex_le_toLex.1 (hmax j hj.1)
  · calc _ < w i x ^ d (c j) * w i x := mul_lt_mul_of_pos_left (h₂ i j) (hpos _)
      _ ≤ w i x ^ d (c i) := zpow_add_one₀ hx.ne_zero _ ▸ zpow_le_zpow_right₀ hx.le hlt
      _ ≤ _ := le_mul_of_one_le_right' (h₁ i)
  · exact heq ▸ mul_lt_mul_of_pos_left (h₃ i j hj.2 hle) (hpos _)

private theorem eventually_lt_pow {a : ℤᵐ⁰} (ha : 1 < a) (b : ℤᵐ⁰) :
    ∀ᶠ n : ℕ in .atTop, b < a ^ n := by
  obtain ⟨m, hm⟩ := MulArchimedean.arch b ha
  exact (Filter.eventually_gt_atTop m).mono fun n hn => hm.trans_lt (pow_lt_pow_right₀ ha hn)

end valuations

namespace Place

theorem exists_notMem {x : F} (hx : Transcendental k x) : ∃ v : Place k F, x ∉ v.ring := by
  have : IsIntegrallyClosedIn (integralClosure k F).toSubring F :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure k F) F)
  obtain ⟨V, hV, h⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure k F).toSubring) (x := x) fun h => hx (IsIntegral.isAlgebraic h)
  exact ⟨⟨V, by rintro rfl; exact h trivial, fun c => hV isIntegral_algebraMap⟩, h⟩

theorem exists_algebraMap_notMem (v : Place k F) (K : Type*) [Field K] [Algebra K F]
    [Algebra.IsAlgebraic K F] : ∃ a : K, algebraMap K F a ∉ v.ring := by
  by_contra! h
  have : v.ring.valuation.IsTrivialOn K := .of_le_one _ fun a => v.ring.valuation_le_one ⟨_, h a⟩
  refine v.ne_top (v.ring.eq_top_iff.2 fun ⟨x, h₀, h₁⟩ => ?_)
  exact Valuation.transcendental_of_ne_one K x (by simpa using h₀) h₁
    (Algebra.IsAlgebraic.isAlgebraic x)

variable [IsFunctionField k F] (v : Place k F)

theorem exists_valuation :
    ∃ w : Valuation F ℤᵐ⁰, Function.Surjective w ∧ w.valuationSubring = v.ring := by
  let w := v.ring.valuation
  have : w.IsTrivialOn k := .of_le_one _ fun c => v.ring.valuation_le_one ⟨_, v.algebraMap_mem c⟩
  choose z hz using v.ring.valuation_surjective
  have hfin (x : F) (hx : 1 < w x) : (Set.Ico 1 (w x)).Finite := by
    have := IsFunctionField.finiteDimensional_adjoin
      (Valuation.transcendental_of_ne_one k x (by simpa using hx.ne_zero) hx.ne')
    refine LinearIndependent.finite (R := k⟮x⟯) <|
      linearIndependent_of_valuations (fun _ => w) (fun γ : Set.Ico 1 (w x) => z γ) x
      (fun a ha => (exists_valuation_eq_zpow _ ha).imp fun d hd _ => hd w hx) ?_ ?_ ?_ <;> grind
  obtain ⟨x, h₀, h₁⟩ := not_not.1 (mt v.ring.eq_top_iff.2 v.ne_top)
  have : Nontrivial v.ring.ValueGroupˣ := ⟨.mk0 _ h₀, 1, by simpa [Units.ext_iff]⟩
  obtain ⟨e⟩ : Nonempty (v.ring.ValueGroup ≃*o ℤᵐ⁰) := by
    rw [← LinearOrderedCommGroupWithZero.wellFoundedOn_setOfPred_le_lt_iff_nonempty_discrete_of_ne_zero
      one_ne_zero]
    refine Set.isWF_iff_no_descending_seq.2 fun γ hγ h => ?_
    refine Set.infinite_of_injective_forall_mem (hγ.injective.comp Nat.succ_injective)
      (fun n => ?_) (hfin (z (γ 0)) ?_) <;> rw [hz]
    exacts [⟨h _, hγ n.succ_pos⟩, (h 1).trans_lt (hγ one_pos)]
  refine ⟨w.map (.ofClass e) e.strictMono.monotone, e.surjective.comp v.ring.valuation_surjective, ?_⟩
  exact ((Valuation.isEquiv_iff_valuationSubring _ w).1 fun _ _ => e.strictMono.le_iff_le).trans
    v.ring.valuationSubring_valuation

def valuation : Valuation F ℤᵐ⁰ := v.exists_valuation.choose

def ord (f : F) : ℤ := -log (v.valuation f)

theorem valuation_surjective : Function.Surjective v.valuation := v.exists_valuation.choose_spec.1

theorem valuation_le_one_iff {f : F} : v.valuation f ≤ 1 ↔ f ∈ v.ring :=
  SetLike.ext_iff.1 v.exists_valuation.choose_spec.2 f

instance isTrivialOn : v.valuation.IsTrivialOn k :=
  .of_le_one _ fun c => v.valuation_le_one_iff.2 (v.algebraMap_mem c)

theorem valuation_eq_exp {f : F} (hf : f ≠ 0) : v.valuation f = exp (-v.ord f) := by
  rw [ord, neg_neg, exp_log (by simpa)]

theorem ord_zero : v.ord 0 = 0 := by simp [ord]

theorem ne_zero_of_ord_ne_zero {f : F} (hf : v.ord f ≠ 0) : f ≠ 0 := fun h => hf (h ▸ v.ord_zero)

theorem ord_nonneg_iff {f : F} : 0 ≤ v.ord f ↔ f ∈ v.ring := by
  obtain rfl | hf := eq_or_ne f 0
  · simp [ord_zero]
  · rw [← valuation_le_one_iff, v.valuation_eq_exp hf, ← exp_zero, exp_le_exp, neg_nonpos]

theorem one_lt_valuation_iff {f : F} : 1 < v.valuation f ↔ v.ord f < 0 := by
  rw [← not_le, ← not_le, ord_nonneg_iff, valuation_le_one_iff]

theorem ord_mul {f h : F} (hf : f ≠ 0) (hh : h ≠ 0) : v.ord (f * h) = v.ord f + v.ord h := by
  simp [ord, hf, hh, add_comm]

@[simp] theorem ord_inv (f : F) : v.ord f⁻¹ = -v.ord f := by simp [ord]

@[simp] theorem ord_pow (f : F) (n : ℕ) : v.ord (f ^ n) = n * v.ord f := by simp [ord]

theorem ord_zpow (f : F) (n : ℤ) : v.ord (f ^ n) = n * v.ord f := by simp [ord]

@[simp] theorem ord_algebraMap (c : k) : v.ord (algebraMap k F c) = 0 := by
  by_cases hc : c = 0 <;> simp [ord, hc, Valuation.IsTrivialOn.eq_one]

theorem exists_ord_eq_one : ∃ t : F, v.ord t = 1 :=
  (v.valuation_surjective (exp (-1))).imp fun t ht => by rw [ord, ht, log_exp, neg_neg]

theorem transcendental_of_ord_ne_zero {f : F} (hf : v.ord f ≠ 0) : Transcendental k f :=
  v.valuation.transcendental_of_ne_one k f (v.ne_zero_of_ord_ne_zero hf) fun h => by
    simp [ord, h] at hf

variable {v} in
theorem eq_of_ring_le {w : Place k F} (h : v.ring ≤ w.ring) : v = w := by
  refine Place.ext (h.antisymm fun y hy => by_contra fun hv => w.ne_top (top_unique fun x _ => ?_))
  rw [← valuation_le_one_iff, not_le] at hv
  obtain ⟨n, hn⟩ := MulArchimedean.arch (v.valuation x) hv
  have : x / y ^ n ∈ v.ring := v.valuation_le_one_iff.1 (by simpa using div_le_one_of_le₀ hn zero_le)
  simpa [show y ≠ 0 by simpa using hv.ne_zero] using mul_mem (h this) (pow_mem hy n)

theorem exists_zero_and_poles (s : Finset (Place k F)) (hs : v ∉ s) :
    ∃ u : F, v.valuation u < 1 ∧ ∀ w ∈ s, 1 < w.valuation u := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert w s _ ih =>
    rw [Finset.mem_insert, not_or] at hs
    obtain ⟨y, hy, hys⟩ := ih hs.2
    obtain ⟨z, hz, hzw⟩ : ∃ z, v.valuation z < 1 ∧ 1 < w.valuation z := by
      obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 (mt eq_of_ring_le hs.1)
      obtain ⟨b, hb, hb'⟩ := SetLike.not_le_iff_exists.1 (mt eq_of_ring_le (Ne.symm hs.1))
      have h₀ : b ≠ 0 := by rintro rfl; exact hb' (zero_mem _)
      simp only [← valuation_le_one_iff, not_le] at ha ha' hb hb'
      use a / b
      rw [map_div₀, map_div₀, div_lt_one₀ (v.valuation.pos_iff.2 h₀),
        one_lt_div₀ (w.valuation.pos_iff.2 h₀)]
      exact ⟨ha.trans_lt hb', hb.trans_lt ha'⟩
    have : ∀ u ∈ insert w s, ∀ᶠ n : ℕ in .atTop, 1 < u.valuation (y + z ^ n) := fun u hu => by
      obtain h | h := lt_or_ge 1 (u.valuation z)
      · filter_upwards [eventually_lt_pow h 1, eventually_lt_pow h (u.valuation y)] with n h₁ h₂
        rwa [Valuation.map_add_eq_of_lt_right _ (by simpa), map_pow]
      · have := hys u (by grind)
        filter_upwards with n
        rwa [Valuation.map_add_eq_of_lt_left _ (by simpa using (pow_le_one' h n).trans_lt this)]
    obtain ⟨n, hn, h⟩ := ((Filter.eventually_ne_atTop 0).and ((Finset.eventually_all _).2 this)).exists
    exact ⟨_, v.valuation.map_add_lt hy (by simpa using pow_lt_one₀ zero_le hz hn), h⟩

private theorem eventually_valuation_div_lt {u : F} (hu : 1 < v.valuation u) (b : F) (m : ℤ) :
    ∀ᶠ n : ℕ in .atTop, v.valuation (b / (1 + u ^ n)) < exp m := by
  filter_upwards [eventually_lt_pow hu 1, eventually_lt_pow hu (v.valuation b / exp m)] with n h₁ h₂
  rwa [map_div₀, Valuation.map_add_eq_of_lt_right _ (by simpa), map_pow,
    div_lt_comm₀ (zero_lt_one.trans h₁) exp_pos]

private theorem eventually_valuation_div_sub_lt {u : F} (hu : v.valuation u < 1) (b : F) (m : ℤ) :
    ∀ᶠ n : ℕ in .atTop, v.valuation (b / (1 + u ^ n) - b) < exp m := by
  obtain rfl | h₀ := eq_or_ne u 0
  · exact (Filter.eventually_ne_atTop 0).mono fun n hn => by simp [hn]
  filter_upwards [v.eventually_valuation_div_lt ((v.valuation.val_lt_one_iff h₀).1 hu) (-b) m,
    Filter.eventually_ne_atTop 0] with n h hn
  have : 1 + u ^ n ≠ 0 := v.valuation.ne_zero_iff.1 <| ne_zero_of_eq_one <|
    v.valuation.map_one_add_of_lt (by simpa using pow_lt_one₀ zero_le hu hn)
  have := pow_ne_zero n h₀
  convert h using 2
  rw [inv_pow]
  grind

theorem exists_approximation (s : Finset (Place k F)) (a : Place k F → F) (n : Place k F → ℤ) :
    ∃ f : F, ∀ v ∈ s, v.valuation (f - a v) = exp (n v) := by
  classical
  choose t ht using fun v : Place k F => v.valuation_surjective (exp (n v))
  have (v : Place k F) : ∃ f, ∀ w ∈ s, w.valuation (f - if w = v then a v + t v else 0) < exp (n w) := by
    obtain ⟨u, hu, h⟩ := v.exists_zero_and_poles _ (s.notMem_erase v)
    refine (Filter.Eventually.exists (f := .atTop) (s.eventually_all.2 fun w hw => ?_)).elim
      fun (m : ℕ) hm => ⟨(a v + t v) / (1 + u ^ m), hm⟩
    split_ifs with hv
    · exact w.eventually_valuation_div_sub_lt (hv ▸ hu) _ _
    · simpa only [sub_zero] using w.eventually_valuation_div_lt (h w (by simp [*])) _ _
  choose f hf using this
  refine ⟨∑ v ∈ s, f v, fun w hw => ?_⟩
  have := w.valuation.map_sum_lt (s := s) exp_ne_zero fun v _ => hf v w hw
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq_of_mem _ _ _ hw, ← sub_sub, ← ht] at this
  rw [w.valuation.map_eq_of_sub_lt this, ht]

theorem exists_forall_ord_eq (s : Finset (Place k F)) (n : Place k F → ℤ) :
    ∃ f : F, ∀ v ∈ s, v.ord f = n v :=
  (exists_approximation s 0 (-n)).imp fun f hf v hv => by simp_all [ord]

instance instInfinite : Infinite (Place k F) := .of_not_fintype fun _ => by
  obtain ⟨f, hf⟩ := exists_forall_ord_eq (k := k) (F := F) .univ 1
  obtain ⟨x, hx, -⟩ := ‹IsFunctionField k F›
  obtain ⟨v, -⟩ := exists_notMem hx
  obtain ⟨w, hw⟩ := exists_notMem (v.transcendental_of_ord_ne_zero (f := f) (by simp [hf]))
  simp [← ord_nonneg_iff, hf] at hw

theorem sum_neg_ord_le_finrank (K : Type*) [Field K] [Algebra K F] [FiniteDimensional K F] {x : F}
    {s : Finset (Place k F)} (hs : ∀ v ∈ s, v.ord x < 0)
    (hK : ∀ a : K, a ≠ 0 → ∃ d : ℤ, ∀ v ∈ s, v.valuation (algebraMap K F a) = v.valuation x ^ d) :
    ∑ v ∈ s, -v.ord x ≤ Module.finrank K F := by
  classical
  choose z hz using fun (v : Place k F) (n : ℤ) =>
    exists_approximation s 0 fun w => if w = v then n else -1
  simp only [Pi.zero_apply, sub_zero] at hz
  have hx (v) (hv : v ∈ s) := v.valuation_eq_exp (v.ne_zero_of_ord_ne_zero (hs v hv).ne)
  have : LinearIndependent K fun i : Σ v : s, Fin (-v.1.ord x).toNat => z i.1 i.2 := by
    refine linearIndependent_of_valuations (fun i => i.1.1.valuation) _ x
      (fun a ha => (hK a ha).imp fun d hd i => hd _ i.1.2)
      (by simp [hz, ← exp_zero]) ?_ ?_ <;>
    rintro ⟨⟨v, hv⟩, m, hm⟩ ⟨⟨w, hw⟩, n, hn⟩ <;> simp only [hz, hx, hv, hw, exp_lt_exp, exp_le_exp] <;>
    grind
  refine le_trans ?_ (Nat.cast_le.2 this.fintype_card_le_finrank)
  rw [Fintype.card_sigma, Nat.cast_sum, ← s.sum_coe_sort]
  exact Finset.sum_le_sum fun _ _ => by simp

theorem sum_neg_ord_le_finrank_adjoin {x : F} {s : Finset (Place k F)} (hs : ∀ v ∈ s, v.ord x < 0) :
    ∑ v ∈ s, -v.ord x ≤ Module.finrank k⟮x⟯ F := by
  obtain rfl | ⟨v, hv⟩ := s.eq_empty_or_nonempty
  · simp
  have := IsFunctionField.finiteDimensional_adjoin (v.transcendental_of_ord_ne_zero (hs v hv).ne)
  exact sum_neg_ord_le_finrank k⟮x⟯ hs fun a ha => (exists_valuation_eq_zpow ℤᵐ⁰ ha).imp
    fun d hd v hv => hd v.valuation (v.one_lt_valuation_iff.2 (hs v hv))

variable (k) in
theorem finite_ord_ne_zero (f : F) : {v : Place k F | v.ord f ≠ 0}.Finite := by
  have (x : F) : {v : Place k F | v.ord x < 0}.Finite := Set.not_infinite.1 fun h => by
    obtain ⟨s, hs, hc⟩ := h.exists_subset_card_eq (Module.finrank k⟮x⟯ F + 1)
    have := (s.card_nsmul_le_sum _ 1 fun v hv => Int.neg_pos_of_neg (hs hv)).trans
      (sum_neg_ord_le_finrank_adjoin hs)
    simp [hc] at this
  exact ((this f).union (this f⁻¹)).subset fun v hv => by simpa using hv

theorem existsUnique_value [IsAlgClosed k] {f : F} (hf : f ∈ v.ring) :
    ∃! c : k, v.valuation (f - algebraMap k F c) < 1 := by
  refine existsUnique_of_exists_of_unique ?_ fun c d hc hd => by_contra fun h => ?_
  · by_contra! h
    replace h (c) := (v.valuation_le_one_iff.2 (sub_mem hf (v.algebraMap_mem c))).antisymm (h c)
    have hp (p : Polynomial k) (hp : p ≠ 0) : v.valuation (p.aeval f) = 1 := by
      rw [(IsAlgClosed.splits p).eq_prod_roots]
      simp [map_multiset_prod, h, Valuation.IsTrivialOn.eq_one, hp]
    have := IsFunctionField.finiteDimensional_adjoin (k := k) (x := f)
      fun ⟨p, h₀, h⟩ => by simpa [h] using hp p h₀
    obtain ⟨a, ha⟩ := v.exists_algebraMap_notMem k⟮f⟯
    obtain ⟨p, q, h⟩ := (mem_adjoin_simple_iff k _).1 a.2
    by_cases p = 0 <;> by_cases q = 0 <;> simp_all [← valuation_le_one_iff]
  · refine (v.valuation.map_sub_lt hd hc).ne ?_
    rw [sub_sub_sub_cancel_left, ← map_sub, Valuation.IsTrivialOn.eq_one _ (sub_ne_zero.2 h)]

open Classical in
def eval [IsAlgClosed k] (f : F) : k := if h : f ∈ v.ring then (v.existsUnique_value h).choose else 0

theorem eval_eq_iff [IsAlgClosed k] {f : F} (hf : f ∈ v.ring) {c : k} :
    v.eval f = c ↔ v.valuation (f - algebraMap k F c) < 1 := by
  simp only [eval, hf, dite_true, (v.existsUnique_value hf).choose_eq_iff]

variable {E : Type*} [Field E] [Algebra k E] [IsFunctionField k E]

def comap (φ : F →ₐ[k] E) (w : Place k E) : Place k F where
  ring := w.ring.comap (φ : F →+* E)
  ne_top h := by
    algebraize [φ.toRingHom]
    have := IsFunctionField.finiteDimensional k F E
    obtain ⟨a, ha⟩ := w.exists_algebraMap_notMem F
    exact ha (h.ge (ValuationSubring.mem_top a))
  algebraMap_mem c := by simpa using w.algebraMap_mem c

theorem comap_surjective (φ : F →ₐ[k] E) : Function.Surjective (comap φ) := fun v => by
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing ((φ : F →+* E).comp v.ring.subtype)
  refine ⟨⟨A, ?_, fun c => by simpa using hA ⟨_, v.algebraMap_mem c⟩⟩,
    (eq_of_ring_le fun x hx => hA ⟨x, hx⟩).symm⟩
  rintro rfl
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have h₀ := v.ne_zero_of_ord_ne_zero (f := t) (by omega)
  have := hl.1 ⟨t, v.ord_nonneg_iff.1 (by omega)⟩
    (.of_mul_eq_one ⟨(φ t)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (by simpa))))
  have := v.ord_nonneg_iff.2 (Submonoid.inv_mem_of_isUnit this)
  simp [ht] at this

theorem ord_comap_nonneg_iff (φ : F →ₐ[k] E) (w : Place k E) (f : F) :
    0 ≤ (w.comap φ).ord f ↔ 0 ≤ w.ord (φ f) := by
  rw [ord_nonneg_iff, ord_nonneg_iff]
  rfl

theorem ord_comap_pos_iff (φ : F →ₐ[k] E) (w : Place k E) (f : F) :
    0 < (w.comap φ).ord f ↔ 0 < w.ord (φ f) := by
  simpa using (w.ord_comap_nonneg_iff φ f⁻¹).not

theorem finite_fibre (φ : F →ₐ[k] E) : (comap φ ⁻¹' {v}).Finite := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  exact (finite_ord_ne_zero k (φ t)).subset fun w hw =>
    ((w.ord_comap_pos_iff φ t).1 (by simp_all)).ne'

def ramificationIndex (φ : F →ₐ[k] E) (w : Place k E) : ℕ :=
  (w.ord (φ (w.comap φ).exists_ord_eq_one.choose)).toNat

theorem ramificationIndex_pos (φ : F →ₐ[k] E) (w : Place k E) : 0 < w.ramificationIndex φ := by
  simp [ramificationIndex, ← ord_comap_pos_iff, (w.comap φ).exists_ord_eq_one.choose_spec]

theorem ord_map (φ : F →ₐ[k] E) (w : Place k E) (f : F) :
    w.ord (φ f) = w.ramificationIndex φ * (w.comap φ).ord f := by
  obtain rfl | hf := eq_or_ne f 0
  · simp [ord_zero]
  obtain ⟨t, ht, he⟩ : ∃ t, (w.comap φ).ord t = 1 ∧ w.ord (φ t) = w.ramificationIndex φ :=
    ⟨_, (w.comap φ).exists_ord_eq_one.choose_spec,
      (Int.toNat_of_nonneg (Int.lt_toNat.1 (w.ramificationIndex_pos φ)).le).symm⟩
  have h₀ := zpow_ne_zero (-(w.comap φ).ord f) (ne_zero_of_ord_ne_zero _ (ne_zero_of_eq_one ht))
  have h₁ := w.ord_comap_nonneg_iff φ (f * t ^ (-(w.comap φ).ord f))
  have h₂ := w.ord_comap_pos_iff φ (f * t ^ (-(w.comap φ).ord f))
  rw [map_mul, ord_mul _ hf h₀, ord_mul _ ((map_ne_zero φ).2 hf) ((map_ne_zero φ).2 h₀), map_zpow₀,
    ord_zpow, ord_zpow, ht, he] at h₁ h₂
  linarith [h₁.1 (by simp), not_lt.1 (mt h₂.2 (by simp))]

theorem ramificationIndex_eq_one_of_surjective {φ : F →ₐ[k] E} (hφ : Function.Surjective φ)
    (w : Place k E) : w.ramificationIndex φ = 1 := by
  obtain ⟨t, ht⟩ := hφ.exists.1 w.exists_ord_eq_one
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) (w.ord_map φ t ▸ ht)

open scoped Pointwise
variable {G : Type*} [Group G] [MulSemiringAction G F] [SMulCommClass G k F]

instance mulAction : MulAction G (Place k F) where
  smul γ v := v.comap (MulSemiringAction.toAlgHom k F γ⁻¹)
  one_smul v := by ext f; exact iff_of_eq (congrArg (· ∈ v.ring) (by simp))
  mul_smul γ δ v := by ext f; exact iff_of_eq (congrArg (· ∈ v.ring) (by simp [mul_smul]))

theorem ring_smul (γ : G) : (γ • v).ring = γ • v.ring :=
  SetLike.ext fun _ => ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.symm

theorem smul_ord (γ : G) (f : F) : (γ • v).ord f = v.ord (γ⁻¹ • f) := by
  have := v.ord_map (MulSemiringAction.toAlgHom k F γ⁻¹) f
  rw [ramificationIndex_eq_one_of_surjective (MulAction.surjective γ⁻¹), Nat.cast_one, one_mul] at this
  exact this.symm

end Place
end MainClauses.AnabelianReciprocity.Forms.Rigidity
