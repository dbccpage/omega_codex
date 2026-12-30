import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.HilbertFunctionRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries
open scoped Classical
section
variable {A I J : Type} [CommRing A] [Fintype I]
def hfg (d : I ⊕ J →₀ ℕ) : ℕ := ∑ i, d (.inl i)
theorem leftDegree_add (a b : I ⊕ J →₀ ℕ) : hfg (a + b) = hfg a + hfg b := by
  simp [hfg, Finset.sum_add_distrib]
theorem hfg_zero (d : I ⊕ J →₀ ℕ) : hfg d = 0 ↔ ∀ i, d (.inl i) = 0 := by
  simp [hfg]
theorem leftDegree_single (i : I) : hfg (Finsupp.single (.inl i) 1 : I ⊕ J →₀ ℕ) = 1 := by
  simp [hfg, Finsupp.single_apply]
variable (A J) in
def hfV (T : Finset I) (n : ℕ) : Ideal (MvPowerSeries (I ⊕ J) A) where
  carrier := {f | ∀ d, (∀ i ∈ T, d (.inl i) = 0) → hfg d < n → coeff d f = 0}
  add_mem' ha hb d h1 h2 := by rw [map_add, ha d h1 h2, hb d h1 h2, add_zero]
  zero_mem' d _ _ := map_zero _
  smul_mem' c f hf d h1 h2 := by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    subst e
    rw [leftDegree_add] at h2
    rw [hf q.2 (fun i hi => by have := h1 i hi; rw [Finsupp.add_apply] at this; omega) (by omega), mul_zero]
variable (A I J) in
def hfB : Subring (MvPowerSeries (I ⊕ J) A) where
  carrier := {f | ∀ d, hfg d ≠ 0 → coeff d f = 0}
  add_mem' ha hb d h := by rw [map_add, ha d h, hb d h, add_zero]
  zero_mem' d _ := map_zero _
  neg_mem' ha d h := by rw [map_neg, ha d h, neg_zero]
  one_mem' d h := by
    rw [coeff_one, if_neg]; rintro rfl; exact h (by simp [hfg])
  mul_mem' ha hb d h := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    subst e
    rw [leftDegree_add] at h
    by_cases h1 : hfg q.1 = 0
    · rw [hb q.2 (by omega), mul_zero]
    · rw [ha q.1 h1, zero_mul]
def hfc (P : (I ⊕ J →₀ ℕ) → Prop) (f : MvPowerSeries (I ⊕ J) A) : MvPowerSeries (I ⊕ J) A :=
  fun d => if P d then coeff d f else 0
omit [Fintype I] in
theorem coeff_filter_mvPowerSeries (P : (I ⊕ J →₀ ℕ) → Prop) (f : MvPowerSeries (I ⊕ J) A) (d) :
    coeff d (hfc P f) = if P d then coeff d f else 0 := rfl
omit [Fintype I] in
theorem X_dvd_sub_filter_mvPowerSeries (s : I ⊕ J) (f : MvPowerSeries (I ⊕ J) A) : X s ∣ f - hfc (fun d => d s = 0) f :=
  X_dvd_iff.2 fun d hd => by rw [map_sub, coeff_filter_mvPowerSeries, if_pos hd, sub_self]

theorem variableIdeal_insert_eq_sup_span (T : Finset I) (i : I) (n : ℕ) : hfV A J (insert i T) n = hfV A J T n ⊔ Ideal.span {X (.inl i)} := by
  refine le_antisymm (fun f hf => ?_) (sup_le (fun f hf d h1 h2 => hf d (fun j hj => h1 j (by simp [hj])) h2) ?_)
  · refine Submodule.mem_sup.2 ⟨hfc (fun d => d (.inl i) = 0) f, fun d h1 h2 => ?_, _,
      Ideal.mem_span_singleton.2 (X_dvd_sub_filter_mvPowerSeries _ f), by simp⟩
    rw [coeff_filter_mvPowerSeries]
    split_ifs with h
    · exact hf d (by simpa [h] using h1) h2
    · rfl
  · intro f hf d h1 _
    exact X_dvd_iff.1 (Ideal.mem_span_singleton.1 hf) d (h1 i (by simp))

theorem X_mul_mem_degreeIdeal_succ_iff (T : Finset I) (i : I) (n : ℕ) (r : MvPowerSeries (I ⊕ J) A) (hi : i ∉ T) :
    X (.inl i) * r ∈ hfV A J T (n + 1) ↔ r ∈ hfV A J T n := by
  have c : ∀ d, coeff (Finsupp.single (.inl i) 1 + d) (X (.inl i) * r) = coeff d r := fun d => by
    rw [X_def, coeff_add_monomial_mul, one_mul]
  constructor
  · intro h d h1 h2
    rw [← c]
    refine h _ (fun j hj => ?_) (by rw [leftDegree_add, leftDegree_single]; omega)
    have : i ≠ j := fun e => hi (e ▸ hj)
    simp [h1 j hj, this]
  · intro h d h1 h2
    by_cases h0 : d (.inl i) = 0
    · exact X_dvd_iff.1 (dvd_mul_right _ _) d h0
    · obtain ⟨d, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))
      rw [leftDegree_add, leftDegree_single] at h2
      rw [c]
      exact h d (fun j hj => by have := h1 j hj; rw [Finsupp.add_apply] at this; omega) (by omega)

theorem variableIdeal_empty_eq_span_pow (n : ℕ) : hfV A J (∅ : Finset I) n = Ideal.span (Set.range fun i : I => X (.inl i)) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, eq_top_iff]
    intro f _ d _ h; omega
  | succ n ih =>
    rw [pow_succ', ← ih]
    refine le_antisymm (fun f hf => ?_) (Ideal.mul_le.2 fun r hr s hs => ?_)
    · have key : ∀ (S : Finset I), ∀ f ∈ hfV A J (∅ : Finset I) (n + 1),
          (∀ d, (∀ i ∈ S, d (.inl i) = 0) → coeff d f = 0) →
          f ∈ Ideal.span (Set.range fun i : I => X (.inl i)) * hfV A J (∅ : Finset I) n := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro f _ h
          have : f = 0 := by ext d; simpa using h d (by simp)
          rw [this]; exact zero_mem _
        | insert i S _ ihS =>
          intro f hf h
          obtain ⟨g, hg⟩ := X_dvd_sub_filter_mvPowerSeries (.inl i) f
          have hc : hfc (fun d => d (.inl i) = 0) f ∈ hfV A J (∅ : Finset I) (n + 1) := fun d h1 h2 => by
            rw [coeff_filter_mvPowerSeries, hf d h1 h2, ite_self]
          have h1 := ihS _ hc fun d hd => by
            rw [coeff_filter_mvPowerSeries]
            split_ifs with h0
            · exact h d (by simpa [h0] using hd)
            · rfl
          have h2 := (X_mul_mem_degreeIdeal_succ_iff ∅ i n g (by simp)).1 (hg ▸ sub_mem hf hc)
          rw [sub_eq_iff_eq_add.1 hg]
          exact add_mem (Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) h2) h1
      exact key Finset.univ f hf fun d hd => hf d (by simp)
        (by rw [(hfg_zero d).2 fun i => hd i (by simp)]; omega)
    · induction hr using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact (X_mul_mem_degreeIdeal_succ_iff ∅ i n s (by simp)).2 hs
      | zero => simp
      | add a b _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
      | smul a b _ h1 => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ h1

theorem variableIdeal_univ_succ_eq_empty_one (n : ℕ) : hfV A J (Finset.univ : Finset I) (n + 1) = hfV A J (∅ : Finset I) 1 := by
  ext f
  constructor
  · intro h d _ h2
    exact h d (fun i _ => (hfg_zero d).1 (by omega) i) (by omega)
  · intro h d h1 _
    exact h d (by simp) (by rw [(hfg_zero d).2 fun i => h1 i (by simp)]; omega)
end

theorem hf_holds : RankEqHilbertFunctionDifference := by
  intro A I J R M _ _ _ _ _ _ e _ _ _ d p hp h
  have := Fintype.ofFinite I
  have : IsDomain (MvPowerSeries (I ⊕ J) A) := NoZeroDivisors.to_isDomain _
  have : IsDomain R := e.symm.toMulEquiv.isDomain _
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ e
  have v0 : ∀ n, (hfV A J (∅ : Finset I) n).map e = p ^ n := fun n => by
    rw [variableIdeal_empty_eq_span_pow, Ideal.map_pow, Ideal.map_span, ← Set.range_comp, hp]; rfl
  have pm : ∀ f, e f ∈ p ↔ f ∈ hfV A J (∅ : Finset I) 1 := fun f => by
    rw [← pow_one p, ← v0, Ideal.apply_mem_of_equiv_iff]
  have hB : Function.Bijective fun b : (hfB A I J).map (e : _ →+* R) => Ideal.Quotient.mk p b := by
    constructor
    · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ hab
      have h1 : e (a - b) ∈ p := by rw [map_sub]; exact Ideal.Quotient.eq.1 hab
      have h2 := (hfB A I J).sub_mem ha hb
      have : a - b = 0 := by
        ext d
        by_cases h0 : hfg d = 0
        · exact (pm _).1 h1 d (by simp) (by omega)
        · exact h2 d h0
      simp only [sub_eq_zero.1 this]
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨f, rfl⟩ := e.surjective y
      refine ⟨⟨e (hfc (fun d => hfg d = 0) f), _, fun d hd => ?_, rfl⟩, Ideal.Quotient.eq.2 ?_⟩
      · rw [coeff_filter_mvPowerSeries, if_neg hd]
      · rw [← map_sub, pm]
        intro d _ h2
        rw [map_sub, coeff_filter_mvPowerSeries, if_pos (by omega), sub_self]
  refine hf_abs hB hp (hfL_one (x := fun i => e (X (.inl i))) hB (fun T n => (hfV A J T n).map e) v0
    (fun n => by rw [variableIdeal_univ_succ_eq_empty_one, v0, pow_one]) (fun T i n => ?_) (fun T i n r hi => ?_)) d h
  · rw [variableIdeal_insert_eq_sup_span, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  · obtain ⟨r, rfl⟩ := e.surjective r
    rw [← map_mul, Ideal.apply_mem_of_equiv_iff, Ideal.apply_mem_of_equiv_iff, X_mul_mem_degreeIdeal_succ_iff T i n r hi]
end ProPGrothendieck.VirtuallySolubleAction
