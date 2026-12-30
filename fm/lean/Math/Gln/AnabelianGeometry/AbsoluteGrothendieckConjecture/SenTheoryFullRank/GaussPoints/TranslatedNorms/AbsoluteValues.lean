import Mathlib

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

noncomputable section

open Filter Topology

section Frac

variable {R : Type*} [CommRing R] [IsDomain R]

def fractionRingExtendFun (f : R → ℝ) (x : FractionRing R) : ℝ :=
  f (IsLocalization.sec (nonZeroDivisors R) x).1 /
    f ((IsLocalization.sec (nonZeroDivisors R) x).2 : R)

variable {f : R → ℝ} (f0 : ∀ a, 0 ≤ f a) (fz : ∀ a, f a = 0 ↔ a = 0)
  (fm : ∀ a b, f (a * b) = f a * f b) (fa : ∀ a b, f (a + b) ≤ max (f a) (f b))
include f0 fz fm

theorem frac_pos {b : R} (hb : b ≠ 0) : 0 < f b :=
  lt_of_le_of_ne (f0 b) (fun h => hb ((fz b).1 h.symm))

theorem fractionRingExtendFun_eq (x : FractionRing R) (a b : R) (hb : b ≠ 0)
    (h : x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a) :
    fractionRingExtendFun f x = f a / f b := by
  have hs := IsLocalization.sec_spec (nonZeroDivisors R) x
  set a0 := (IsLocalization.sec (nonZeroDivisors R) x).1
  set b0 : R := ((IsLocalization.sec (nonZeroDivisors R) x).2 : R)
  have hb0 : b0 ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have key : a0 * b = a * b0 := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_mul, ← hs, ← h]
    ring
  have hfk := congrArg f key
  rw [fm, fm] at hfk
  unfold fractionRingExtendFun
  have p1 := frac_pos f0 fz fm hb
  have p2 := frac_pos f0 fz fm hb0
  rw [div_eq_div_iff p2.ne' p1.ne']
  linarith

theorem fractionRingExtendFun_alg (a : R) : fractionRingExtendFun f (algebraMap R (FractionRing R) a) = f a := by
  have h1 : f 1 = 1 := by
    have h := fm 1 1
    rw [one_mul] at h
    have hp := frac_pos f0 fz fm (one_ne_zero (α := R))
    field_simp at h
    nlinarith
  rw [fractionRingExtendFun_eq f0 fz fm _ a 1 one_ne_zero (by rw [map_one, mul_one]), h1, div_one]

theorem fractionRingExtendFun_mul (x y : FractionRing R) :
    fractionRingExtendFun f (x * y) = fractionRingExtendFun f x * fractionRingExtendFun f y := by
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨⟨c, e⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors R) y
  have hb : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have he : (e : R) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  simp only at hx hy
  rw [fractionRingExtendFun_eq f0 fz fm x a b hb hx, fractionRingExtendFun_eq f0 fz fm y c e he hy,
    fractionRingExtendFun_eq f0 fz fm (x * y) (a * c) (b * e) (mul_ne_zero hb he)
      (by rw [map_mul, map_mul, ← hx, ← hy]; ring), fm, fm]
  ring

include fa in
theorem fractionRingExtendFun_add (x y : FractionRing R) :
    fractionRingExtendFun f (x + y) ≤ max (fractionRingExtendFun f x) (fractionRingExtendFun f y) := by
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨⟨c, e⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors R) y
  have hb : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have he : (e : R) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  simp only at hx hy
  rw [fractionRingExtendFun_eq f0 fz fm x a b hb hx, fractionRingExtendFun_eq f0 fz fm y c e he hy,
    fractionRingExtendFun_eq f0 fz fm (x + y) (a * e + c * b) (b * e) (mul_ne_zero hb he)
      (by rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]; ring), fm]
  have pb := frac_pos f0 fz fm hb
  have pe := frac_pos f0 fz fm he
  have hpe : 0 < f b * f e := mul_pos pb pe
  rw [div_le_iff₀ hpe]
  refine (fa _ _).trans ?_
  rw [fm, fm, max_mul_of_nonneg _ _ hpe.le]
  refine max_le_max ?_ ?_
  · rw [div_mul_eq_mul_div, le_div_iff₀ pb]; nlinarith [f0 a]
  · rw [div_mul_eq_mul_div, le_div_iff₀ pe]; nlinarith [f0 c]

theorem fractionRingExtendFun_nonneg (x : FractionRing R) : 0 ≤ fractionRingExtendFun f x :=
  div_nonneg (f0 _) (f0 _)

theorem fractionRingExtendFun_eq_zero (x : FractionRing R) : fractionRingExtendFun f x = 0 ↔ x = 0 := by
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hb : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  simp only at hx
  rw [fractionRingExtendFun_eq f0 fz fm x a b hb hx, div_eq_zero_iff, fz, fz]
  simp only [hb, or_false]
  constructor
  · rintro rfl
    have hb' : algebraMap R (FractionRing R) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hb
    rw [map_zero] at hx
    exact (mul_eq_zero.1 hx).resolve_right hb'
  · rintro rfl
    rw [zero_mul] at hx
    exact (IsFractionRing.injective R (FractionRing R)) (by rw [← hx, map_zero])

include fa in
def fractionRingAbsoluteValue : AbsoluteValue (FractionRing R) ℝ where
  toFun := fractionRingExtendFun f
  map_mul' := fractionRingExtendFun_mul f0 fz fm
  nonneg' := fractionRingExtendFun_nonneg f0 fz fm
  eq_zero' := fractionRingExtendFun_eq_zero f0 fz fm
  add_le' x y := (fractionRingExtendFun_add f0 fz fm fa x y).trans
    (max_le_add_of_nonneg (fractionRingExtendFun_nonneg f0 fz fm x) (fractionRingExtendFun_nonneg f0 fz fm y))

include fa in
theorem fractionRingAbsoluteValue_apply₂ (x : FractionRing R) :
    fractionRingAbsoluteValue f0 fz fm fa x = fractionRingExtendFun f x := rfl

include fa in
theorem fractionRingAbsoluteValue_alg (a : R) :
    fractionRingAbsoluteValue f0 fz fm fa (algebraMap R (FractionRing R) a) = f a :=
  fractionRingExtendFun_alg f0 fz fm a

include fa in
theorem fractionRingAbsoluteValue_nonarch (x y : FractionRing R) :
    fractionRingAbsoluteValue f0 fz fm fa (x + y) ≤
      max (fractionRingAbsoluteValue f0 fz fm fa x) (fractionRingAbsoluteValue f0 fz fm fa y) :=
  fractionRingExtendFun_add f0 fz fm fa x y

end Frac

section Count

variable {E : Type*} [Field E]

def isUltrametricAbsoluteValue (w : AbsoluteValue E ℝ) : Prop := ∀ x y, w (x + y) ≤ max (w x) (w y)

theorem isUltrametricAbsoluteValue_eq {w : AbsoluteValue E ℝ} (hw : isUltrametricAbsoluteValue w) {a b : E} (h : w a < w b) :
    w (a + b) = w b := by
  apply le_antisymm
  · exact (hw a b).trans (max_le h.le le_rfl)
  · have h1 := hw (a + b) (-a)
    rw [add_neg_cancel_comm, AbsoluteValue.map_neg] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 h)

theorem isUltrametricAbsoluteValue_sum_lt {w : AbsoluteValue E ℝ} (hw : isUltrametricAbsoluteValue w) {ι : Type*} (s : Finset ι)
    (x : ι → E) {M : ℝ} (hM : 0 < M) (h : ∀ i ∈ s, w (x i) < M) : w (∑ i ∈ s, x i) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_of_le_of_lt (hw _ _) (max_lt (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable (F : Subfield E) {m : ℕ} (w : Fin m → AbsoluteValue E ℝ)

structure agreeingAbsoluteValuesHyp : Prop where
  na : ∀ i, isUltrametricAbsoluteValue (w i)
  agree : ∀ i j, ∀ c ∈ F, w i c = w j c
  dense : ∀ i, ∀ a b : ℝ, 0 < a → a < b → ∃ c ∈ F, a < w i c ∧ w i c < b

variable {F w}

theorem exists_lt_one_and_one_lt_of_absValue_ne (h : agreeingAbsoluteValuesHyp F w) {i j : Fin m} (hij : w i ≠ w j) :
    ∃ z, w i z < 1 ∧ 1 < w j z := by
  have : ∃ x, w i x ≠ w j x := by
    by_contra hc
    push Not at hc
    exact hij (AbsoluteValue.ext hc)
  obtain ⟨x, hx⟩ := this
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have pi := (w i).pos hx0
  have pj := (w j).pos hx0
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨c, hcF, hc1, hc2⟩ := h.dense i _ _ pi hlt
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc1; linarith
    have pc := (w i).pos hc0
    refine ⟨x / c, ?_, ?_⟩
    · rw [map_div₀, div_lt_one pc]; exact hc1
    · rw [map_div₀, ← h.agree i j c hcF, one_lt_div pc]; exact hc2
  · obtain ⟨c, hcF, hc1, hc2⟩ := h.dense i _ _ pj hgt
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc1; linarith
    have pc := (w i).pos hc0
    refine ⟨c / x, ?_, ?_⟩
    · rw [map_div₀, div_lt_one pi]; exact hc2
    · rw [map_div₀, ← h.agree i j c hcF, one_lt_div pj]; exact hc1

theorem exists_mul_pow_lt_one₂ {ι : Type*} (J : Finset ι) (a b : ι → ℝ) (hb0 : ∀ j ∈ J, 0 ≤ b j)
    (hb : ∀ j ∈ J, b j < 1) : ∃ r : ℕ, ∀ j ∈ J, a j * b j ^ r < 1 := by
  have hev : ∀ j ∈ J, ∀ᶠ r : ℕ in atTop, a j * b j ^ r < 1 := by
    intro j hj
    have ht : Tendsto (fun r : ℕ => a j * b j ^ r) atTop (𝓝 (a j * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hb0 j hj) (hb j hj)).const_mul _
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds one_pos)
  obtain ⟨r, hr⟩ := ((Filter.eventually_all_finset J).2 hev).exists
  exact ⟨r, hr⟩

theorem exists_one_lt_and_forall_lt_one (h : agreeingAbsoluteValuesHyp F w) (hinj : Function.Injective w) (i : Fin m)
    (J : Finset (Fin m)) (hJ : i ∉ J) : ∃ z, 1 < w i z ∧ ∀ j ∈ J, w j z < 1 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨c, -, hc1, -⟩ := h.dense i 1 2 one_pos one_lt_two
    exact ⟨c, hc1, by simp⟩
  | insert k J hk ih =>
    have hiJ : i ∉ J := fun hh => hJ (Finset.mem_insert_of_mem hh)
    have hik : i ≠ k := fun hh => hJ (hh ▸ Finset.mem_insert_self i J)
    obtain ⟨y, hyi, hyJ⟩ := ih hiJ
    obtain ⟨x, hxk, hxi⟩ := exists_lt_one_and_one_lt_of_absValue_ne h (i := k) (j := i) (fun hh => hik (hinj hh).symm)
    have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hyi; linarith
    rcases le_or_gt (w k y) 1 with hky | hky
    · obtain ⟨r, hr⟩ := exists_mul_pow_lt_one₂ J (fun j => w j x) (fun j => w j y)
        (fun j _ => (w j).nonneg y) hyJ
      refine ⟨x * y ^ r, ?_, ?_⟩
      · rw [map_mul, map_pow]
        exact lt_of_lt_of_le hxi (le_mul_of_one_le_right ((w i).nonneg x)
          (one_le_pow₀ hyi.le))
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_mul, map_pow]
          exact lt_of_le_of_lt (mul_le_of_le_one_right ((w j).nonneg x)
            (pow_le_one₀ ((w j).nonneg y) hky)) hxk
        · rw [map_mul, map_pow]; exact hr j hj
    · obtain ⟨r, hr⟩ := exists_mul_pow_lt_one₂ J (fun j => w j x) (fun j => w j y)
        (fun j _ => (w j).nonneg y) hyJ
      obtain ⟨r', hr'⟩ : ∃ r' : ℕ, 0 < r' ∧ ∀ j ∈ J, w j x * w j y ^ r' < 1 := by
        refine ⟨r + 1, Nat.succ_pos r, fun j hj => ?_⟩
        calc w j x * w j y ^ (r + 1) = w j x * w j y ^ r * w j y := by ring
          _ ≤ w j x * w j y ^ r * 1 :=
            mul_le_mul_of_nonneg_left (hyJ j hj).le (mul_nonneg ((w j).nonneg x)
              (pow_nonneg ((w j).nonneg y) _))
          _ < 1 := by rw [mul_one]; exact hr j hj
      obtain ⟨hr'0, hr'J⟩ := hr'
      have hq : ∀ l, 1 < w l y → w l (y ^ r' / (1 + y ^ r')) = 1 := by
        intro l hl
        have h1 : w l 1 < w l (y ^ r') := by
          rw [map_one, map_pow]; exact one_lt_pow₀ hl hr'0.ne'
        have h2 := isUltrametricAbsoluteValue_eq (h.na l) h1
        rw [map_div₀, h2, div_self ((w l).pos (pow_ne_zero r' hy0)).ne']
      have hs : ∀ l, w l y < 1 → w l (y ^ r' / (1 + y ^ r')) = w l y ^ r' := by
        intro l hl
        have h1 : w l (y ^ r') < w l 1 := by
          rw [map_one, map_pow]; exact pow_lt_one₀ ((w l).nonneg y) hl hr'0.ne'
        have h2 := isUltrametricAbsoluteValue_eq (h.na l) h1
        rw [add_comm] at h2
        rw [map_div₀, h2, map_one, div_one, map_pow]
      refine ⟨x * (y ^ r' / (1 + y ^ r')), ?_, ?_⟩
      · rw [map_mul, hq i hyi, mul_one]; exact hxi
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_mul, hq j hky, mul_one]; exact hxk
        · rw [map_mul, hs j (hyJ j hj)]; exact hr'J j hj

theorem exists_eq_one_and_forall_ne_lt_one (h : agreeingAbsoluteValuesHyp F w) (hinj : Function.Injective w) (i : Fin m) :
    ∃ y, w i y = 1 ∧ ∀ j, j ≠ i → w j y < 1 := by
  classical
  obtain ⟨z, hzi, hzJ⟩ := exists_one_lt_and_forall_lt_one h hinj i (Finset.univ.erase i) (Finset.notMem_erase i _)
  have hz0 : z ≠ 0 := by rintro rfl; rw [map_zero] at hzi; linarith
  have hi1 : w i 1 < w i z := by rw [map_one]; exact hzi
  have hzi' := isUltrametricAbsoluteValue_eq (h.na i) hi1
  have h10 : 1 + z ≠ 0 := by
    intro h0; rw [h0, map_zero] at hzi'; linarith
  refine ⟨z / (1 + z), ?_, fun j hj => ?_⟩
  · rw [map_div₀, hzi', div_self ((w i).pos hz0).ne']
  · have hj1 := hzJ j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    have h1 : w j z < w j 1 := by rw [map_one]; exact hj1
    have h2 := isUltrametricAbsoluteValue_eq (h.na j) h1
    rw [add_comm] at h2
    rw [map_div₀, h2, map_one, div_one]
    exact hj1

theorem card_agreeingAbsoluteValues_le_finrank [FiniteDimensional F E] (h : agreeingAbsoluteValuesHyp F w)
    (hinj : Function.Injective w) : m ≤ Module.finrank F E := by
  classical
  choose y hy1 hy2 using exists_eq_one_and_forall_ne_lt_one h hinj
  have hli : LinearIndependent F y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => w i ((g i : F) : E))
      ⟨i0, Finset.mem_univ _⟩
    have hgk : (g k : E) ≠ 0 := by
      intro h0
      have := hk i0 (Finset.mem_univ _)
      rw [h0, map_zero] at this
      have : (g i0 : E) ≠ 0 := fun h1 => hi0 (Subtype.ext h1)
      have := (w i0).pos this
      linarith
    set M := w k (g k : E) with hM
    have hMpos : 0 < M := (w k).pos hgk
    have hterm : ∀ i, w k ((g i : F) : E) ≤ M := by
      intro i
      rw [h.agree k i _ (g i).2]
      refine (hk i (Finset.mem_univ _)).trans ?_
      rw [hM, h.agree k k _ (g k).2]
    have hsplit : ∑ i, g i • y i = (g k : E) * y k + ∑ i ∈ Finset.univ.erase k, (g i : E) * y i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      rfl
    have hrest : w k (∑ i ∈ Finset.univ.erase k, (g i : E) * y i) < M := by
      refine isUltrametricAbsoluteValue_sum_lt (h.na k) _ _ hMpos fun i hi => ?_
      have hik := (Finset.mem_erase.1 hi).1
      rw [map_mul]
      rcases ((w k).nonneg ((g i : F) : E)).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]; exact hMpos
      · calc w k (g i : E) * w k (y i) < w k (g i : E) * 1 :=
            mul_lt_mul_of_pos_left (hy2 i k (Ne.symm hik)) h0
          _ ≤ M := by rw [mul_one]; exact hterm i
    have hmain : w k ((g k : E) * y k) = M := by rw [map_mul, hy1 k, mul_one]
    have htot := isUltrametricAbsoluteValue_eq (h.na k) (hmain ▸ hrest)
    rw [add_comm, ← hsplit, hg, map_zero] at htot
    exact hMpos.ne' (htot.trans hmain).symm
  have := hli.fintype_card_le_finrank
  simpa using this

end Count

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
