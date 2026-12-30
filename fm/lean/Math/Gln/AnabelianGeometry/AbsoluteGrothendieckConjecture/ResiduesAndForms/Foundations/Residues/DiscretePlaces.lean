import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Approximation

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {k F}

theorem cutex_pow_eq_base (V : Place k F) {b : F} (hb : b ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Module.finrank (RatFunc k) F ∧ ∃ c : RatFunc k, c ≠ 0 ∧
      V.1.valuation b ^ m = V.1.valuation (algebraMap (RatFunc k) F c) := by
  set v := V.1.valuation
  have hint : IsIntegral (RatFunc k) b := Algebra.IsIntegral.isIntegral b
  set P := minpoly (RatFunc k) b with hPdef
  have hPm : P.Monic := minpoly.monic hint
  have hd : P.natDegree ≤ Module.finrank (RatFunc k) F := minpoly.natDegree_le b
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1),
      algebraMap (RatFunc k) F (P.coeff i) * b ^ i = 0 := by
    have := minpoly.aeval (RatFunc k) b
    rw [aeval_eq_sum_range] at this
    simpa [Algebra.smul_def] using this
  set t : ℕ → F := fun i => algebraMap (RatFunc k) F (P.coeff i) * b ^ i with ht
  have hvb : v b ≠ 0 := by simpa [v] using hb
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1))
    (fun i => v (t i)) ⟨0, by simp⟩
  have htd : v (t P.natDegree) ≠ 0 := by
    simp only [t, hPm.coeff_natDegree, map_one, one_mul, map_pow]
    exact pow_ne_zero _ hvb
  have hti₀ : v (t i₀) ≠ 0 := by
    have := hmax P.natDegree (by simp)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 htd) this)
  have hex : ∃ j ∈ Finset.range (P.natDegree + 1), j ≠ i₀ ∧ v (t i₀) ≤ v (t j) := by
    by_contra hno
    push Not at hno
    have hlt : v (∑ j ∈ (Finset.range (P.natDegree + 1)).erase i₀, t j) < v (t i₀) :=
      Valuation.map_sum_lt _ hti₀ fun j hj =>
        hno j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have := Valuation.map_add_eq_of_lt_right _ hlt
    rw [Finset.sum_erase_add _ _ hi₀, hsum, map_zero] at this
    exact hti₀ this.symm
  obtain ⟨j, hj, hji, hle⟩ := hex
  have heq : v (t i₀) = v (t j) := le_antisymm hle (hmax j hj)
  have hcoef : ∀ i, v (t i) ≠ 0 → P.coeff i ≠ 0 := fun i hi h0 => by
    simp [t, h0] at hi
  have hc₀ := hcoef i₀ hti₀
  have hcj := hcoef j (heq ▸ hti₀)
  have hi₀d : i₀ ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀)
  have hjd : j ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have aux : ∀ i l : ℕ, l < i → ∀ a c : RatFunc k, a ≠ 0 →
      v (algebraMap (RatFunc k) F a) * v b ^ i = v (algebraMap (RatFunc k) F c) * v b ^ l →
        v b ^ (i - l) = v (algebraMap (RatFunc k) F (c / a)) := by
    intro i l hli a c ha h
    have hva : v (algebraMap (RatFunc k) F a) ≠ 0 := by simpa [v] using ha
    rw [show i = (i - l) + l by omega, pow_add, ← mul_assoc] at h
    have h' := mul_right_cancel₀ (pow_ne_zero l hvb) h
    rw [map_div₀, map_div₀, eq_div_iff hva, mul_comm]
    exact h'
  have hti : ∀ i, v (t i) = v (algebraMap (RatFunc k) F (P.coeff i)) * v b ^ i := fun i => by
    simp [t, map_mul, map_pow]
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · refine ⟨i₀ - j, by omega, by omega, P.coeff j / P.coeff i₀, div_ne_zero hcj hc₀, ?_⟩
    exact aux i₀ j hlt _ _ hc₀ (by rw [← hti, ← hti]; exact heq)
  · refine ⟨j - i₀, by omega, by omega, P.coeff i₀ / P.coeff j, div_ne_zero hc₀ hcj, ?_⟩
    exact aux j i₀ hlt _ _ hcj (by rw [← hti, ← hti]; exact heq.symm)

theorem cutex_pow_factorial_eq_base (V : Place k F) {b : F} (hb : b ≠ 0) :
    ∃ c : RatFunc k, c ≠ 0 ∧
      V.1.valuation b ^ (Module.finrank (RatFunc k) F).factorial =
        V.1.valuation (algebraMap (RatFunc k) F c) := by
  obtain ⟨m, hm1, hmn, c, hc, hbc⟩ := cutex_pow_eq_base V hb
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hm1 hmn
  refine ⟨c ^ q, pow_ne_zero _ hc, ?_⟩
  rw [hq, pow_mul, hbc, map_pow, map_pow]

theorem cutex_val_poly_of_liesOver (V : Place k F) {p : k[X]} (hirr : Irreducible p)
    (hpV : LiesOver V p) (hV : ¬ LiesOverInfty V) :
    ∀ (n : ℕ) (A : k[X]), A.natDegree ≤ n → A ≠ 0 → ∃ r : ℕ,
      V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) A)) =
        V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) ^ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hA0
  by_cases hd : p ∣ A
  · obtain ⟨A₁, rfl⟩ := hd
    have hA₁ : A₁ ≠ 0 := right_ne_zero_of_mul hA0
    have hdeg : A₁.natDegree < n := by
      rw [natDegree_mul hirr.ne_zero hA₁] at hA
      have := hirr.natDegree_pos
      omega
    obtain ⟨r, hr⟩ := ih _ hdeg A₁ le_rfl hA₁
    exact ⟨r + 1, by rw [map_mul, map_mul, map_mul, hr, pow_succ']⟩
  · refine ⟨0, ?_⟩
    rw [pow_zero]
    exact le_antisymm (places_val_le_one V hV A)
      (not_lt.1 fun h => hd ((places_lt_iff_dvd V hirr hpV hV A).1 h))

theorem cutex_base_val (V : Place k F) :
    ∃ π : F, π ≠ 0 ∧ V.1.valuation π < 1 ∧ ∀ c : RatFunc k, c ≠ 0 → ∃ r s : ℕ,
      V.1.valuation (algebraMap (RatFunc k) F c) * V.1.valuation π ^ s =
        V.1.valuation π ^ r := by
  have hc : ∀ c : RatFunc k, V.1.valuation (algebraMap (RatFunc k) F c) *
      V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) c.denom)) =
        V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) c.num)) := by
    intro c
    rw [← map_mul, ← map_mul]
    congr 2
    have hD : algebraMap k[X] (RatFunc k) c.denom ≠ 0 := by simpa using c.denom_ne_zero
    exact ((div_eq_iff hD).1 (RatFunc.num_div_denom c)).symm
  by_cases hV : LiesOverInfty V
  · have hX0 : algebraMap (RatFunc k) F RatFunc.X ≠ 0 :=
      (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
    have hX : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
    have hvX0 : V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ≠ 0 :=
      ne_of_gt (lt_trans zero_lt_one hX)
    refine ⟨(algebraMap (RatFunc k) F RatFunc.X)⁻¹, inv_ne_zero hX0, ?_, ?_⟩
    · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hX
    · intro c hc0
      have hn := places_val_infty V hV (RatFunc.num_ne_zero hc0)
      have hd := places_val_infty V hV c.denom_ne_zero
      refine ⟨c.denom.natDegree, c.num.natDegree, ?_⟩
      set vX := V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)
      have hXπ : vX * V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)⁻¹ = 1 := by
        rw [map_inv₀]; exact mul_inv_cancel₀ hvX0
      have hcX : V.1.valuation (algebraMap (RatFunc k) F c) * vX ^ c.denom.natDegree =
          vX ^ c.num.natDegree := by
        rw [← hn, ← hd]; exact hc c
      set vπ := V.1.valuation (algebraMap (RatFunc k) F RatFunc.X)⁻¹
      calc V.1.valuation (algebraMap (RatFunc k) F c) * vπ ^ c.num.natDegree
          = V.1.valuation (algebraMap (RatFunc k) F c) * vπ ^ c.num.natDegree *
              (vX * vπ) ^ c.denom.natDegree := by rw [hXπ, one_pow, mul_one]
        _ = (V.1.valuation (algebraMap (RatFunc k) F c) * vX ^ c.denom.natDegree) *
              vπ ^ c.num.natDegree * vπ ^ c.denom.natDegree := by rw [mul_pow]; ac_rfl
        _ = vX ^ c.num.natDegree * vπ ^ c.num.natDegree * vπ ^ c.denom.natDegree := by rw [hcX]
        _ = vπ ^ c.denom.natDegree := by rw [← mul_pow, hXπ, one_pow, one_mul]
  · obtain ⟨p, _hp, hirr, hpV⟩ := places_exists_lt V hV
    have hp0 : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) ≠ 0 :=
      (_root_.map_ne_zero _).2 (by simpa using hirr.ne_zero)
    refine ⟨_, hp0, hpV, fun c hc0 => ?_⟩
    obtain ⟨a, ha⟩ := cutex_val_poly_of_liesOver V hirr hpV hV _ c.num le_rfl
      (RatFunc.num_ne_zero hc0)
    obtain ⟨b, hb⟩ := cutex_val_poly_of_liesOver V hirr hpV hV _ c.denom le_rfl c.denom_ne_zero
    exact ⟨a, b, by rw [← ha, ← hb]; exact hc c⟩

theorem cutex_discrete (V : Place k F) :
    ∃ π : F, π ≠ 0 ∧ V.1.valuation π < 1 ∧ ∀ b : F, b ≠ 0 → ∃ r s : ℕ,
      V.1.valuation b ^ (Module.finrank (RatFunc k) F).factorial * V.1.valuation π ^ s =
        V.1.valuation π ^ r := by
  obtain ⟨π, hπ0, hπ1, hbase⟩ := cutex_base_val V
  refine ⟨π, hπ0, hπ1, fun b hb => ?_⟩
  obtain ⟨c, hc0, hbc⟩ := cutex_pow_factorial_eq_base V hb
  rw [hbc]
  exact hbase c hc0

theorem cutex_pos_exp (V : Place k F) {π : F} (hπ0 : π ≠ 0) (hπ1 : V.1.valuation π < 1)
    (hdisc : ∀ b : F, b ≠ 0 → ∃ r s : ℕ,
      V.1.valuation b ^ (Module.finrank (RatFunc k) F).factorial * V.1.valuation π ^ s =
        V.1.valuation π ^ r)
    {b : F} (hb0 : b ≠ 0) (hb1 : V.1.valuation b < 1) :
    ∃ r : ℕ, 1 ≤ r ∧
      V.1.valuation b ^ (Module.finrank (RatFunc k) F).factorial = V.1.valuation π ^ r := by
  obtain ⟨r, s, hrs⟩ := hdisc b hb0
  have hN : (Module.finrank (RatFunc k) F).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hvπ0 : V.1.valuation π ≠ 0 := by simpa using hπ0
  have hlt1 : V.1.valuation b ^ (Module.finrank (RatFunc k) F).factorial < 1 :=
    pow_lt_one₀ zero_le hb1 hN
  have hlt : V.1.valuation π ^ r < V.1.valuation π ^ s := by
    rw [← hrs]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (pow_ne_zero s hvπ0)) hlt1
  have hsr : s < r := (pow_lt_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 hvπ0) hπ1).1 hlt
  refine ⟨r - s, by omega, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero s hvπ0)
  rw [hrs, ← pow_add, Nat.sub_add_cancel hsr.le]

theorem cutex_exists_isUnif (V : Place k F) : ∃ t : F, IsUnif V t := by
  obtain ⟨π, hπ0, hπ1, hdisc⟩ := cutex_discrete V
  have hN : (Module.finrank (RatFunc k) F).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hvπ0 : V.1.valuation π ≠ 0 := by simpa using hπ0
  have hex : ∃ r : ℕ, ∃ a : F, a ≠ 0 ∧ V.1.valuation a < 1 ∧
      V.1.valuation a ^ (Module.finrank (RatFunc k) F).factorial = V.1.valuation π ^ r :=
    ⟨_, π, hπ0, hπ1, rfl⟩
  obtain ⟨t, ht0, ht1, htr⟩ := Nat.find_spec hex
  refine ⟨t, ht0, ht1, fun a ha => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  obtain ⟨r, _, hr⟩ := cutex_pos_exp V hπ0 hπ1 hdisc ha0 ha
  have hle : Nat.find hex ≤ r := Nat.find_min' hex ⟨a, ha0, ha, hr⟩
  have h : V.1.valuation a ^ (Module.finrank (RatFunc k) F).factorial ≤
      V.1.valuation t ^ (Module.finrank (RatFunc k) F).factorial := by
    rw [hr, htr]; exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 hvπ0) hπ1).2 hle
  exact (pow_le_pow_iff_left₀ zero_le zero_le hN).1 h

theorem cutex_arch (V : Place k F) (a b : F) (ha : V.1.valuation a < 1) (hb : b ≠ 0) :
    ∃ n : ℕ, V.1.valuation a ^ n ≤ V.1.valuation b := by
  obtain ⟨π, hπ0, hπ1, hdisc⟩ := cutex_discrete V
  have hN : (Module.finrank (RatFunc k) F).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hvπ0 : V.1.valuation π ≠ 0 := by simpa using hπ0
  by_cases ha0 : a = 0
  · exact ⟨1, by rw [ha0, map_zero, pow_one]; exact zero_le⟩
  obtain ⟨ra, hra1, hra⟩ := cutex_pos_exp V hπ0 hπ1 hdisc ha0 ha
  obtain ⟨r, s, hrs⟩ := hdisc b hb
  refine ⟨r, (pow_le_pow_iff_left₀ zero_le zero_le hN).1 ?_⟩
  calc (V.1.valuation a ^ r) ^ (Module.finrank (RatFunc k) F).factorial
      = (V.1.valuation a ^ (Module.finrank (RatFunc k) F).factorial) ^ r := by
        rw [← pow_mul, ← pow_mul, mul_comm]
    _ = V.1.valuation π ^ (ra * r) := by rw [hra, ← pow_mul]
    _ ≤ V.1.valuation π ^ r :=
        (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 hvπ0) hπ1).2
          (Nat.le_mul_of_pos_left r hra1)
    _ = V.1.valuation b ^ (Module.finrank (RatFunc k) F).factorial * V.1.valuation π ^ s :=
        hrs.symm
    _ ≤ V.1.valuation b ^ (Module.finrank (RatFunc k) F).factorial :=
        mul_le_of_le_one_right' (pow_le_one' hπ1.le s)

theorem cutex_val_lt_one_iff (A : ValuationSubring F) {a : F} (ha : a ≠ 0) :
    A.valuation a < 1 ↔ a ∈ A ∧ a⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : A.valuation a ≠ 0 := by simpa using ha
  constructor
  · intro h; exact ⟨h.le, one_lt_inv₀ (zero_lt_iff.2 h0) |>.2 h⟩
  · rintro ⟨-, h⟩; exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h

theorem cutex_liesOver_of_comap {V W : Place k F} {p : k[X]} (hp : p ≠ 0) (hV : LiesOver V p)
    (h : W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F)) :
    LiesOver W p := by
  have hy : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) ≠ 0 :=
    (_root_.map_ne_zero _).2 (by simpa using hp)
  unfold LiesOver at hV ⊢
  rw [cutex_val_lt_one_iff _ hy] at hV ⊢
  rw [← map_inv₀] at hV ⊢
  have e : ∀ (U : Place k F) (y : RatFunc k),
      algebraMap (RatFunc k) F y ∈ U.1 ↔ y ∈ U.1.comap (algebraMap (RatFunc k) F) :=
    fun U y => Iff.rfl
  rw [e, e] at hV ⊢
  rw [h]
  exact hV

theorem cutex_liesOverInfty_of_comap {V W : Place k F} (hV : LiesOverInfty V)
    (h : W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F)) :
    LiesOverInfty W := by
  unfold LiesOverInfty at hV ⊢
  rw [← not_le, W.1.valuation_le_one_iff] at ⊢
  rw [← not_le, V.1.valuation_le_one_iff] at hV
  have e : ∀ (U : Place k F) (y : RatFunc k),
      algebraMap (RatFunc k) F y ∈ U.1 ↔ y ∈ U.1.comap (algebraMap (RatFunc k) F) :=
    fun U y => Iff.rfl
  rw [e] at hV ⊢
  rw [h]
  exact hV

theorem cutex_lt_one_of_mul_mem (W : ValuationSubring F) {a c : F} (hc : 1 < W.valuation c)
    (h : a * c ∈ W) : W.valuation a < 1 := by
  by_contra h'
  push Not at h'
  have h1 := (W.valuation_le_one_iff _).2 h
  rw [map_mul] at h1
  exact absurd (lt_of_lt_of_le hc (le_mul_of_one_le_left' h')) (not_lt.2 h1)

theorem cutex_exists_not_mem_comap (V : Place k F) :
    ∃ y : RatFunc k, y ∉ V.1.comap (algebraMap (RatFunc k) F) := by
  by_contra hno
  push Not at hno
  exact place_comap_ne_top V (eq_top_iff.2 fun z _ => hno z)

theorem cutex_card_le (V : Place k F) (s : Finset (Place k F))
    (hs : ∀ W ∈ s,
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F)) :
    s.card ≤ Module.finrank (RatFunc k) F := by
  have harch : ∀ U : Place k F, approx_Arch U.1 := fun U a b ha hb => cutex_arch U a b ha hb
  obtain ⟨y, hy⟩ := cutex_exists_not_mem_comap V
  have hyW : ∀ W ∈ s, 1 < W.1.valuation (algebraMap (RatFunc k) F y) := by
    intro W hW
    apply approx_one_lt_of_not_mem
    intro hm
    have hm' : y ∈ W.1.comap (algebraMap (RatFunc k) F) := hm
    rw [hs W hW] at hm'
    exact hy hm'
  have hE : ∀ W : s, ∃ e : F, (e - 1) * algebraMap (RatFunc k) F y ∈ W.1.1 ∧
      ∀ U : s, U ≠ W → e * algebraMap (RatFunc k) F y ∈ U.1.1 := by
    intro W
    obtain ⟨e, he₁, he₂⟩ := approx_exists_of_arch W.1.1 W.1.2.2 (harch W.1)
      ((s.filter (· ≠ W.1)).image Subtype.val) (by
        intro U hU
        obtain ⟨U', hU', rfl⟩ := Finset.mem_image.1 hU
        exact ⟨U'.2.2, harch U', fun h => (Finset.mem_filter.1 hU').2 (Subtype.ext h)⟩)
      (algebraMap (RatFunc k) F y)
    refine ⟨e, he₁, fun U hU => he₂ U.1.1 (Finset.mem_image.2
      ⟨U.1, Finset.mem_filter.2 ⟨U.2, fun h => hU (Subtype.ext h)⟩, rfl⟩)⟩
  choose E hE₁ hE₂ using hE
  have hv₁ : ∀ W : s, W.1.1.valuation (E W - 1) < 1 := fun W =>
    cutex_lt_one_of_mul_mem _ (hyW W.1 W.2) (hE₁ W)
  have hv₂ : ∀ W U : s, U ≠ W → U.1.1.valuation (E W) < 1 := fun W U hUW =>
    cutex_lt_one_of_mul_mem _ (hyW U.1 U.2) (hE₂ W U hUW)
  have hli : LinearIndependent (RatFunc k) E := by
    rw [linearIndependent_iff']
    intro t g hg i hi
    by_contra hgi
    obtain ⟨i₀, hi₀t, hmax⟩ := Finset.exists_max_image t
      (fun j => V.1.valuation (algebraMap (RatFunc k) F (g j))) ⟨i, hi⟩
    have hgi₀ : g i₀ ≠ 0 := by
      intro h0
      have := hmax i hi
      simp only [h0, map_zero] at this
      exact hgi (by simpa using le_antisymm this zero_le)
    have hd : ∀ j ∈ t,
        i₀.1.1.valuation (algebraMap (RatFunc k) F (g j / g i₀)) ≤ 1 := by
      intro j hj
      by_cases hgj : g j = 0
      · simp [hgj]
      rw [i₀.1.1.valuation_le_one_iff]
      have : g j / g i₀ ∈ V.1.comap (algebraMap (RatFunc k) F) := by
        show algebraMap (RatFunc k) F (g j / g i₀) ∈ V.1
        rw [← V.1.valuation_le_one_iff, map_div₀, map_div₀]
        have hne : V.1.valuation (algebraMap (RatFunc k) F (g i₀)) ≠ 0 := by simpa using hgi₀
        rw [div_le_one₀ (zero_lt_iff.2 hne)]
        exact hmax j hj
      rw [← hs i₀.1 i₀.2] at this
      exact this
    have hsum : (1 : F) = -(E i₀ - 1) -
        ∑ j ∈ t.erase i₀, algebraMap (RatFunc k) F (g j / g i₀) * E j := by
      have h1 : ∑ j ∈ t, algebraMap (RatFunc k) F (g j / g i₀) * E j = 0 := by
        have : ∑ j ∈ t, algebraMap (RatFunc k) F (g j / g i₀) * E j =
            (algebraMap (RatFunc k) F (g i₀))⁻¹ * ∑ j ∈ t, g j • E j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def, map_div₀]
          ring
        rw [this, hg, mul_zero]
      rw [← Finset.add_sum_erase t _ hi₀t, div_self hgi₀, map_one, one_mul] at h1
      linear_combination h1
    have hlt : i₀.1.1.valuation (-(E i₀ - 1) -
        ∑ j ∈ t.erase i₀, algebraMap (RatFunc k) F (g j / g i₀) * E j) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_neg]; exact hv₁ i₀
      · refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
        rw [map_mul]
        calc i₀.1.1.valuation (algebraMap (RatFunc k) F (g j / g i₀)) * i₀.1.1.valuation (E j)
            ≤ 1 * i₀.1.1.valuation (E j) :=
              mul_le_mul' (hd j (Finset.mem_of_mem_erase hj)) le_rfl
          _ < 1 := by
              rw [one_mul]; exact hv₂ j i₀ (Ne.symm (Finset.ne_of_mem_erase hj))
    rw [← hsum, map_one] at hlt
    exact lt_irrefl _ hlt
  have := hli.fintype_card_le_finrank
  simpa using this

theorem cutex_finite_comap (V : Place k F) :
    {W : Place k F |
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F)}.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (Module.finrank (RatFunc k) F + 1)
  have := cutex_card_le V s fun W hW => hs hW
  omega

theorem exists_nat_forall {ι : Type*} (t : Finset ι) (P : ι → ℕ → Prop)
    (hmono : ∀ i ∈ t, ∀ n m, n ≤ m → P i n → P i m) (h : ∀ i ∈ t, ∃ n, P i n) :
    ∃ n, ∀ i ∈ t, P i n := by
  choose! f hf using h
  exact ⟨t.sup f, fun i hi => hmono i hi _ _ (Finset.le_sup hi) (hf i hi)⟩

theorem approx_finset (V : Place k F) (s : Finset F) :
    ∃ e : F, ∀ h ∈ s, (e - 1) * h ∈ V.1 ∧ ∀ W : Place k F, W ≠ V →
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) →
        e * h ∈ W.1 := by
  have hfin := cutex_finite_comap V
  have harch : ∀ U : Place k F, approx_Arch U.1 := fun U a b ha hb => cutex_arch U a b ha hb
  obtain ⟨y, hy⟩ := cutex_exists_not_mem_comap V
  set Y := algebraMap (RatFunc k) F y with hYdef
  have hyU : ∀ U ∈ hfin.toFinset, 1 < U.1.valuation Y := by
    intro U hU
    apply approx_one_lt_of_not_mem
    intro hm
    have hm' : y ∈ U.1.comap (algebraMap (RatFunc k) F) := hm
    rw [hfin.mem_toFinset.1 hU] at hm'
    exact hy hm'
  have hY0 : Y ≠ 0 := approx_ne_zero_of_one_lt V.1 (hyU V (hfin.mem_toFinset.2 rfl))
  obtain ⟨N, hN⟩ := exists_nat_forall (s ×ˢ hfin.toFinset)
    (fun q n => q.2.1.valuation q.1 ≤ q.2.1.valuation Y ^ n)
    (fun q hq n m hnm h =>
      h.trans (pow_le_pow_right₀ (le_of_lt (hyU _ (Finset.mem_product.1 hq).2)) hnm))
    (fun q hq => by
      obtain ⟨hqs, hqU⟩ := Finset.mem_product.1 hq
      by_cases hq0 : q.1 = 0
      · exact ⟨0, by rw [hq0, map_zero]; exact zero_le⟩
      have hUInvertiblePart : q.2.1.valuation Y⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (hyU _ hqU)
      obtain ⟨n, hn⟩ := cutex_arch q.2 Y⁻¹ q.1⁻¹ hUInvertiblePart (inv_ne_zero hq0)
      refine ⟨n, ?_⟩
      rw [map_inv₀, map_inv₀, inv_pow] at hn
      have h0 : q.2.1.valuation q.1 ≠ 0 := by simpa using hq0
      have h1 : q.2.1.valuation Y ^ n ≠ 0 := pow_ne_zero _ (by simpa using hY0)
      exact (inv_le_inv₀ (zero_lt_iff.2 h1) (zero_lt_iff.2 h0)).1 hn)
  have hdiv : ∀ h ∈ s, ∀ U ∈ hfin.toFinset, h / Y ^ N ∈ U.1 := by
    intro h hh U hU
    rw [← U.1.valuation_le_one_iff, map_div₀, map_pow]
    have hne : U.1.valuation Y ^ N ≠ 0 := pow_ne_zero _ (by simpa using hY0)
    rw [div_le_one₀ (zero_lt_iff.2 hne)]
    exact hN (h, U) (Finset.mem_product.2 ⟨hh, hU⟩)
  obtain ⟨e, he₁, he₂⟩ := approx_exists_of_arch V.1 V.2.2 (harch V)
    ((hfin.toFinset.filter (· ≠ V)).image Subtype.val) (by
      intro U hU
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hU
      have hW' := (Finset.mem_filter.1 hW).2
      exact ⟨W.2.2, harch W, fun h => hW' (Subtype.ext h)⟩) (Y ^ N)
  have hYN : Y ^ N ≠ 0 := pow_ne_zero _ hY0
  refine ⟨e, fun h hh => ⟨?_, fun W hW hc => ?_⟩⟩
  · have := mul_mem he₁ (hdiv h hh V (hfin.mem_toFinset.2 rfl))
    convert this using 1
    field_simp
  · have hWm : W ∈ hfin.toFinset := hfin.mem_toFinset.2 hc
    have := mul_mem (he₂ W.1 (Finset.mem_image.2 ⟨W, Finset.mem_filter.2 ⟨hWm, hW⟩, rfl⟩))
      (hdiv h hh W hWm)
    convert this using 1
    field_simp

theorem exists_isCut_finset (V : Place k F) (s : Finset F) : ∃ e : F, ∀ f ∈ s, IsCut V f e := by
  set x := algebraMap (RatFunc k) F RatFunc.X with hx
  have hcomap : ∀ W : Place k F,
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) →
        (x ∈ W.1 ↔ x ∈ V.1) := by
    intro W hW
    have h1 : x ∈ W.1 ↔ RatFunc.X ∈ W.1.comap (algebraMap (RatFunc k) F) := Iff.rfl
    have h2 : x ∈ V.1 ↔ RatFunc.X ∈ V.1.comap (algebraMap (RatFunc k) F) := Iff.rfl
    rw [h1, h2, hW]
  by_cases hxV : x ∈ V.1
  · obtain ⟨e, he⟩ := approx_finset V s
    refine ⟨e, fun f hf => ?_⟩
    obtain ⟨he₁, he₂⟩ := he f hf
    refine ⟨⟨he₁, mul_mem (pow_mem hxV 2) he₁⟩, fun W hW hc => ?_⟩
    have hxW : x ∈ W.1 := (hcomap W hc).2 hxV
    exact ⟨he₂ W hW hc, mul_mem (pow_mem hxW 2) (he₂ W hW hc)⟩
  · have hx0 : x ≠ 0 := fun h0 => hxV (h0 ▸ V.1.zero_mem)
    have hinv : ∀ W : Place k F, x ∉ W.1 → x⁻¹ ∈ W.1 := fun W hW =>
      (W.1.mem_or_inv_mem x).resolve_left hW
    obtain ⟨e, he⟩ := approx_finset V (s.image fun f => x ^ 2 * f)
    have key : ∀ (W : Place k F) (a f : F), x ∉ W.1 → a * (x ^ 2 * f) ∈ W.1 → a * f ∈ W.1 :=
      fun W a f hW h => by
        have := mul_mem (pow_mem (hinv W hW) 2) h
        convert this using 1
        field_simp
    refine ⟨e, fun f hf => ?_⟩
    obtain ⟨he₁, he₂⟩ := he (x ^ 2 * f) (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    refine ⟨⟨key V _ f hxV he₁, by convert he₁ using 1; ring⟩, fun W hW hc => ?_⟩
    have hxW : x ∉ W.1 := fun h => hxV ((hcomap W hc).1 h)
    exact ⟨key W e f hxW (he₂ W hW hc), by convert he₂ W hW hc using 1; ring⟩

theorem exists_isCut_thm (V : Place k F) (f : F) : ∃ e : F, IsCut V f e := by
  obtain ⟨e, he⟩ := exists_isCut_finset V {f}
  exact ⟨e, he f (Finset.mem_singleton_self f)⟩

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
