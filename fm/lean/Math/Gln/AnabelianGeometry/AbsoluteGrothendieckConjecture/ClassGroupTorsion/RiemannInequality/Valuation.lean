import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.PlacesAboveFinite

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField Classical
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem value_base_fin (V : Place k F) {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) (hV : LiesOver V p) (b : RatFunc k) (hb : ¬ p ∣ b.denom) :
    ∃ c : k, V.1.valuation (algebraMap (RatFunc k) F b - algebraMap k F c) < 1 := by
  have hI := places_not_infty_of_liesOver V hp hirr hV
  have hdeg : p.natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  have hpa : p = X - C (-p.coeff 0) := by
    rw [C_neg, sub_neg_eq_add]; exact hp.eq_X_add_C hdeg
  set a := -p.coeff 0 with ha
  have hden : b.denom.eval a ≠ 0 := by
    intro h0; apply hb; rw [hpa]; exact dvd_iff_isRoot.mpr h0
  refine ⟨b.num.eval a / b.denom.eval a, ?_⟩
  set c := b.num.eval a / b.denom.eval a with hc
  have hr0 : p ∣ b.num - C c * b.denom := by
    rw [hpa]; apply dvd_iff_isRoot.mpr
    simp only [IsRoot, eval_sub, eval_mul, eval_C, hc, div_mul_cancel₀ _ hden, sub_self]
  have hvden : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.denom)) = 1 :=
    le_antisymm (places_val_le_one V hI _)
      (not_lt.mp fun h => hb ((places_lt_iff_dvd V hirr hV hI _).mp h))
  have hD : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.denom) ≠ 0 := by
    rw [_root_.map_ne_zero]; exact RatFunc.algebraMap_ne_zero b.denom_ne_zero
  have heq : algebraMap (RatFunc k) F b - algebraMap k F c =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (b.num - C c * b.denom)) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.denom) := by
    have hb' : algebraMap (RatFunc k) F b =
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.num) /
          algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.denom) := by
      rw [← map_div₀, RatFunc.num_div_denom]
    rw [hb', ← places_phi_C (F := F) c, map_sub, map_sub, map_mul, map_mul]
    field_simp
  rw [heq, map_div₀, hvden, div_one]
  exact (places_lt_iff_dvd V hirr hV hI _).mpr hr0

theorem value_base_infty (V : Place k F) (hV : LiesOverInfty V) (b : RatFunc k)
    (hb : b.num.natDegree ≤ b.denom.natDegree) :
    ∃ c : k, V.1.valuation (algebraMap (RatFunc k) F b - algebraMap k F c) < 1 := by
  have hv : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  refine ⟨b.num.coeff b.denom.natDegree, ?_⟩
  set c := b.num.coeff b.denom.natDegree with hc
  set r := b.num - C c * b.denom with hr
  have hD : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.denom) ≠ 0 := by
    rw [_root_.map_ne_zero]; exact RatFunc.algebraMap_ne_zero b.denom_ne_zero
  have heq : algebraMap (RatFunc k) F b - algebraMap k F c =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) r) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.denom) := by
    have hb' : algebraMap (RatFunc k) F b =
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.num) /
          algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b.denom) := by
      rw [← map_div₀, RatFunc.num_div_denom]
    rw [hb', ← places_phi_C (F := F) c, hr, map_sub, map_sub, map_mul, map_mul]
    field_simp
  rw [heq, map_div₀]
  by_cases hr0 : r = 0
  · rw [hr0, map_zero, map_zero, map_zero, zero_div]; exact zero_lt_one
  have hle : r.natDegree ≤ b.denom.natDegree :=
    (natDegree_sub_le _ _).trans (max_le hb (natDegree_C_mul_le _ _))
  have hco : r.coeff b.denom.natDegree = 0 := by
    rw [hr, coeff_sub, coeff_C_mul, b.monic_denom.coeff_natDegree, mul_one, hc, sub_self]
  have hlt : r.natDegree < b.denom.natDegree := by
    refine lt_of_le_of_ne hle fun h => hr0 ?_
    rw [← leadingCoeff_eq_zero, leadingCoeff, h, hco]
  rw [places_val_infty V hV hr0, places_val_infty V hV b.denom_ne_zero,
    div_lt_one₀ (pow_pos (lt_trans zero_lt_one hv) _)]
  exact pow_lt_pow_right₀ hv hlt

theorem value_base (V : Place k F) (b : RatFunc k)
    (hb : algebraMap (RatFunc k) F b ∈ V.1) :
    ∃ c : k, V.1.valuation (algebraMap (RatFunc k) F b - algebraMap k F c) < 1 := by
  by_cases h : ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p
  · obtain ⟨p, hp, hirr, hV⟩ := h
    exact value_base_fin V hp hirr hV b ((places_mem_iff_liesOver hp hirr hV b).mp hb)
  · have hI : LiesOverInfty V := (liesOverInfty_iff_thm V).mpr h
    exact value_base_infty V hI b ((places_mem_iff_infty hI b).mp hb)

theorem exists_value_thm (V : Place k F) {g : F} (hg : g ∈ V.1) :
    ∃ c : k, V.1.valuation (g - algebraMap k F c) < 1 := by
  obtain ⟨P, hPm, hPg⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc k) g
  set n := P.natDegree with hn
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i => V.1.valuation (algebraMap (RatFunc k) F (P.coeff i)))
    ⟨n, Finset.self_mem_range_succ n⟩
  have hvn : V.1.valuation (algebraMap (RatFunc k) F (P.coeff n)) = 1 := by
    rw [hn, hPm.coeff_natDegree, map_one, map_one]
  have hj1 : 1 ≤ V.1.valuation (algebraMap (RatFunc k) F (P.coeff j)) :=
    hvn ▸ hjmax n (Finset.self_mem_range_succ n)
  have hvj0 : 0 < V.1.valuation (algebraMap (RatFunc k) F (P.coeff j)) :=
    lt_of_lt_of_le zero_lt_one hj1
  have haj : P.coeff j ≠ 0 := by
    intro h; rw [h, map_zero, map_zero] at hvj0; exact lt_irrefl _ hvj0
  have hbV : ∀ i ∈ Finset.range (n + 1),
      algebraMap (RatFunc k) F (P.coeff i / P.coeff j) ∈ V.1 := by
    intro i hi
    apply (V.1.valuation_le_one_iff _).mp
    rw [map_div₀, map_div₀, div_le_one₀ hvj0]
    exact hjmax i hi
  choose! c hc using fun i (hi : i ∈ Finset.range (n + 1)) =>
    value_base V (P.coeff i / P.coeff j) (hbV i hi)
  have hcj : c j ≠ 0 := by
    intro h0
    have := hc j hj
    rw [h0, map_zero, sub_zero, div_self haj, map_one, map_one] at this
    exact lt_irrefl _ this
  set R : k[X] := ∑ i ∈ Finset.range (n + 1), C (c i) * X ^ i with hRdef
  have hR0 : R ≠ 0 := by
    intro h
    have := congrArg (fun q : k[X] => q.coeff j) h
    simp only [hRdef, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    rw [if_pos hj] at this
    exact hcj this
  have hφj : algebraMap (RatFunc k) F (P.coeff j) ≠ 0 := by
    rw [_root_.map_ne_zero]; exact haj
  have hsum0 : ∑ i ∈ Finset.range (n + 1),
      algebraMap (RatFunc k) F (P.coeff i / P.coeff j) * g ^ i = 0 := by
    have h1 : ∑ i ∈ Finset.range (n + 1), algebraMap (RatFunc k) F (P.coeff i) * g ^ i = 0 := by
      rw [← hPg, eval₂_eq_sum_range]
    simp only [map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, h1, zero_div]
  have hRg : aeval g R = ∑ i ∈ Finset.range (n + 1),
      (algebraMap k F (c i) - algebraMap (RatFunc k) F (P.coeff i / P.coeff j)) * g ^ i := by
    simp only [hRdef, map_sum, map_mul, aeval_C, map_pow, aeval_X, sub_mul,
      Finset.sum_sub_distrib, hsum0, sub_zero]
  have hRlt : V.1.valuation (aeval g R) < 1 := by
    rw [hRg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, Valuation.map_sub_swap]
    exact lt_of_le_of_lt (mul_le_of_le_one_right'
      ((V.1.valuation_le_one_iff _).mpr (pow_mem hg _))) (hc i hi)
  by_contra hno
  push Not at hno
  have h1 : ∀ r : k, V.1.valuation (g - algebraMap k F r) = 1 := fun r =>
    le_antisymm ((V.1.valuation_le_one_iff _).mpr (sub_mem hg (V.2.1 r))) (hno r)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := k) (p := R))
  have hval : V.1.valuation (aeval g R) = 1 := by
    rw [← hfac, map_mul, aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
      places_val_const V (leadingCoeff_ne_zero.mpr hR0), one_mul, map_multiset_prod,
      Multiset.map_map]
    apply Multiset.prod_eq_one
    intro z hz
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hz
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
    exact h1 r
  rw [hval] at hRlt
  exact lt_irrefl _ hRlt

theorem valuation_eq_of_isUniformizer₅ (V : Place k F) {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2.2 t ht.2.1) (ht.2.2 t' ht'.2.1)

theorem exists_valuation_eq_uniformizer_pow_of_pow_le (V : Place k F) {t : F} (ht : IsUnif V t) (n : ℕ) :
    ∀ a : F, a ≠ 0 → V.1.valuation a ≤ 1 → V.1.valuation t ^ n ≤ V.1.valuation a →
      ∃ e : ℕ, V.1.valuation a = V.1.valuation t ^ e := by
  have hvt0 : V.1.valuation t ≠ 0 := by simpa using ht.1
  induction n with
  | zero =>
    intro a _ ha1 hn
    exact ⟨0, le_antisymm ha1 (by simpa using hn)⟩
  | succ n ih =>
    intro a ha0 ha1 hn
    by_cases h1 : V.1.valuation a = 1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    have hlt : V.1.valuation a < 1 := lt_of_le_of_ne ha1 h1
    have hle : V.1.valuation a ≤ V.1.valuation t := ht.2.2 a hlt
    have hb0 : a / t ≠ 0 := div_ne_zero ha0 ht.1
    have hbv : V.1.valuation (a / t) = V.1.valuation a / V.1.valuation t := map_div₀ _ _ _
    obtain ⟨e, he⟩ := ih (a / t) hb0
      (by rw [hbv, div_le_one₀ (zero_lt_iff.mpr hvt0)]; exact hle)
      (by
        rw [hbv, le_div_iff₀ (zero_lt_iff.mpr hvt0), ← pow_succ]
        exact hn)
    refine ⟨e + 1, ?_⟩
    rw [pow_succ, ← he, hbv, div_mul_cancel₀ _ hvt0]

theorem exists_valuation_eq_uniformizer_pow₃ (V : Place k F) {t : F} (ht : IsUnif V t) {a : F} (ha0 : a ≠ 0)
    (ha : V.1.valuation a ≤ 1) : ∃ e : ℕ, V.1.valuation a = V.1.valuation t ^ e := by
  by_cases h1 : V.1.valuation a = 1
  · exact ⟨0, by rw [h1, pow_zero]⟩
  obtain ⟨n, hn⟩ := cutex_arch V t a ht.2.1 ha0
  exact exists_valuation_eq_uniformizer_pow_of_pow_le V ht n a ha0 ha hn

theorem exists_isUnif_thm (V : Place k F) : ∃ t : F, IsUnif V t := cutex_exists_isUnif V

end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
