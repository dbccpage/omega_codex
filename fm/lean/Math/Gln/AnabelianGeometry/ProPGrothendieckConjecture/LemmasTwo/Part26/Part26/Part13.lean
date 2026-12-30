import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ClassCount

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar (Fn IsConstantResidueMap IsResidueFieldOf ValuationLiesOverPlace)
theorem valuation_eq_iff_div_mem_and_div_mem {K : Type} [Field K] (A : ValuationSubring K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.valuation a = A.valuation b ↔ a / b ∈ A ∧ b / a ∈ A := by
  have ha' : A.valuation a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : A.valuation b ≠ 0 := (map_ne_zero _).2 hb
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 hb'), div_le_one₀ (zero_lt_iff.2 ha')]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
section
variable {k : Type} [Field k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
theorem valuation_eq_pow_iff_ord_eq_mul (V : Place k M) {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) (l : ℕ) : V.1.valuation a = V.1.valuation b ^ l ↔ ord V a = l * ord V b := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  constructor
  · intro h
    apply ord_eq_of_val V ht
    rw [h, ord_spec V ht hb, ← zpow_natCast, ← zpow_mul, mul_comm]
  · intro h
    rw [ord_spec V ht ha, h, ord_spec V ht hb, ← zpow_natCast, ← zpow_mul, mul_comm]
end
section
variable {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k} {d : Derivation k E E} {r : F → E}
theorem reduction_ne_zero_of_abv_eq_one (h : IsResidueFieldOf v D L ρ d r) {a : F} (ha : a ∈ L) (h1 : v a = 1) : r a ≠ 0 := fun h0 => by
  have := ((h.1 a ha a ha h1.le h1.le).2.2.1).1 h0
  rw [h1] at this
  exact lt_irrefl _ this
theorem reduction_mul_of_abv_le_one (h : IsResidueFieldOf v D L ρ d r) {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h1 : v a ≤ 1) (h2 : v b ≤ 1) : r (a * b) = r a * r b := (h.1 a ha b hb h1 h2).2.1
theorem reduction_map_one (h : IsResidueFieldOf v D L ρ d r) : r 1 = 1 := by
  have h1 := reduction_mul_of_abv_le_one h L.one_mem L.one_mem (map_one v).le (map_one v).le
  rw [mul_one] at h1
  exact (mul_eq_left₀ (reduction_ne_zero_of_abv_eq_one h L.one_mem (map_one v))).1 h1.symm
theorem reduction_pow_of_abv_le_one (h : IsResidueFieldOf v D L ρ d r) {a : F} (ha : a ∈ L) (h1 : v a ≤ 1) (n : ℕ) : r (a ^ n) = r a ^ n := by
  induction n with
  | zero => simpa using reduction_map_one h
  | succ n ih => rw [pow_succ, reduction_mul_of_abv_le_one h (pow_mem ha n) ha (by rw [map_pow]; exact pow_le_one₀ (v.nonneg a) h1) h1, ih, pow_succ]
theorem reduction_div_of_abv_eq_one (h : IsResidueFieldOf v D L ρ d r) {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h1 : v a ≤ 1) (h2 : v b = 1) : r (a / b) = r a / r b := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at h2
  have := reduction_mul_of_abv_le_one h (div_mem ha hb) hb (by rw [map_div₀, h2, div_one]; exact h1) h2.le
  rw [div_mul_cancel₀ _ hb0] at this
  rw [this, mul_div_cancel_right₀ _ (reduction_ne_zero_of_abv_eq_one h hb h2)]
theorem reduction_prod_of_abv_le_one (h : IsResidueFieldOf v D L ρ d r) {ι : Type} (s : Finset ι) (f : ι → F) (hf : ∀ i, f i ∈ L ∧ v (f i) ≤ 1) : r (∏ i ∈ s, f i) = ∏ i ∈ s, r (f i) ∧ v (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reduction_map_one h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reduction_mul_of_abv_le_one h (hf a).1 (prod_mem fun i _ => (hf i).1) (hf a).2 ih.2, ih.1, map_mul]
    exact ⟨rfl, mul_le_one₀ (hf a).2 (v.nonneg _) ih.2⟩
theorem abv_eq_one_of_valuation_eq_pow {W : ValuationSubring F} (hW : CurveTowers.G.IsSpecialFibrePoint₂ p v W) {f u : F} (f1 : v f = 1) {l : ℕ} (hl : l ≠ 0) (e : W.valuation f = W.valuation u ^ l) : v u = 1 := by
  have f0 : f ≠ 0 := by
    rintro rfl
    simp at f1
  have u0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hl, map_eq_zero] at e
    exact f0 e
  rw [← map_pow, valuation_eq_iff_div_mem_and_div_mem W f0 (pow_ne_zero l u0)] at e
  have a := hW.1 _ e.1
  have b := hW.1 _ e.2
  rw [map_div₀, f1, map_pow] at a b
  rw [div_one] at b
  have c : 0 < v u ^ l := pow_pos (v.pos u0) l
  rw [div_le_one c] at a
  exact (pow_eq_one_iff_of_nonneg (v.nonneg u) hl).1 (le_antisymm b a)
theorem valuation_eq_pow_iff_ord_reduction_eq_mul [IsAlgClosed k] {Y : Fn k} {d : Derivation k Y.F Y.F} {r : F → Y.F} (h : IsResidueFieldOf v D L ρ d r) {W : ValuationSubring F} {V : Place k Y.F} (o : ValuationLiesOverPlace v L r W V) {f u : F} (hf : f ∈ L) (hu : u ∈ L)
    (f1 : v f = 1) (u1 : v u = 1) (l : ℕ) : W.valuation f = W.valuation u ^ l ↔ ord V (r f) = l * ord V (r u) := by
  have ul : v (u ^ l) = 1 := by rw [map_pow, u1, one_pow]
  have hul : u ^ l ∈ L := pow_mem hu l
  have f0 : f ≠ 0 := by
    rintro rfl
    simp at f1
  have u0 : u ^ l ≠ 0 := by
    intro e
    rw [e] at ul
    simp at ul
  rw [← map_pow, valuation_eq_iff_div_mem_and_div_mem W f0 u0, o.2 _ (div_mem hf hul) (by rw [map_div₀, f1, ul, div_one]), o.2 _ (div_mem hul hf) (by rw [map_div₀, f1, ul, div_one]), reduction_div_of_abv_eq_one h hf hul f1.le ul, reduction_div_of_abv_eq_one h hul hf ul.le f1,
    ← valuation_eq_pow_iff_ord_eq_mul V (reduction_ne_zero_of_abv_eq_one h hf f1) (reduction_ne_zero_of_abv_eq_one h hu u1), ← map_pow, ← reduction_pow_of_abv_le_one h hu u1.le, valuation_eq_iff_div_mem_and_div_mem V.1 (reduction_ne_zero_of_abv_eq_one h hf f1) (reduction_ne_zero_of_abv_eq_one h hul ul)]
theorem dvd_ord_of_valuation_eq_pow_on_generic_fibre [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (U : Place (Qb p) L) {f : L} (f0 : f ≠ 0) {l : ℕ} (hl : l ≠ 0)
    (H : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ u ∈ L, V.valuation (f : F) = V.valuation u ^ l) : (l : ℤ) ∣ ord U f := by
  obtain ⟨V, hV⟩ := ProPGrothendieck.PadicSimpsonCocycles.exists_valuationSubring_comap_eq₄ (algebraMap L F) U.1
  have mem : ∀ a : L, (a : F) ∈ V ↔ a ∈ U.1 := fun a => by
    rw [← hV]
    rfl
  have pl : IsPlaceTrivialOnConstants (Qb p) V := by
    refine ⟨fun e => U.2.2 ?_, fun x hx => ?_⟩
    · rw [← hV, e]
      rfl
    · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hx.isIntegral))
      exact (mem (algebraMap (Qb p) L c)).2 (U.2.1 c)
  obtain ⟨u, hu, e⟩ := H V pl
  have f0' : (f : F) ≠ 0 := fun e => f0 (Subtype.ext e)
  have u0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hl, map_eq_zero] at e
    exact f0' e
  have u0' : (⟨u, hu⟩ : L) ≠ 0 := fun e => u0 (congrArg Subtype.val e)
  refine ⟨ord U ⟨u, hu⟩, (valuation_eq_pow_iff_ord_eq_mul U f0 u0' l).1 ?_⟩
  rw [← map_pow, valuation_eq_iff_div_mem_and_div_mem V f0' (pow_ne_zero l u0)] at e
  rw [← map_pow, valuation_eq_iff_div_mem_and_div_mem U.1 f0 (pow_ne_zero l u0'), ← mem, ← mem]
  exact e
end
theorem goodLayerClassesUnramified_of_fourPuncturedLine (h1 : CurvesPositiveChar.ReductionBasicStatement) (h2 : CurvesPositiveChar.HS) (h3 : CurvesPositiveChar.ReductionExists) (h4 : CurvesPositiveChar.ReductionPointsAndForms) (h5 : CurvesPositiveChar.ReductionDivisorsAndGenus) (h6 : CurvesPositiveChar.TorsionRank) : GoodLayerClassesUnramified := by
  intro p _ F _ _ v D L p2 na vc g x gn gal dx gd l R lp lne hR
  obtain ⟨⟨k, _, ρ, hρ⟩, hk⟩ := h1 p
  obtain ⟨_, _, hH⟩ := hk k ρ hρ
  obtain ⟨Y, d, r, re⟩ := h3 p F v D L p2 na vc g x gn dx gd.1 k ρ hρ
  have xL : x ∈ L := gd.1.1.1
  have x1 : v x ≤ 1 := gd.1.1.2.1
  have dr : d (r x) = 1 := by rw [(re.1 x xL x xL x1 x1).2.2.2, dx, reduction_map_one re]
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := h2 p k Y d (r x) dr
  obtain ⟨pa, pb, -⟩ := h4 p F v D L p2 na vc g x gn gal dx gd k ρ Y d r K hρ re hK
  obtain ⟨ig, s, -, hs⟩ := h5 p F v D L p2 na vc g x gn gal dx gd k ρ Y d r K hρ re hK
  have : Fact l.Prime := ⟨lp⟩
  have se := h6 p k Y d (r x) dr g t K ig ht hK hH l
  have l0 : l ≠ 0 := lp.ne_zero
  obtain ⟨_, _, _, -⟩ := gn
  refine ⟨fun f fL f1 H => (hR f).2 ⟨f1, fun W hW => ?_⟩, fun f hf => ?_⟩
  · obtain ⟨V, o⟩ := pa W hW
    have f0 : (⟨f, fL⟩ : L) ≠ 0 := fun e => by
      have e' : f = 0 := congrArg Subtype.val e
      rw [e'] at f1
      simp at f1
    have e := (hs (dv (Qb p) (⟨f, fL⟩ : L))).1 ⟨f, fL⟩ f1 (fun U => rfl) V
    have dvd : (l : ℤ) ∣ ord V (r f) := by
      classical
      rw [← e, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.dvd_sum fun U _ => ?_
      rw [Finsupp.single_apply]
      split_ifs
      · exact dvd_ord_of_valuation_eq_pow_on_generic_fibre U f0 l0 H
      · exact dvd_zero _
    obtain ⟨m, hm⟩ := dvd
    obtain ⟨z, z0, hz⟩ := exists_ord_eq V m
    obtain ⟨u, uL, u1, rfl⟩ := re.2.2 z
    have u1' : v u = 1 := le_antisymm u1 (not_lt.1 fun c => z0 (((re.1 u uL u uL u1 u1).2.2.1).2 c))
    exact ⟨u, uL, (valuation_eq_pow_iff_ord_reduction_eq_mul re o fL uL f1 u1' l).2 (by rw [hm, hz])⟩
  · have f1 : ∀ i, v (f i) = 1 := fun i => ((hR _).1 (hf i)).1
    have dd : ∀ i, CurvesPositiveChar.DivisorDivisibleBy k l (r (f i)) := fun i V => by
      obtain ⟨W, o⟩ := pb V
      obtain ⟨u, uL, e⟩ := ((hR _).1 (hf i)).2 W o.1
      exact ⟨_, (valuation_eq_pow_iff_ord_reduction_eq_mul re o (f i).2 uL (f1 i) (abv_eq_one_of_valuation_eq_pow o.1 (f1 i) l0 e) l).1 e⟩
    have ni : ¬ AbsoluteGrothendieck.ClassGroupPTorsion.Ind l fun i => r (f i) := fun c => by
      have := se _ _ c dd
      omega
    rw [AbsoluteGrothendieck.ClassGroupPTorsion.Ind] at ni
    push Not at ni
    obtain ⟨n, ⟨z, hz⟩, i, hi⟩ := ni (fun i => reduction_ne_zero_of_abv_eq_one re (f i).2 (f1 i))
    obtain ⟨h, hL, hv, rfl⟩ := re.2.2 z
    refine ⟨n, ⟨h, hL⟩, ⟨i, hi⟩, ?_⟩
    have pr := reduction_prod_of_abv_le_one re Finset.univ (fun i => (f i : F) ^ n i) (fun i => ⟨pow_mem (f i).2 _, by rw [map_pow, f1, one_pow]⟩)
    have hl1 : v (h ^ l) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (v.nonneg h) hv
    have hlL : h ^ l ∈ L := pow_mem hL l
    have cL : ∏ i, (f i : F) ^ n i - h ^ l ∈ L := sub_mem (prod_mem fun i _ => pow_mem (f i).2 _) hlL
    have c1 : v (∏ i, (f i : F) ^ n i - h ^ l) ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (na _ _).trans (max_le pr.2 ?_)
      rwa [v.map_neg]
    have ad := (re.1 _ cL _ hlL c1 hl1).1
    rw [sub_add_cancel, pr.1, reduction_pow_of_abv_le_one re hL hv, ← hz] at ad
    simp only [fun i => reduction_pow_of_abv_le_one re (f i).2 (f1 i).le (n i)] at ad
    have c0 := ((re.1 _ cL _ cL c1 c1).2.2.1).1 (right_eq_add.1 ad)
    have ce : ((∏ i, f i ^ n i - (⟨h, hL⟩ : L) ^ l : L) : F) = ∏ i, (f i : F) ^ n i - h ^ l := by
      push_cast
      rfl
    rw [ce]
    exact c0
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
