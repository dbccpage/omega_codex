import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.AdeleDefs

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField Classical
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem places_phi_iota (f : k[X]) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) =
      eval₂ (algebraMap k F) (algebraMap (RatFunc k) F RatFunc.X) f := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algebraMap_apply, aeval_def]

theorem places_val_const (V : Place k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have ha : algebraMap k F c ∈ V.1 := V.2.1 c
  have hb : algebraMap k F c⁻¹ ∈ V.1 := V.2.1 c⁻¹
  have hne : algebraMap k F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hu : IsUnit (⟨algebraMap k F c, ha⟩ : V.1) :=
    IsUnit.of_mul_eq_one ⟨algebraMap k F c⁻¹, hb⟩
      (Subtype.ext (by simp [map_inv₀, mul_inv_cancel₀ hne]))
  exact (V.1.valuation_eq_one_iff _).mp hu

theorem places_phi_C (c : k) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (C c)) = algebraMap k F c := by
  rw [places_phi_iota, eval₂_C]

theorem mem_of_not_liesOverInfty (V : Place k F) (hV : ¬ LiesOverInfty V) (f : k[X]) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) ∈ V.1 := by
  have hx : algebraMap (RatFunc k) F RatFunc.X ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff]; exact not_lt.mp hV
  rw [places_phi_iota, eval₂_eq_sum_range]
  exact V.1.toSubring.sum_mem fun i _ => mul_mem (V.2.1 _) (pow_mem hx _)

theorem places_val_infty (V : Place k F) (hV : LiesOverInfty V) {f : k[X]} (hf : f ≠ 0) :
    V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) =
      V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ f.natDegree := by
  have hv : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  have hv0 : V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ f.natDegree ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hv))
  rw [places_phi_iota, eval₂_eq_sum_range, Finset.sum_range_succ]
  have htop : V.1.valuation (algebraMap k F (f.coeff f.natDegree) *
      algebraMap (RatFunc k) F RatFunc.X ^ f.natDegree) =
      V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ f.natDegree := by
    rw [map_mul, map_pow, coeff_natDegree,
      places_val_const V (leadingCoeff_ne_zero.mpr hf), one_mul]
  rw [Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ hv0 fun i hi => ?_
  rw [map_mul, map_pow]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).mpr (V.2.1 _))) ?_
  exact pow_lt_pow_right₀ hv (Finset.mem_range.mp hi)

theorem places_not_liesOver_of_infty (V : Place k F) (hV : LiesOverInfty V) {p : k[X]}
    (hp : p.Monic) (hirr : Irreducible p) : ¬ LiesOver V p := by
  intro h
  have hv : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  have hdeg : p.natDegree ≠ 0 := by
    intro h0
    exact hirr.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hp h0]; exact isUnit_one)
  have := places_val_infty V hV hirr.ne_zero
  unfold LiesOver at h
  rw [this] at h
  exact absurd h (not_lt.mpr (le_of_lt (one_lt_pow₀ hv hdeg)))

theorem place_comap_ne_top (V : Place k F) :
    V.1.comap (algebraMap (RatFunc k) F) ≠ ⊤ := by
  intro h
  apply V.2.2
  rw [eq_top_iff]
  intro a _
  have hR : ∀ r : RatFunc k, algebraMap (RatFunc k) F r ∈ V.1 := fun r => by
    rw [← ValuationSubring.mem_comap, h]; exact ValuationSubring.mem_top _
  exact places_mem_of_isIntegral V.1 (algebraMap (RatFunc k) F) hR
    (Algebra.IsIntegral.isIntegral (R := RatFunc k) a)

theorem places_val_le_one (V : Place k F) (hV : ¬ LiesOverInfty V) (f : k[X]) :
    V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) ≤ 1 :=
  (V.1.valuation_le_one_iff _).mpr (mem_of_not_liesOverInfty V hV f)

theorem places_exists_lt (V : Place k F) (hV : ¬ LiesOverInfty V) :
    ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p := by
  by_contra hno
  push Not at hno
  have hall : ∀ f : k[X], f ≠ 0 →
      V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) = 1 := by
    intro f
    induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact absurd rfl h
    | h₂ u hu =>
      intro _
      obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
      rw [places_phi_C]
      exact places_val_const V hc.ne_zero
    | h₃ a q ha hq ih =>
      intro _
      rw [map_mul, map_mul, map_mul, ih ha, mul_one]
      have hq0 : q ≠ 0 := hq.ne_zero
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      have hm : (q * C q.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hq0
      have hi : Irreducible (q * C q.leadingCoeff⁻¹) :=
        (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc)))).mpr
          hq.irreducible
      have h1 := hno _ hm hi
      unfold LiesOver at h1
      have hq' : q = (q * C q.leadingCoeff⁻¹) * C q.leadingCoeff := by
        rw [mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]
      rw [hq', map_mul, map_mul, map_mul, places_phi_C, places_val_const V hlc, mul_one]
      exact le_antisymm (places_val_le_one V hV _) (not_lt.mp h1)
  apply place_comap_ne_top V
  rw [eq_top_iff]
  intro g _
  rw [ValuationSubring.mem_comap]
  apply (V.1.valuation_le_one_iff _).mp
  have hg : algebraMap (RatFunc k) F g =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  rw [hg, map_div₀, hall _ g.denom_ne_zero, div_one]
  exact places_val_le_one V hV _

theorem places_lt_iff_dvd (V : Place k F) {p : k[X]} (hirr : Irreducible p)
    (hpV : LiesOver V p) (hV : ¬ LiesOverInfty V) (f : k[X]) :
    V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) < 1 ↔ p ∣ f := by
  constructor
  · intro hf
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).mpr hnd
    have h1 := congrArg (fun t => V.1.valuation (algebraMap (RatFunc k) F
      (algebraMap k[X] (RatFunc k) t))) hab
    simp only [map_add, map_mul, map_one] at h1
    have hlt : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) a) *
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) +
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) b) *
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) < 1 := by
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (places_val_le_one V hV a)) hpV
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (places_val_le_one V hV b)) hf
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (places_val_le_one V hV q)) hpV

theorem places_not_infty_of_liesOver (V : Place k F) {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) (h : LiesOver V p) : ¬ LiesOverInfty V :=
  fun hV => places_not_liesOver_of_infty V hV hp hirr h

theorem liesOverInfty_iff_thm (V : Place k F) :
    LiesOverInfty V ↔ ¬ ∃ p : k[X], p.Monic ∧ Irreducible p ∧ LiesOver V p := by
  constructor
  · rintro hV ⟨p, hp, hirr, h⟩
    exact places_not_liesOver_of_infty V hV hp hirr h
  · intro h
    by_contra hV
    exact h (places_exists_lt V hV)

theorem liesOver_unique_thm (V : Place k F) {p q : k[X]} (hp : p.Monic) (hpi : Irreducible p)
    (hq : q.Monic) (hqi : Irreducible q) (h1 : LiesOver V p) (h2 : LiesOver V q) : p = q := by
  have hV := places_not_infty_of_liesOver V hp hpi h1
  have hd : p ∣ q := (places_lt_iff_dvd V hpi h1 hV q).mp h2
  exact eq_of_monic_of_associated hp hq (hpi.associated_of_dvd hqi hd)
theorem mem_of_liesOver {V : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) {g : RatFunc k} (hg : ¬ p ∣ g.denom) : algebraMap (RatFunc k) F g ∈ V.1 := by
  have hI := places_not_infty_of_liesOver V hp hirr hV
  apply (V.1.valuation_le_one_iff _).mp
  have hg' : algebraMap (RatFunc k) F g =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  have hd : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom)) = 1 :=
    le_antisymm (places_val_le_one V hI _)
      (not_lt.mp fun h => hg ((places_lt_iff_dvd V hirr hV hI _).mp h))
  rw [hg', map_div₀, hd, div_one]
  exact places_val_le_one V hI _

theorem places_not_mem_of_dvd {V : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) {g : RatFunc k} (hg : p ∣ g.denom) :
    algebraMap (RatFunc k) F g ∉ V.1 := by
  have hI := places_not_infty_of_liesOver V hp hirr hV
  rw [← V.1.valuation_le_one_iff, not_le]
  have hg' : algebraMap (RatFunc k) F g =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  have hn : ¬ p ∣ g.num := fun h =>
    hirr.not_isUnit ((RatFunc.isCoprime_num_denom g).isUnit_of_dvd' h hg)
  have hnum : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num)) = 1 :=
    le_antisymm (places_val_le_one V hI _)
      (not_lt.mp fun h => hn ((places_lt_iff_dvd V hirr hV hI _).mp h))
  have hden : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom)) < 1 :=
    (places_lt_iff_dvd V hirr hV hI _).mpr hg
  have hne : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) ≠ 0 := by
    rw [_root_.map_ne_zero]; exact RatFunc.algebraMap_ne_zero g.denom_ne_zero
  have hpos : 0 < V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hne)
  rw [hg', map_div₀, hnum, one_div]
  exact (one_lt_inv₀ hpos).mpr hden

theorem places_mem_iff_liesOver {V : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) (g : RatFunc k) :
    algebraMap (RatFunc k) F g ∈ V.1 ↔ ¬ p ∣ g.denom :=
  ⟨fun h hd => places_not_mem_of_dvd hp hirr hV hd h, mem_of_liesOver hp hirr hV⟩

theorem comap_eq_of_liesOver {V W : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) (hW : LiesOver W p) :
    V.1.comap (algebraMap (RatFunc k) F) = W.1.comap (algebraMap (RatFunc k) F) := by
  ext g
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, places_mem_iff_liesOver hp hirr hV,
    places_mem_iff_liesOver hp hirr hW]

theorem liesOver_of_comap_eq {V W : Place k F} {p : k[X]} (hV : LiesOver V p)
    (h : W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F)) :
    LiesOver W p := by
  have key : ∀ g : RatFunc k, algebraMap (RatFunc k) F g ∈ W.1 ↔ algebraMap (RatFunc k) F g ∈ V.1 :=
    fun g => by rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, h]
  unfold LiesOver at hV ⊢
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hV ⊢
  rcases hV with h0 | hinv
  · exact Or.inl h0
  · right
    rw [← map_inv₀] at hinv ⊢
    rwa [key]

theorem places_mem_iff_infty {V : Place k F} (hV : LiesOverInfty V) (g : RatFunc k) :
    algebraMap (RatFunc k) F g ∈ V.1 ↔ g.num.natDegree ≤ g.denom.natDegree := by
  by_cases hg0 : g = 0
  · subst hg0
    simp only [map_zero, RatFunc.num_zero, natDegree_zero, zero_le, iff_true]
    exact V.1.zero_mem
  have hv : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  have hg' : algebraMap (RatFunc k) F g =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) /
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  rw [← V.1.valuation_le_one_iff, hg', map_div₀,
    places_val_infty V hV (RatFunc.num_ne_zero hg0), places_val_infty V hV g.denom_ne_zero,
    div_le_one₀ (pow_pos (lt_trans zero_lt_one hv) _), pow_le_pow_iff_right₀ hv]

theorem mem_of_liesOverInfty {V : Place k F} (hV : LiesOverInfty V) {g : RatFunc k}
    (hg : g.num.natDegree ≤ g.denom.natDegree) : algebraMap (RatFunc k) F g ∈ V.1 :=
  (places_mem_iff_infty hV g).mpr hg

theorem comap_eq_of_liesOverInfty {V W : Place k F} (hV : LiesOverInfty V)
    (hW : LiesOverInfty W) :
    V.1.comap (algebraMap (RatFunc k) F) = W.1.comap (algebraMap (RatFunc k) F) := by
  ext g
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, places_mem_iff_infty hV,
    places_mem_iff_infty hW]


end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
