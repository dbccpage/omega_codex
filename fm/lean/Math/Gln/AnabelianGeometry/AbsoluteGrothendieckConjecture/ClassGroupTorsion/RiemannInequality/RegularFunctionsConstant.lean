import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Order

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField Classical
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem finite_liesOver_thm {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
    {V : Place k F | LiesOver V p}.Finite := by
  rcases Set.eq_empty_or_nonempty {V : Place k F | LiesOver V p} with h | ⟨V, hV⟩
  · rw [h]; exact Set.finite_empty
  · exact (cutex_finite_comap V).subset fun W hW => comap_eq_of_liesOver hp hirr hW hV

theorem finite_liesOverInfty_thm : {V : Place k F | LiesOverInfty V}.Finite := by
  rcases Set.eq_empty_or_nonempty {V : Place k F | LiesOverInfty V} with h | ⟨V, hV⟩
  · rw [h]; exact Set.finite_empty
  · exact (cutex_finite_comap V).subset fun W hW => comap_eq_of_liesOverInfty hW hV

theorem p1_monic_of_mem {B p : k[X]} (hp : p ∈ UniqueFactorizationMonoid.normalizedFactors B) : p.Monic := by
  have h0 : p ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp).ne_zero
  have := Polynomial.monic_normalize h0
  rwa [UniqueFactorizationMonoid.normalize_normalized_factor p hp] at this

theorem thm_mem_normalizedFactors {p B : k[X]} (hp : p.Monic) (hirr : Irreducible p) (hB : B ≠ 0)
    (h : p ∣ B) : p ∈ UniqueFactorizationMonoid.normalizedFactors B := by
  obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hB hirr h
  rwa [Polynomial.eq_of_monic_of_associated hp (p1_monic_of_mem hq) hpq]

variable (k) in
def thmDen (f : F) : k[X] :=
  ∏ i ∈ Finset.range (minpoly (RatFunc k) f).natDegree, ((minpoly (RatFunc k) f).coeff i).denom

theorem thmDen_ne_zero (f : F) : thmDen k f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => RatFunc.denom_ne_zero _

theorem thm_mem_of_not_dvd {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (f : F)
    (hd : ¬ p ∣ thmDen k f) (W : Place k F) (hW : LiesOver W p) : f ∈ W.1 := by
  set m := minpoly (RatFunc k) f with hm
  have hmon : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral f)
  set T := (cutFin p hirr.prime).toSubring
  have hc : (m.coeffs : Set (RatFunc k)) ⊆ T := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    show ¬ p ∣ (m.coeff n).denom
    rcases lt_or_eq_of_le (Polynomial.le_natDegree_of_mem_supp n hn) with hlt | heq
    · intro hpd
      exact hd (hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlt)))
    · rw [heq, hmon.coeff_natDegree, RatFunc.denom_one]
      exact hirr.not_isUnit ∘ isUnit_of_dvd_one
  refine places_mem_of_isIntegral W.1 ((algebraMap (RatFunc k) F).comp T.subtype)
    (fun r => mem_of_liesOver hp hirr hW r.2) ?_
  refine ⟨m.toSubring T hc, (Polynomial.monic_toSubring _ _ _).mpr hmon, ?_⟩
  rw [← Polynomial.eval₂_map, Polynomial.map_toSubring]
  simpa [Polynomial.aeval_def] using minpoly.aeval (RatFunc k) f

theorem finite_setOf_poles₃ (z : F) : {V : Place k F | z ∉ V.1}.Finite := by
  classical
  let T := (UniqueFactorizationMonoid.normalizedFactors (thmDen k z)).toFinset
  have hT : ∀ p ∈ T, p.Monic ∧ Irreducible p := fun p hp => by
    have hp' := Multiset.mem_toFinset.mp hp
    exact ⟨p1_monic_of_mem hp', UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp'⟩
  refine ((finite_liesOverInfty_thm (k := k) (F := F)).union
    (Set.Finite.biUnion T.finite_toSet fun p hp =>
      finite_liesOver_thm (F := F) (hT p hp).1 (hT p hp).2)).subset ?_
  intro V hV
  by_cases hinf : LiesOverInfty V
  · exact Or.inl hinf
  · right
    obtain ⟨p, hp, hirr, hVp⟩ := places_exists_lt V hinf
    have hd : p ∣ thmDen k z := by
      by_contra hd
      exact hV (thm_mem_of_not_dvd hp hirr z hd V hVp)
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      (thm_mem_normalizedFactors hp hirr (thmDen_ne_zero z) hd))) hVp

theorem finite_support_ord₃ (f : F) : (Function.support fun V : Place k F => ord V f).Finite := by
  by_cases hf : f = 0
  · convert Set.finite_empty
    ext V
    simp [hf, ord_zero]
  refine ((finite_setOf_poles₃ f).union (finite_setOf_poles₃ f⁻¹)).subset ?_
  intro V hV
  have hV' : ord V f ≠ 0 := hV
  rcases lt_or_gt_of_ne hV' with h | h
  · left
    intro hm
    exact absurd ((mem_iff_ord V f).mp hm) (not_le.mpr h)
  · right
    intro hm
    have := (mem_iff_ord V f⁻¹).mp hm
    rw [ord_inv] at this
    omega

theorem exists_zero {w : F} (hw : Transcendental k w) : ∃ V : Place k F, V.1.valuation w < 1 := by
  let A : Subring F := (Algebra.adjoin k {w}).toSubring
  have hwA : w ∈ A := Algebra.self_mem_adjoin_singleton k w
  have hw0 : w ≠ 0 := by rintro rfl; exact hw isAlgebraic_zero
  have hI : Ideal.span {(⟨w, hwA⟩ : A)} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨b, hb⟩ := htop.exists_right_inv
    have h1 : w * (b : F) = 1 := congrArg Subtype.val hb
    have hb2 : (b : F) ∈ Algebra.adjoin k {w} := b.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb2
    obtain ⟨q, hq⟩ := hb2
    have h2 : aeval w (X * q - 1) = 0 := by
      rw [map_sub, map_mul, aeval_X, map_one]
      have : aeval w q = (b : F) := hq
      rw [this, h1, sub_self]
    have h3 := congrArg (fun r : k[X] => r.coeff 0) (transcendental_iff.1 hw _ h2)
    simp at h3
  obtain ⟨B, hAB, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hB : B.valuation w < 1 :=
    (ValuationSubring.mem_nonunits_iff _).1 (hnon ⟨⟨w, hwA⟩, Ideal.subset_span rfl, rfl⟩)
  refine ⟨⟨B, fun c => hAB (Subalgebra.algebraMap_mem (Algebra.adjoin k {w}) c), fun h => ?_⟩, hB⟩
  exact ((cutex_val_lt_one_iff B hw0).1 hB).2 (by rw [h]; exact ValuationSubring.mem_top _)

theorem trans_X : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2 (RatFunc.transcendental_X (K := k))

theorem nonempty_place₃ : Nonempty (Place k F) := ⟨(exists_zero (trans_X (k := k) (F := F))).choose⟩

theorem infinite_place₃ : Infinite (Place k F) := by
  have ht : ∀ a : k, Transcendental k (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F a) := fun a h =>
    trans_X (k := k) (F := F) (by simpa using h.add (isAlgebraic_algebraMap a))
  choose g hg using fun a : k => exists_zero (ht a)
  refine Infinite.of_injective g fun a b hab => ?_
  by_contra hne
  have h1 := hg a
  have h2 := hg b
  rw [← hab] at h2
  have h3 := Valuation.map_sub_lt _ h2 h1
  rw [sub_sub_sub_cancel_left, ← map_sub, places_val_const _ (sub_ne_zero.mpr hne)] at h3
  exact lt_irrefl _ h3

theorem exists_eq_algebraMap_of_ord_nonneg {f : F} (h : ∀ V : Place k F, 0 ≤ ord V f) :
    ∃ c : k, f = algebraMap k F c := by
  refine const_of_algebraic ?_
  by_contra ht
  have hf0 : f ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  obtain ⟨V, hV⟩ := exists_zero (k := k) (w := f⁻¹) fun hi => ht (by simpa using hi.inv)
  have h1 := ((val_lt_one_iff V _).1 hV).resolve_left (inv_ne_zero hf0)
  rw [ord_inv] at h1
  have := h V
  omega

end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
