import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.CutoffIndependence

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem constExt_eq_ratMap_thm (k k' : Type*) [Field k] [Field k'] [CharZero k] [Algebra k k']
    (g : RatFunc k) : constExt k k' g = ratMap k' g := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [constExt, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  rfl

theorem ext_constExt_C (k k' : Type*) [Field k] [Field k'] [Algebra k k'] (c : k) :
    constExt k k' (algebraMap k (RatFunc k) c) = algebraMap k' (RatFunc k') (algebraMap k k' c) := by
  have h : algebraMap k (RatFunc k) c =
      algebraMap k[X] (RatFunc k) (Polynomial.C c) / algebraMap k[X] (RatFunc k) 1 := by
    rw [map_one, div_one]
    rfl
  rw [h, constExt, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div,
    Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_one, map_one, div_one]
  rfl

theorem isConstExt_ratFunc_thm (k k' : Type*) [Field k] [Field k'] [CharZero k] [CharZero k']
    [Algebra k k'] [IsAlgClosed k] :
    IsConstExt k k' (F := RatFunc k) (F' := RatFunc k') (constExt k k') where
  base g := by rw [Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  const c := ext_constExt_C k k' c
  deg := by rw [Module.finrank_self, Module.finrank_self]

theorem ext_val_lt_one_iff {L : Type*} [Field L] (A : ValuationSubring L) {x : L} (hx : x ≠ 0) :
    A.valuation x < 1 ↔ x⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]

theorem ext_val_le_iff {L : Type*} [Field L] (A : ValuationSubring L) {y : L} (hy : y ≠ 0)
    (x : L) : A.valuation x ≤ A.valuation y ↔ x / y ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))]

section ConstExt

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem ext_mem_over {ι : F →+* F'} {V' : Place k' F'} {V : Place k F} (h : Over ι V' V)
    (f : F) : ι f ∈ V'.1 ↔ f ∈ V.1 := by
  have h' : V'.1.comap ι = V.1 := h
  rw [← h', ValuationSubring.mem_comap]

theorem valuation_lt_one_over_thm {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    {V : Place k F} (h : Over ι V' V) (f : F) :
    V'.1.valuation (ι f) < 1 ↔ V.1.valuation f < 1 := by
  by_cases hf : f = 0
  · subst hf
    simp
  rw [ext_val_lt_one_iff _ ((map_ne_zero ι).2 hf), ext_val_lt_one_iff _ hf, ← map_inv₀,
    ext_mem_over h]

theorem valuation_le_pow_over_thm {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'}
    {V : Place k F} (h : Over ι V' V) {t : F} (ht : IsUnif V t) (f : F) (n : ℕ) :
    V'.1.valuation (ι f) ≤ V'.1.valuation (ι t) ^ n ↔ V.1.valuation f ≤ V.1.valuation t ^ n := by
  have htn : t ^ n ≠ 0 := pow_ne_zero n ht.1
  rw [← map_pow, ← map_pow, ← map_pow, ext_val_le_iff _ ((map_ne_zero ι).2 htn),
    ext_val_le_iff _ htn, ← map_div₀, ext_mem_over h]

end ConstExt

section Exist

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem ext_exists_liesOver {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
    ∃ V : Place k F, LiesOver V p := by
  let A : Subring F := (cutFin p hirr.prime).toSubring.map (algebraMap (RatFunc k) F)
  let π : F := algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)
  have hπA : π ∈ A := ⟨_, cutFin_algebraMap _ p, rfl⟩
  let πA : A := ⟨π, hπA⟩
  have hI : Ideal.span {πA} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨b, hb⟩ := htop.exists_right_inv
    obtain ⟨g, hg, hgb⟩ := b.2
    have h1 : π * (b : F) = 1 := congrArg Subtype.val hb
    rw [← hgb] at h1
    have h2 : algebraMap k[X] (RatFunc k) p * g = 1 :=
      (algebraMap (RatFunc k) F).injective (by rw [map_mul, map_one]; exact h1)
    have hd : algebraMap k[X] (RatFunc k) g.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 g.denom_ne_zero
    have e : g * algebraMap k[X] (RatFunc k) g.denom = algebraMap k[X] (RatFunc k) g.num := by
      rw [eq_comm, ← div_eq_iff hd]
      exact RatFunc.num_div_denom g
    have h3 : algebraMap k[X] (RatFunc k) (p * g.num) = algebraMap k[X] (RatFunc k) g.denom := by
      rw [map_mul, ← e, ← mul_assoc, h2, one_mul]
    exact hg (Dvd.intro _ (IsFractionRing.injective k[X] (RatFunc k) h3))
  obtain ⟨B, hAB, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hπB : B.valuation π < 1 :=
    (ValuationSubring.mem_nonunits_iff _).1 (hnon ⟨πA, Ideal.subset_span rfl, rfl⟩)
  have hπ0 : π ≠ 0 :=
    (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2
      hirr.ne_zero)
  have hne : B ≠ ⊤ := by
    intro hB
    apply (ext_val_lt_one_iff B hπ0).1 hπB
    rw [hB]
    exact ValuationSubring.mem_top _
  obtain ⟨V, -, hV⟩ := cut_place_of_fin hp hirr B (fun a ha => hAB ⟨a, ha, rfl⟩) hne
  exact ⟨V, hV⟩

end Exist

section ConstExt2

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem exists_not_over_thm {ι : F →+* F'} (hι : IsConstExt k k' ι) {s : k'}
    (hs : Transcendental k s) :
    ∃ V' : Place k' F', ∀ V : Place k F, ¬ Over ι V' V := by
  have hp : (X - C s : k'[X]).Monic := monic_X_sub_C s
  have hirr : Irreducible (X - C s : k'[X]) := irreducible_X_sub_C s
  obtain ⟨V', hV'⟩ := ext_exists_liesOver (F := F') hp hirr
  refine ⟨V', fun V hV => V.2.2 ?_⟩
  have hinf := places_not_infty_of_liesOver V' hp hirr hV'
  apply cut_eq_top (k := k) V.1
  intro g
  rw [← ext_mem_over hV, hι.base, constExt_eq_ratMap_thm, ratMap, map_div₀, div_eq_mul_inv]
  have hD : ¬ (X - C s) ∣ g.denom.map (algebraMap k k') := by
    rw [dvd_iff_isRoot, IsRoot, eval_map, ← aeval_def]
    intro h0
    exact hs ⟨g.denom, g.denom_ne_zero, h0⟩
  have hv1 : V'.1.valuation (algebraMap (RatFunc k') F'
      (algebraMap k'[X] (RatFunc k') (g.denom.map (algebraMap k k')))) = 1 :=
    le_antisymm (places_val_le_one V' hinf _)
      (not_lt.1 fun h => hD ((places_lt_iff_dvd V' hirr hV' hinf _).1 h))
  have hinv : (algebraMap (RatFunc k') F'
      (algebraMap k'[X] (RatFunc k') (g.denom.map (algebraMap k k'))))⁻¹ ∈ V'.1 := by
    rw [← V'.1.valuation_le_one_iff, map_inv₀, hv1, inv_one]
  exact V'.1.mul_mem _ _ (mem_of_not_liesOverInfty V' hinf _) hinv

end ConstExt2

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
