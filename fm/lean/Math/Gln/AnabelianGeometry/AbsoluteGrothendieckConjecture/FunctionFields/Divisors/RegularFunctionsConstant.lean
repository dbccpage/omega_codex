import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors.FiniteSupport

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem res_dlog_eq_ord (V : Place k F) {f : F} (hf : f ≠ 0) : placeResidue V (dx k F f / f) = (ord V f : k) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have ht0 : t ≠ 0 := ht.1
  have hvt : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  have hvu : V.1.valuation (f / t ^ ord V f) = 1 := by
    rw [map_div₀, map_zpow₀, ← ord_spec V ht hf, div_self]
    rw [ord_spec V ht hf]
    exact zpow_ne_zero _ hvt
  have hum : f / t ^ ord V f ∈ V.1 := (V.1.valuation_le_one_iff _).mp hvu.le
  have key := resF_dlog_uniformiser_zpow_mul_unit V ht hum hvu (ord V f)
  have e : t ^ ord V f * (f / t ^ ord V f) = f := by
    field_simp
  rwa [e] at key

theorem sum_ord (f : F) : ∑ᶠ V : Place k F, ord V f = 0 := by
  by_cases hf : f = 0
  · simp [hf, ord_zero]
  have h := finsum_placeResidue_eq_zero (k := k) (F := F) (dx k F f / f)
  rw [finsum_congr (fun V => res_dlog_eq_ord V hf)] at h
  have h2 := (Int.castAddHom k).map_finsum (finite_support_ord₂ (k := k) f)
  simp only [Int.coe_castAddHom] at h2
  exact Int.cast_eq_zero.mp (h2.trans h)

theorem exists_place_liesOver {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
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
    exact ((cutex_val_lt_one_iff B hπ0).1 hπB).2 (by rw [hB]; exact ValuationSubring.mem_top _)
  obtain ⟨V, -, hV⟩ := cut_place_of_fin hp hirr B (fun a ha => hAB ⟨a, ha, rfl⟩) hne
  exact ⟨V, hV⟩

theorem nonempty_place₂ : Nonempty (Place k F) :=
  ⟨(exists_place_liesOver (F := F) Polynomial.monic_X Polynomial.irreducible_X).choose⟩

theorem infinite_place₂ : Infinite (Place k F) := by
  have hinf : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  let g : k → Place k F := fun a => (exists_place_liesOver (F := F) (Polynomial.monic_X_sub_C a)
    (Polynomial.irreducible_X_sub_C a)).choose
  refine Infinite.of_injective g fun a b hab => ?_
  have ha : LiesOver (g a) (X - C a) := (exists_place_liesOver (F := F) (Polynomial.monic_X_sub_C a)
    (Polynomial.irreducible_X_sub_C a)).choose_spec
  have hb : LiesOver (g b) (X - C b) := (exists_place_liesOver (F := F) (Polynomial.monic_X_sub_C b)
    (Polynomial.irreducible_X_sub_C b)).choose_spec
  have hab' : g a = g b := hab
  rw [hab'] at ha
  have := liesOver_unique_thm (g b) (monic_X_sub_C a) (irreducible_X_sub_C a) (monic_X_sub_C b)
    (irreducible_X_sub_C b) ha hb
  have h0 := congrArg (Polynomial.eval 0) this
  simpa using h0

theorem exists_const_of_ord_nonneg {f : F} (h : ∀ V : Place k F, 0 ≤ ord V f) :
    ∃ c : k, f = algebraMap k F c := by
  obtain ⟨V⟩ := nonempty_place₂ (k := k) (F := F)
  obtain ⟨c, hc⟩ := exists_value_thm V ((mem_iff_ord V f).mpr (h V))
  refine ⟨c, ?_⟩
  by_contra hne
  have hg : f - algebraMap k F c ≠ 0 := sub_ne_zero.mpr hne
  have hpos : ∀ W : Place k F, 0 ≤ ord W (f - algebraMap k F c) := by
    intro W
    have h1 : f = 0 ∨ 0 ≤ ord W f := Or.inr (h W)
    have h2 : -algebraMap k F c = 0 ∨ 0 ≤ ord W (-algebraMap k F c) :=
      Or.inr (by rw [ord_neg, ord_const])
    rw [sub_eq_add_neg]
    exact (ord_add_ge W h1 h2).resolve_left (by rw [← sub_eq_add_neg]; exact hg)
  have hV1 : 1 ≤ ord V (f - algebraMap k F c) := ((val_lt_one_iff V _).mp hc).resolve_left hg
  have hs := sum_ord (k := k) (f - algebraMap k F c)
  have hfin := finite_support_ord₂ (k := k) (f - algebraMap k F c)
  rw [finsum_eq_sum _ hfin] at hs
  have hVmem : V ∈ hfin.toFinset := by
    simp only [Set.Finite.mem_toFinset, Function.mem_support]
    omega
  have := Finset.single_le_sum (f := fun W => ord W (f - algebraMap k F c)) (fun W _ => hpos W) hVmem
  simp only at this
  omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
