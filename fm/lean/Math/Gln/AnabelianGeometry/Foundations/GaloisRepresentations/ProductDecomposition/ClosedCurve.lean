import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.TraceFactorization
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.Normalization
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.TestFunctions
noncomputable section
open Classical MvPolynomial Filter TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ClosedCurveOfChart
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ RealPushforwardPurity ProductConstantExtension ProductIrreducibleLimit ArtinSchreierMonodromy LocalSystemNormalization
variable {l : ℕ} [Fact l.Prime] {ka kb K : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K}
omit [Fact l.Prime] in
theorem van {σ : Type} [Finite σ] (hb : Base ka kb l) {Z : Set (σ → kb)} (h : IsFrobeniusStableSet ka Z) (k : Type) [Field k] [Algebra ka k] [Algebra k kb] [IsScalarTower ka k kb] :
    vanishingIdeal k (zeroLocus kb (vanishingIdeal ka Z)) = vanishingIdeal k Z := by
  refine le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le Z)) fun p hp y hy => ?_
  obtain ⟨e, he⟩ := bc (k' := k) hb h
  let f : k ⊗[ka] V ka Z →ₐ[k] kb := Algebra.TensorProduct.lift (Algebra.ofId _ _) (Ideal.Quotient.liftₐ _ (aeval y) hy) fun _ _ => .all _ _
  have : (f.comp e.symm.toAlgHom).comp (Ideal.Quotient.mkₐ k _) = aeval y := by
    ext u
    have : e.symm (Ideal.Quotient.mk _ (X u)) = 1 ⊗ₜ Ideal.Quotient.mk _ (X u) := by
      rw [AlgEquiv.symm_apply_eq, he]; exact (congrArg (Ideal.Quotient.mk _) (map_X _ u)).symm
    simp [this, f]
    exact aeval_X _ _
  rw [← this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
variable (C S) (j : kb →ₐ[ka] Cl K)
def Y0 : Set (Fin C.m → kb) := {y | ∃ n, 1 ≤ n ∧ (fun u => j (y u)) ∈ RationalChartPoints C S n}
def ChartClosedCurve : Set (Fin C.m → kb) := zeroLocus kb (vanishingIdeal ka (Y0 C S j))
variable {C S j}
theorem j_th (h : IsAdmissibleCurveCoordinates C ka S) (y : Fin C.m → kb) (b : ℕ) : (fun u => j (y u ^ Nat.card ka ^ b)) = th C b fun u => j (y u) := by
  ext u; simp [th, h.2.1, pow_mul]
theorem cs : IsZariskiClosedOver ka (ChartClosedCurve C S j) := fun y hy p hp => hy p (le_vanishingIdeal_zeroLocus _ hp)
variable {k A : Type} [Field k] [Algebra ka k] [Algebra k kb] [IsScalarTower ka k kb] [CommRing A] [IsDomain A] [Algebra k A] {t : Fin C.m → A}
theorem iso (h : IsAdmissibleCurveCoordinates C ka S) (hA : PointsAndPlaces l ka C S) (hb : Base ka kb l) [FiniteDimensional ka k] (ht : Algebra.adjoin k (Set.range t) = ⊤) {a : A} (ha : Nice k A a) {c : ℕ} (hc : 1 ≤ c)
    (H : ∀ n, 1 ≤ n → Set.BijOn (fun z u => j (z (t u))) (RationalPointsOfBasicOpen k kb a n) (RationalChartPoints C S (c * n))) : ∃ ε : A ≃ₐ[k] V k (ChartClosedCurve C S j), ∀ y u, pt k y (ε (t u)) = y.1 u := by
  have st : IsFrobeniusStableSet ka (Y0 C S j) := fun y ⟨n, hn, hy⟩ => ⟨n, hn, by
    have := th_mem hA hn hy 1
    rwa [← j_th h, pow_one] at this⟩
  have := ha.2.1
  have e : RingHom.ker (aeval t : MvPolynomial _ k →ₐ[k] A) = vanishingIdeal k (ChartClosedCurve C S j) := by
    rw [ChartClosedCurve, van hb st]
    ext p
    refine ⟨fun hp y ⟨n, hn, hy⟩ => ?_, fun hp => ?_⟩
    · obtain ⟨z, -, hz⟩ := (H n hn).surjOn (mul_comm n c ▸ ((hA.1 n hn).2 _ hy).2.1 c)
      obtain rfl : (fun u => z (t u)) = y := funext fun u => j.injective (congrFun hz u)
      rw [← comp_aeval_apply, show aeval t p = 0 from hp, map_zero]
    · by_contra h0
      obtain ⟨n, hn, z, hz⟩ := ex_pt (CliffordBaseChange.base (ka' := k) hb) (mul_ne_zero ha.1 h0)
      exact ne_of (dvd_mul_left _ a) hz.1 ((comp_aeval_apply t z p).trans
        (hp _ ⟨_, Nat.mul_pos hc hn, (H n hn).mapsTo ⟨ne_of (dvd_mul_right a _) hz.1, hz.2⟩⟩))
  have hs : Function.Surjective (aeval t : MvPolynomial _ k →ₐ[k] A) := by rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  refine ⟨(Ideal.quotientKerAlgEquivOfSurjective hs).symm.trans (Ideal.quotientEquivAlgOfEq k e), fun y u => ?_⟩
  have : (Ideal.quotientKerAlgEquivOfSurjective hs).symm (t u) = Ideal.Quotient.mk _ (X u) := by
    rw [AlgEquiv.symm_apply_eq]; exact (aeval_X t u).symm
  rw [AlgEquiv.trans_apply, this]; exact aeval_X _ u
theorem sys [Fact C.p.Prime] (hp : Pts) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (hA : PointsAndPlaces l ka C S) (hb : Base k kb l) {a : A} (ha : Nice k A a) {c : ℕ} (hc : 1 ≤ c) (i : FractionFieldGaloisGroup A ≃ₜ* ConstantExtensionFixingSubgroup C c)
    (hi : ∀ g, Geo g ↔ (i g : GK K) ∈ barPart C.p (⊤ : Subgroup (GK K))) (H : ∀ n, 1 ≤ n → Set.BijOn (fun z u => j (z (t u))) (RationalPointsOfBasicOpen k kb a n) (RationalChartPoints C S (c * n)))
    (H' : ∀ (z : A →ₐ[k] kb) g, z a ≠ 0 → (Frb z 0 g ↔ ∃ (b : ℕ) (s : _), ValuationLiesOverPoint C s (th C (c * b) fun k => j (z (t k))) ∧ InertAt (i g : GK K) s) ∧
      ∀ n, 1 ≤ n → (Frb z n g ↔ ∃ (b : ℕ) (s : _), ValuationLiesOverPoint C s (th C (c * b) fun k => j (z (t k))) ∧ Fr C.p (i g : GK K) s (C.f * (c * n)) ∧ Rat n z))
    {R : LadicGaloisSystem l A} (h1 : R.IsNormalizedPureSystem k kb a) (h2 : R.IsGeometricallySimple) : ∃ W : Sys C l S, W.c = c ∧ W.Simple ∧ W.Pure ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen k kb a n, W.tr (c * n) (fun u => j (z (t u))) = R.tr n z := by
  let W : Sys C l S := ⟨c, R.d, hc, R.ρ.comp i.symm.toMulEquiv.toMonoidHom, fun u v => (R.cont u v).comp i.symm.continuous, R.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩,
    fun s hs hS g hg => by
      obtain ⟨x, hx⟩ := exists_point_of_below_notMem h hl hs hS
      choose N hN hx' using fun u => (hx.2 u).1
      obtain ⟨z, hz, rfl⟩ := (H (∏ u, N u) (Finset.one_le_prod' fun u _ => hN u)).surjOn (a := x) ⟨⟨s, hx, hS⟩, fun u => by
        obtain ⟨w, hw⟩ := ((Finset.dvd_prod_of_mem N (Finset.mem_univ u)).mul_left c).mul_left C.f
        rw [Fx, hw]; exact GeometricSubgroupClosure.fix_mul (hx' u) w⟩
      exact h1.2.2.1 z hz.1 _ ((H' z (i.symm g) hz.1).1.2 ⟨0, s, by rwa [mul_zero, th_zero], by rwa [i.apply_symm_apply]⟩)⟩
  have e : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen k kb a n, W.ev (c * n) (fun u => j (z (t u))) = R.ev n z := fun n hn z hz => by
    have hx := (H n hn).mapsTo hz
    obtain ⟨s, g, hs, hg⟩ := ex_g h hc (Nat.mul_pos hc hn) (dvd_mul_right c n) hx
    rw [DegreeCharacterDensity.ev_eq h W hx hs g hg, ev_eq hp hb ha h1.2.2.1 hz.1 (((H' z (i.symm g) hz.1).2 n hn).2 ⟨0, s, by rwa [mul_zero, th_zero], by rwa [i.apply_symm_apply], hz.2⟩),
      ← map_inv i.symm]
    rfl
  refine ⟨W, rfl, ⟨h2.1, eq_top_iff.2 (h2.2.ge.trans (Submodule.span_mono ?_))⟩, fun io m x hx y hy => ?_, fun n hn z hz => congrArg Multiset.sum (e n hn z hz)⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨i g, (hi g).1 hg, congrArg (fun g => (R.ρ g).val) (i.symm_apply_apply g)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ev_zero'] at hy
  by_cases hd : c ∣ m
  swap
  · simp [((hA.2.2.2.2 W).1 m hm x hx).2 hd] at hy
  obtain ⟨n, rfl⟩ := hd
  have hn := Nat.pos_of_mul_pos_left hm
  obtain ⟨z, hz, rfl⟩ := (H n hn).surjOn hx
  have := h1.2.2.2 io n hn z hz.1 y (e n hn z hz ▸ hy)
  rw [zero_mul, Real.rpow_zero] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
theorem setup [Fact C.p.Prime] (hp : Pts) (hd : EquidistributionPlaceCorrespondence) (hc : CutE) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (hA : ∀ S', S ⊆ S' → S'.Finite → PointsAndPlaces l ka C S') (hb : Base ka kb l) :
    ∃ (Y : Set (Fin C.m → kb)) (_ : Irr Y), IsZariskiClosedOver ka Y ∧
    (∀ p : Y → Prop, (∀ᶠ y in gen Y, p y) → ∀ S₁ : ValuationSubringSet K, S₁.Finite → ∃ S', S ∪ S₁ ⊆ S' ∧ S'.Finite ∧ ∀ n, 1 ≤ n → ∀ x ∈ RationalChartPoints C S' n, ∃ y : Y, (fun u => j (y.1 u)) = x ∧ p y) ∧
    (∀ S₁ : ValuationSubringSet K, S₁.Finite → ∀ᶠ y in gen Y, ∀ n, 1 ≤ n → Rat n (pt ka y) → (fun u => j (y.1 u)) ∈ RationalChartPoints C S₁ n) ∧
    ∀ (k : Type) [Field k] [Algebra ka k] [Algebra k kb] [IsScalarTower ka k kb] (c : ℕ), 1 ≤ c → Module.finrank ka k = c →
      ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (ε : A ≃ₐ[k] V k Y), Algebra.trdeg k A = 1 ∧ ∀ a₀ : A, a₀ ≠ 0 → ∃ S', S ⊆ S' ∧ S'.Finite ∧
        ∀ R : LadicGaloisSystem l A, R.IsNormalizedPureSystem k kb a₀ → R.IsGeometricallySimple → ∃ W : Sys C l S', W.c = c ∧ W.Simple ∧ W.Pure ∧
          ∀ᶠ y in gen Y, ∀ n, 1 ≤ n → Rat n (pt k y) → W.tr (c * n) (fun u => j (y.1 u)) = R.tr n ((pt k y).comp ε) := by
  have := hb.2.1
  obtain ⟨S₀, v₀, s1, s2, -, s3⟩ := hc ka K C S ∅ 1 h Set.finite_empty (by simp)
  rw [Set.union_empty] at s1
  have h0 := admissibleChart_mono h s1 s2
  have irr : Irr (ChartClosedCurve C S₀ j) := by
    have dm : ∀ (k : IntermediateField ka kb) [FiniteDimensional ka k], (vanishingIdeal k (ChartClosedCurve C S₀ j)).IsPrime := fun k _ => by
      obtain ⟨A, _, _, _, t, i, d1, -, -, -, -, d6⟩ := hd ka kb k K C S j _ h Module.finrank_pos rfl
      obtain ⟨d6, d7, -⟩ := d6 S₀ v₀ _ s1 s2 s3 rfl
      obtain ⟨ε, -⟩ := iso h0 (hA _ s1 s2) hb d1 d6 Module.finrank_pos d7
      exact (Ideal.Quotient.isDomain_iff_prime _).1 ε.symm.toMulEquiv.isDomain
    refine ⟨Set.nonempty_iff_ne_empty.2 fun e => (dm ⊥).ne_top (by rw [e, vanishingIdeal_empty]), fun a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩ => ?_⟩
    let k := IntermediateField.adjoin ka ((a.coeffs ∪ b.coeffs : Finset kb) : Set kb)
    have : FiniteDimensional ka k := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    obtain ⟨a', ha'⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k kb) (x := a)).2 fun x hx => ⟨⟨x, IntermediateField.subset_adjoin _ _ (by simp; exact Or.inl hx)⟩, rfl⟩
    obtain ⟨b', hb'⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k kb) (x := b)).2 fun x hx => ⟨⟨x, IntermediateField.subset_adjoin _ _ (by simp; exact Or.inr hx)⟩, rfl⟩
    have e1 : ∀ z : _ → kb, aeval z a = aeval z a' := fun z => by rw [← aeval_map_algebraMap kb z a', ha']
    have e2 : ∀ z : _ → kb, aeval z b = aeval z b' := fun z => by rw [← aeval_map_algebraMap kb z b', hb']
    by_contra hn
    refine ((dm k).mem_or_mem (x := a') (y := b') fun z hz => ?_).elim (fun h => ha ((e1 x).trans (h x hx))) fun h => hb ((e2 y).trans (h y hy))
    by_contra h1
    rw [map_mul, ← e1, ← e2] at h1
    exact hn ⟨z, hz, mul_ne_zero_iff.1 h1⟩
  obtain ⟨A, _, _, _, t, i, d1, -, -, -, d5, d6⟩ := hd ka kb ka K C S j 1 h le_rfl (Module.finrank_self _)
  obtain ⟨ε, hε⟩ := iso h0 (hA _ s1 s2) hb d1 (d6 S₀ v₀ _ s1 s2 s3 rfl).1 le_rfl (d6 S₀ v₀ _ s1 s2 s3 rfl).2.1
  refine ⟨_, irr, cs, fun p hp S₁ hS => ?_, fun S₁ hS => ?_, fun k _ _ _ _ c hc1 hk => ?_⟩
  · obtain ⟨a, a0, ha⟩ := of_gen hb hp
    obtain ⟨v₁, v1, v2⟩ := d5 (ε.symm a) (by simpa using a0)
    obtain ⟨S', v, t1, t2, t3, t4⟩ := hc ka K C S S₁ v₁ h hS v1
    refine ⟨S', t1, t2, fun n hn x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := ((d6 S' v _ (Set.subset_union_left.trans t1) t2 t4 rfl).2.1 n hn).surjOn (a := x) (by rwa [one_mul])
    obtain ⟨y, hy⟩ := cs.sur (z.comp ε.symm.toAlgHom)
    refine ⟨y, funext fun u => by rw [← hε, hy]; simp, ha y ?_⟩
    rw [hy]; exact ne_of (v2.trans (map_dvd (eval₂Hom _ t) t3)) hz.1
  · obtain ⟨S', v, t1, t2, -, t4⟩ := hc ka K C S S₁ 1 h hS (by simp)
    obtain ⟨d6, d7, -⟩ := d6 S' v _ (Set.subset_union_left.trans t1) t2 t4 rfl
    filter_upwards [gen_ne ((map_ne_zero_iff ε ε.injective).2 d6.1)] with y hy n hn hr
    have := (d7 n hn).mapsTo (x := (pt ka y).comp ε) ⟨hy, fun u => hr _⟩
    rw [one_mul] at this
    simpa [hε] using mem_XQ_of_subset (Set.subset_union_right.trans t1) this
  have : FiniteDimensional ka k := Module.finite_of_finrank_pos (by omega)
  obtain ⟨A, _, _, _, t, i, d1, d2, d3, -, d5, d6⟩ := hd ka kb k K C S j c h hc1 hk
  obtain ⟨ε, hε⟩ := iso h0 (hA _ s1 s2) hb d1 (d6 S₀ v₀ _ s1 s2 s3 rfl).1 hc1 (d6 S₀ v₀ _ s1 s2 s3 rfl).2.1
  refine ⟨A, _, inferInstance, _, ε, d2, fun a₀ a0 => ?_⟩
  obtain ⟨v₁, v1, v2⟩ := d5 a₀ a0
  obtain ⟨S', v, t1, t2, t3, t4⟩ := hc ka K C S ∅ v₁ h Set.finite_empty v1
  rw [Set.union_empty] at t1
  obtain ⟨d6, d7, d8⟩ := d6 S' v _ t1 t2 t4 rfl
  refine ⟨S', t1, t2, fun R r1 r2 => ?_⟩
  obtain ⟨W, w1, w2, w3, w4⟩ := sys hp (admissibleChart_mono h t1 t2) hl (hA _ t1 t2) (CliffordBaseChange.base hb) d6 hc1 i d3 d7 d8 (functionFieldLFunctionRoots_mono_of_dvd (v2.trans (map_dvd (eval₂Hom _ t) t3)) r1) r2
  refine ⟨W, w1, w2, w3, ?_⟩
  filter_upwards [gen_ne ((map_ne_zero_iff ε ε.injective).2 d6.1)] with y hy n hn hr
  simpa [hε] using w4 n hn ((pt k y).comp ε) ⟨hy, fun u => hr _⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ClosedCurveOfChart
