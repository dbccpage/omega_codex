import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
open Function Polynomial

open AnabelianReciprocityLaw.Layers.Places Filter
open scoped Pointwise

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k[X] Ω] {V W : ValuationSubring Ω}

variable (Ω) in
def coordinate : Option k → Ω
  | none => (algebraMap k[X] Ω X)⁻¹
  | some z => algebraMap k[X] Ω (X - C z)

structure LiesOver (V : ValuationSubring Ω) (z : Option k) : Prop where
  constants : ∀ c, algebraMap k[X] Ω (C c) ∈ V
  vanishes : V.valuation (coordinate Ω z) < 1

theorem LiesOver.mem {z : k} (h : LiesOver V (some z)) (p : k[X]) : algebraMap k[X] Ω p ∈ V := by
  have hX : algebraMap k[X] Ω X ∈ V := by
    simpa [coordinate] using add_mem (V.mem_of_valuation_le_one _ h.vanishes.le) (h.constants z)
  induction p using Polynomial.induction_on with
  | C c => exact h.constants c
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n c _ => simpa using mul_mem (h.constants c) (pow_mem hX (n + 1))

theorem LiesOver.valuation_sub_eval {z : k} (h : LiesOver V (some z)) (p : k[X]) :
    V.valuation (algebraMap k[X] Ω (p - C (p.eval z))) < 1 := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := z) (p := p)
  rw [hq, map_mul]
  exact valuation_mul_lt_one h.vanishes (h.mem q)

theorem LiesOver.valuation_lt_one {z : k} (h : LiesOver V (some z)) (p : k[X]) :
    V.valuation (algebraMap k[X] Ω p) < 1 ↔ p.eval z = 0 := by
  refine ⟨fun hp => by_contra fun hz => ?_, fun hz => by simpa [hz] using h.valuation_sub_eval p⟩
  have := valuation_mul_lt_one (V.valuation.map_sub_lt hp (h.valuation_sub_eval p))
    (h.constants (p.eval z)⁻¹)
  rw [← map_sub, sub_sub_cancel, ← map_mul, ← map_mul, mul_inv_cancel₀ hz] at this
  simp at this

theorem LiesOver.mem_of_isIntegral {z : k} (h : LiesOver V (some z)) {x : Ω} (hx : IsIntegral k[X] x) :
    x ∈ V := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 <|
    hx.map_of_comp_eq ((algebraMap k[X] Ω).codRestrict V h.mem) (.id Ω) rfl
  exact y.2

variable [Algebra (RatFunc k) Ω]

variable (k) in
def inertiaAt (V : ValuationSubring Ω) : Set (Ω ≃ₐ[RatFunc k] Ω) :=
  {γ | ∀ x ∈ V, V.valuation (γ x - x) < 1}

variable (Ω) in
def inertiaOff (S : Set (Option k)) : Subgroup (Ω ≃ₐ[RatFunc k] Ω) :=
  (Subgroup.closure {γ | ∃ z ∉ S, ∃ V, LiesOver V z ∧ γ ∈ inertiaAt k V}).topologicalClosure

omit [Algebra k[X] Ω] in
theorem inertiaAt_smul (δ : Ω ≃ₐ[RatFunc k] Ω) :
    inertiaAt k (δ • V) = (δ * · * δ⁻¹) '' inertiaAt k V := by
  refine Set.ext ((MulAut.conj δ).surjective.forall.2 fun γ => ?_)
  refine .trans (δ.surjective.forall.trans ?_) (MulAut.conj δ).injective.mem_set_image.symm
  simp [inertiaAt, mem_smul_iff, valuation_smul_lt_one_iff]

theorem inertiaAt_subset_inertiaOff {S : Set (Option k)} {z} (hz : z ∉ S) (h : LiesOver V z) :
    inertiaAt k V ⊆ inertiaOff Ω S :=
  fun _ hγ => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨z, hz, V, h, hγ⟩)

theorem inertiaOff_le {S : Set (Option k)} {H : Subgroup (Ω ≃ₐ[RatFunc k] Ω)}
    (hH : IsClosed (H : Set (Ω ≃ₐ[RatFunc k] Ω)))
    (h : ∀ z ∉ S, ∀ V : ValuationSubring Ω, LiesOver V z → inertiaAt k V ⊆ H) : inertiaOff Ω S ≤ H :=
  Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun _ ⟨z, hz, V, hV, hγ⟩ => h z hz V hV hγ) hH

variable [IsScalarTower k[X] (RatFunc k) Ω]

theorem algebraMap_injective : Injective (algebraMap k[X] Ω) :=
  algebraMap_injective_of_field_isFractionRing k[X] Ω (RatFunc k) Ω

@[simp] theorem apply_algebraMap (γ : Ω ≃ₐ[RatFunc k] Ω) (p : k[X]) :
    γ (algebraMap k[X] Ω p) = algebraMap k[X] Ω p := (γ.restrictScalars k[X]).commutes p

theorem coordinate_ne_zero : ∀ z : Option k, coordinate Ω z ≠ 0
  | none => inv_ne_zero ((map_ne_zero_iff _ algebraMap_injective).2 X_ne_zero)
  | some z => (map_ne_zero_iff _ algebraMap_injective).2 (X_sub_C_ne_zero z)

theorem LiesOver.ne_top {z : Option k} (h : LiesOver V z) : V ≠ ⊤ := by
  rintro rfl
  simpa [valuation_lt_one_iff, coordinate_ne_zero] using h.vanishes

theorem LiesOver.smul {z : Option k} (h : LiesOver V z) (δ : Ω ≃ₐ[RatFunc k] Ω) : LiesOver (δ • V) z :=
  ⟨by simpa [mem_smul_iff] using h.constants,
    by cases z <;> rw [valuation_smul_lt_one_iff] <;> simpa [coordinate] using h.vanishes⟩

theorem exists_liesOver (z : Option k) : ∃ V : ValuationSubring Ω, LiesOver V z := by
  classical
  have key (v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)))
      (hc : ∀ c : k, v (algebraMap k[X] _ (C c)) ≤ 1) (hz : v (coordinate (RatFunc k) z) < 1) :
      ∃ V : ValuationSubring Ω, LiesOver V z := by
    obtain ⟨V, hV⟩ := exists_comap_eq (algebraMap (RatFunc k) Ω) v.valuationSubring
    refine ⟨V, fun c => IsScalarTower.algebraMap_apply k[X] (RatFunc k) Ω _ ▸ hV.ge (hc c), ?_⟩
    rw [v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one, ← hV, valuation_comap_lt_one_iff] at hz
    cases z <;> simpa only [coordinate, map_inv₀, ← IsScalarTower.algebraMap_apply] using hz
  cases z with
  | none =>
    refine key (RatFunc.inftyValuation k) (fun c => ?_) ?_
    · by_cases hc : c = 0 <;> simp [hc]
    · rw [coordinate, RatFunc.algebraMap_X, map_inv₀, RatFunc.inftyValuation.X]
      decide
  | some z =>
    let p : IsDedekindDomain.HeightOneSpectrum k[X] := .ofPrime (Ideal.prime_span_singleton_iff.2 (prime_X_sub_C z))
    exact key (p.valuation _) (fun c => p.valuation_le_one _)
      ((p.valuation_lt_one_iff_mem _).2 (Ideal.mem_span_singleton_self _))

variable [Algebra.IsAlgebraic (RatFunc k) Ω]

theorem exists_point [IsAlgClosed k] (hV : V ≠ ⊤) (hc : ∀ c, algebraMap k[X] Ω (C c) ∈ V) :
    ∃ z : Option k, LiesOver V z := by
  by_contra! h
  have hinv (z : Option k) : (coordinate Ω z)⁻¹ ∈ V :=
    by_contra fun hz => h z ⟨hc, (valuation_lt_one_iff ..).2 (.inr hz)⟩
  have key (p : k[X]) : algebraMap k[X] Ω p ∈ V ∧ (algebraMap k[X] Ω p)⁻¹ ∈ V := by
    refine Submonoid.closure_induction ?_ (by simp) (fun p q _ _ hp hq => ?_) (IsAlgClosed.splits p)
    · rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨hc c, (congrArg (· ∈ V) (map_inv₀ ((algebraMap k[X] Ω).comp C) c)).mp (hc c⁻¹)⟩
      · simpa [coordinate] using And.intro (add_mem (hinv none) (hc c)) (hinv (some (-c)))
    · simpa using ⟨mul_mem hp.1 hq.1, mul_mem hq.2 hp.2⟩
  refine hV (top_unique fun x _ => mem_of_isAlgebraic (F := RatFunc k) (fun f => ?_)
    (Algebra.IsAlgebraic.isAlgebraic x))
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective k[X] f
  simpa [div_eq_mul_inv, ← IsScalarTower.algebraMap_apply] using mul_mem (key p).1 (key q).2

theorem eventually_mem (x : Ω) : ∀ᶠ z : k in cofinite, ∀ V, LiesOver V (some z) → x ∈ V := by
  obtain ⟨p, hp, hx⟩ := ((IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) Ω).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  filter_upwards [p.roots.finite_toSet.eventually_cofinite_notMem] with z hz V hV
  have hz : p.eval z ≠ 0 := mt (mem_roots hp).2 hz
  obtain ⟨h₀, h₁⟩ := not_or.1 (mt ((valuation_lt_one_iff ..).symm.trans (hV.valuation_lt_one p)).1 hz)
  simpa [Algebra.smul_def, h₀] using mul_mem (not_not.1 h₁) (hV.mem_of_isIntegral hx)

theorem eventually_fixed (x : Ω) :
    ∀ᶠ z : k in cofinite, ∀ V, LiesOver V (some z) → ∀ γ ∈ inertiaAt k V, γ x = x := by
  filter_upwards [eventually_mem x, ((minpoly (RatFunc k) x).rootSet_finite Ω).eventually_all.2
    fun y _ => eventually_mem (k := k) (y - x)⁻¹] with z hx hy V hV γ hγ
  refine sub_eq_zero.1 (((valuation_lt_one_iff ..).1 (hγ x (hx V hV))).resolve_right
    (not_not.2 (hy _ ?_ V hV)))
  exact mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), minpoly.aeval_algHom _ γ.toAlgHom x⟩

class RiemannLine : Prop where
  presentation : ∀ (k Ω G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [Algebra k[X] Ω]
    [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (s : ℕ)
    (p : Fin s → Option k) (μ : (Ω ≃ₐ[RatFunc k] Ω) →ₜ* G), Injective p → Surjective μ →
    μ.ker = inertiaOff Ω (Set.range p) → ∃ c : Fin s → G, AnabelianReciprocityLaw.IsSurfacePresentation ![] ![] c ∧
      ∀ i V, LiesOver V (p i) → ∃ d, μ '' inertiaAt k V = (Subgroup.zpowers (d * c i * d⁻¹)).topologicalClosure

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
