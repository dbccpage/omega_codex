import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Multiplicative
open scoped MvPowerSeries.WithPiTopology Classical
theorem mem_closed_subgroup_of_single_mem {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (D : Subgroup (Multiplicative (I → ℤ_[p]))) (c : IsClosed (D : Set (Multiplicative (I → ℤ_[p])))) (m : ∀ i, ofAdd (Pi.single i 1) ∈ D) (t) : t ∈ D := by
  rw [← ofAdd_toAdd t, ← Finset.univ_sum_single t.toAdd, ofAdd_sum]
  refine prod_mem fun i _ => PadicInt.denseRange_intCast.induction_on (p := fun z : ℤ_[p] => ofAdd (Pi.single (M := fun _ => ℤ_[p]) i z) ∈ D) _ (c.preimage (continuous_ofAdd.comp (continuous_single i))) fun n => ?_
  simpa [← ofAdd_zsmul, ← Pi.single_smul] using zpow_mem (m i) n
theorem boundedFunctionRingProperties_of_noetherianFactorial (kr : BoundedRingNoetherianFactorial) (mk : FiniteOrderZerosOnWalls) : BoundedFunctionRingProperties := by
  intro p _ V I _ _ _ _ _ _ x χ h1 h2 h3 h4
  have u : IsUniversalCharacterBasis x χ := ⟨‹_›, ‹_›, h1, h2, h3, h4⟩
  obtain ⟨-, ⟨_, _⟩, pt, -, pd, -⟩ := kr p V (fv_holds₂ u)
  refine ⟨mem_bf_iff_exists_finsupp u, fun R ⟨φ, m, ⟨ψ₀, _, c₀, n⟩, h⟩ => ?_, (pt ⊥ inferInstance).elim fun Ψ k => ⟨_, Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 k)⟩, fun S s => ?_, fun φ m n => ?_⟩
  · obtain ⟨f, e⟩ := (mem_bf_iff_exists_finsupp u φ).1 m
    obtain ⟨E, k⟩ := exists_evaluation_universalCharacter u
    replace e : ∀ ψ : Pt p V, Continuous ψ → φ ψ = ∑ j : f.support, algebraMap _ ℂ_[p] (f j) * E ψ j := fun ψ c => by
      rw [← show (E ψ).toMonoidHom.comp χ = ψ from MonoidHom.ext (k ψ c).2, e _ (k ψ c).1, show (E ψ).toMonoidHom.comp χ = ψ from MonoidHom.ext (k ψ c).2, Finsupp.sum, ← Finset.sum_coe_sort]
      simp only [Algebra.smul_def]
    obtain ⟨d, o⟩ : ∃ d, ∑ j : f.support, algebraMap _ ℂ_[p] (f j) * zC p (coeff d j.1) ≠ 0 := not_forall.1 fun o => n (by
      obtain ⟨v, a, b, s⟩ := exists_continuous_eval_hasSum _ (norm_map_X_lt_one (k _ c₀).1)
      rw [e _ c₀, ← continuous_eval_mvPowerSeries_ext a (k _ c₀).1 b]
      exact (hasSum_sum fun (j : f.support) _ => (s j).mul_left _).unique (by simp only [← mul_assoc, ← Finset.sum_mul, o, zero_mul]; exact hasSum_zero))
    obtain ⟨S, s0, s⟩ := mk p I f.support _ _ d o
    choose w cw w1 using fun i : I => exists_padic_power_one_add_X (p := p) i
    let ω : Multiplicative (I → ℤ_[p]) →* MvPowerSeries I ℤ_[p] := ∏ i, (w i).comp (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i).toMultiplicative
    have ωe : ∀ t, ω t = ∏ i, w i (ofAdd (t.toAdd i)) := fun t => MonoidHom.finsetProd_apply ..
    have cω : Continuous ω := (continuous_finsetProd _ fun i _ => (cw i).comp (continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd))).congr fun t => (ωe t).symm
    have ω1 : ∀ i, ω (ofAdd (Pi.single i 1)) = χ (x i) := fun i => by rw [ωe, Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), h3]; simpa using w1 i
    choose y hy using mem_closed_subgroup_of_single_mem (χ.toHomUnits.range.comap ω.toHomUnits) (by
      convert (isCompact_range h2).isClosed.preimage cω using 1
      ext; simp [Units.ext_iff]) fun i => ⟨x i, Units.ext (ω1 i).symm⟩
    replace hy : ∀ t, χ (y t) = ω t := fun t => congrArg Units.val (hy t)
    have c1 : ∀ v, constantCoeff (χ v) = 1 := mem_closed_subgroup_of_generators_mem₄ u (((constantCoeff (σ := I) (R := ℤ_[p])).toMonoidHom.comp χ).eqLocus 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp h2) continuous_const) fun i =>
      show constantCoeff (χ _) = 1 by simp [h3]
    have ad : ∀ (i : I) (a b : MvPowerSeries I ℤ_[p]), constantCoeff a = 1 → constantCoeff b = 1 → coeff (.single i 1) (a * b) = coeff (.single i 1) a + coeff (.single i 1) b := fun i a b s t => by
      simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, s, t, add_comm]
    refine ⟨S.image y, Finset.forall_mem_image.2 fun t m z => s0 t m (funext fun i => ?_), fun ψ c _ a => h ψ trivial c.continuous ?_⟩
    · have := z (.mk' (fun v => ofAdd (coeff (.single i 1) (χ v))) fun a b => by rw [map_mul, ad i _ _ (c1 a) (c1 b), ofAdd_add]) (continuous_ofAdd.comp ((WithPiTopology.continuous_coeff _ _).comp h2))
      refine .trans (mem_closed_subgroup_of_single_mem ((Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i).toMultiplicative.eqLocus (.mk' (fun v => ofAdd (coeff (.single i 1) (ω v))) fun a b => by rw [map_mul, ad i _ _ (hy a ▸ c1 _) (hy b ▸ c1 _), ofAdd_add]))
        (isClosed_eq (continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)) (continuous_ofAdd.comp ((WithPiTopology.continuous_coeff _ _).comp cω))) (fun j => ?_) t) ((congrArg (fun a => ofAdd (coeff (.single i 1) a)) (hy t)).symm.trans this)
      show ofAdd (Pi.single (M := fun _ => ℤ_[p]) j 1 i) = ofAdd (coeff (.single i 1) (ω _))
      simp [ω1, h3, coeff_X, coeff_one, Pi.single_apply, Finsupp.single_left_inj]
    · have k := k ψ c.continuous
      have v : ∀ t, (E ψ).toMonoidHom.comp ω t = ψ (y t) := fun t => (congrArg (E ψ) (hy t).symm).trans (k.2 _)
      rw [e _ c.continuous]
      refine s ((E ψ).toMonoidHom.comp ω) ?_ (by simp) (fun t m => v t ▸ a _ (Finset.mem_image_of_mem _ m)) _ k.1 fun i => by simp [ω1, h3]
      have := (IsLocallyConstant.range_finite c).to_subtype
      exact ((IsLocallyConstant.iff_continuous _).2 ((k.1.comp cω).subtype_mk (p := (· ∈ Set.range ψ)) fun t => ⟨_, (v t).symm⟩)).comp Subtype.val
  · obtain ⟨f, a, rfl⟩ := (pd S).1 s
    obtain ⟨Ψ, k⟩ := pt _ ((Ideal.span_singleton_prime a.ne_zero).2 a)
    have m := k.ge (Ideal.mem_span_singleton_self f)
    refine ⟨Ψ.1, ⟨Ψ, m, rfl⟩, Ψ.2, fun R r => ?_⟩
    obtain ⟨g, ⟨Φ, ⟨Φ', b, e⟩, n⟩, h⟩ := Ti_iff_exists_nonvanishing_function.1 r
    obtain rfl := Subtype.ext e
    exact h Ψ ⟨Ψ, m, rfl⟩ fun o => n (by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (k.le o); rw [map_mul, show vl Φ' f = 0 from b, zero_mul])
  · obtain ⟨ψ, -, c, n⟩ := exists_point_of_holdsOffThinSubset n
    obtain ⟨T, a, v, e⟩ := UniqueFactorizationMonoid.exists_prime_factors (bq m) (Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨ψ, c⟩, n⟩)
    refine ⟨T.toFinset.image fun f => Subtype.val '' {Ψ | vl Ψ f = 0}, Finset.forall_mem_image.2 fun f o => (pd _).2 ⟨f, a f (Multiset.mem_toFinset.1 o), rfl⟩, fun ψ c => ?_⟩
    rw [show φ ψ = vl ⟨ψ, c⟩ (bq m) from rfl, ← e, map_mul, mul_eq_zero, or_iff_left (v.isUnit.map _).ne_zero, map_multiset_prod, Multiset.prod_eq_zero_iff]
    simp [c]
end ProPGrothendieck.VirtuallySolubleAction
