import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Lemmas.Part11

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Polynomial
theorem r0_fr (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra (RatFunc (ZMod l)) Ω] [IsAlgClosure (RatFunc (ZMod l)) Ω] :
    ∃ φ : Ω ≃ₐ[RatFunc (ZMod l)] Ω, ∀ y, IsOfFinOrder y → φ y = y ^ Nat.card (ZMod l) := by
  have := charP_of_injective_algebraMap (algebraMap (ZMod l) (RatFunc (ZMod l))).injective l
  let j : (ZMod l)[X] →+* Ω := (algebraMap (RatFunc (ZMod l)) Ω).comp (algebraMap _ _)
  have ij : Function.Injective j := (algebraMap (RatFunc (ZMod l)) Ω).injective.comp (RatFunc.algebraMap_injective (ZMod l))
  obtain ⟨A, a1, a2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := j.range) (Ideal.span {j.rangeRestrict X}) fun e => by
    obtain ⟨⟨_, f, rfl⟩, h⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    exact not_isUnit_X (IsUnit.of_mul_eq_one f (ij (by rw [map_mul, map_one]; exact congrArg Subtype.val h)))
  replace a2 : A.valuation (j X) < 1 := a2 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  replace a1 : ∀ f, j f ∈ A := fun f => a1 ⟨f, rfl⟩
  obtain ⟨s, hs⟩ := MarkedExtensions₂.B.kf_frob (K := RatFunc (ZMod l)) l 1 A fun c m => by
    have e : algebraMap _ Ω c = j c.num / j c.denom := (congrArg _ c.num_div_denom.symm).trans (map_div₀ _ _ _)
    have d0 : j c.denom ≠ 0 := (map_ne_zero_iff _ ij).2 c.denom_ne_zero
    obtain ⟨u, v, o⟩ := c.isCoprime_num_denom
    obtain ⟨w, hw⟩ : X ∣ c.num ^ l * c.denom - c.num * c.denom ^ l := X_dvd_iff.2 (by simp [coeff_zero_eq_eval_zero])
    replace o := congrArg j o
    replace hw := congrArg j hw
    simp only [map_add, map_mul, map_one, map_sub, map_pow] at o hw
    rw [e] at m ⊢
    have i : (j c.denom)⁻¹ ∈ A := by
      convert add_mem (mul_mem (a1 u) m) (a1 v) using 1
      field_simp
      linear_combination -o
    rw [pow_one, show (j c.num / j c.denom) ^ l - j c.num / j c.denom = j X * (j w * ((j c.denom)⁻¹ ^ l * (j c.denom)⁻¹)) by rw [← mul_assoc, ← hw, div_pow, inv_pow]; field_simp, map_mul]
    exact (mul_le_of_le_one_right' ((A.valuation_le_one_iff _).2 (mul_mem (a1 w) (mul_mem (pow_mem i _) i)))).trans_lt a2
  exact ⟨s, fun y o => by simpa using apply_eq_pow_of_isOfFinOrder_of_valuation (ZMod l) hs y o⟩
theorem r0_bot (sd : GeometricMapExtendsByFrobenius) (p : ℕ) [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [Pf B] (a : B) : IsWeightedBase p ⊥ a := by
  obtain ⟨l, lp, hl⟩ := Nat.exists_infinite_primes (p + 1)
  have := Fact.mk hl
  obtain ⟨φ, h⟩ := r0_fr l (AlgebraicClosure (RatFunc (ZMod l)))
  have i : AlgebraicIndependent (ZMod l) ![(RatFunc.X : RatFunc (ZMod l))] := algebraicIndependent_unique_type_iff.2 RatFunc.transcendental_X
  convert sd p (ZMod l) (RatFunc (ZMod l)) _ B ∅ ⟨1, continuous_const⟩ φ a (fun u => absurd (Nat.le_of_dvd (Fact.out : p.Prime).pos ((CharP.cast_eq_zero_iff _ l p).1 u)) (by omega))
    ⟨{RatFunc.X}, by simpa using RatFunc.adjoin_X⟩ ?_ Set.finite_empty h (fun _ _ => rfl) fun _ _ _ => (one_mul a).trans (mul_one a).symm
  · exact MonoidHom.range_one.symm
  · simpa using (i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 (by
      rw [Matrix.range_cons_empty, RatFunc.adjoin_X]; exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField (ZMod l) _))⟩))).cardinalMk_eq_trdeg.symm
theorem r0_of (sd : GeometricMapExtendsByFrobenius) : R0 := by
  intro k Ω B _ _ _ _ _ _ F _ A _ _ _ ρ _ _ _ p _ T S td _ _
  have := trdeg_eq_zero_iff.1 td
  have := Algebra.IsAlgebraic.trans k F Ω
  refine ⟨.refl _, fun _ _ => rfl, fun _ _ => rfl, fun a _ => ?_⟩
  convert r0_bot sd p a
  refine (Subgroup.eq_bot_iff_forall _).2 ?_
  rintro _ ⟨g, rfl⟩
  rw [show g = 1 from AlgEquiv.ext ((IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2.forall.2 fun c => g.commutes (algebraMap k F c)), map_one]
end ProPGrothendieck.IR.SingleIrreducibleLayer
