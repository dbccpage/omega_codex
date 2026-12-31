import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Classical
theorem le_V0 : G0 → V0 := by
  rintro ⟨-, -, g1, g2, -⟩ K _ _ _ k _ _ _ O π hπ M I c ρ Φ hρ v
  obtain ⟨-, a2, a3, a4⟩ := g1 K k O π hπ M I c ρ Φ hρ
  have b2 := (g2 K k O π hπ M I c ρ Φ hρ (Φ.i v)).2.1
  have : CharZero (Φ.F v).F := charZero_of_injective_algebraMap (algebraMap k _).injective
  have rs := Φ.rs v
  have kc (γ : M.F ≃ₐ[RatFunc K] M.F) (a) : γ (M.κ a) = M.κ a := by rw [← NodalCurveReduction.algebraMap_ratFunc_C_eq_const₂, γ.commutes]
  have one (γ : M.F ≃ₐ[RatFunc K] M.F) (h : ∀ f ∈ Φ.R v, (Φ.R v).valuation (γ f - f) < 1) : γ = 1 := by
    refine AlgEquiv.ext fun f => ?_
    by_contra n
    obtain ⟨a, ha⟩ := a2 v _ (sub_ne_zero.2 n)
    have e : M.κ a * (γ f - (1 : M.F ≃ₐ[RatFunc K] M.F) f) = γ (M.κ a * f) - M.κ a * f := by rw [map_mul, kc, mul_sub]; rfl
    rw [e] at ha
    set g := M.κ a * f
    have um := ((Φ.R v).valuation_le_one_iff _).1 ha.le
    have it (i : ℕ) : (γ ^ i) (γ g - g) ∈ Φ.R v ∧ Φ.r v ((γ ^ i) (γ g - g)) = Φ.r v (γ g - g) := by
      induction i with
      | zero => exact ⟨um, rfl⟩
      | succ i ih =>
        have m : γ ((γ ^ i) (γ g - g)) ∈ Φ.R v := by simpa using add_mem (((Φ.R v).valuation_le_one_iff _).1 (h _ ih.1).le) ih.1
        rw [pow_succ', AlgEquiv.mul_apply]
        exact ⟨m, ((rs.eq_iff m ih.1).2 (h _ ih.1)).trans ih.2⟩
    have s : ∑ i ∈ Finset.range (orderOf γ), (γ ^ i) (γ g - g) = 0 := by
      have := Finset.sum_range_sub (fun i => (γ ^ i) g) (orderOf γ)
      simpa [pow_succ, pow_orderOf_eq_one] using this
    have := rs.sum (Finset.range (orderOf γ)) _ fun i _ => (it i).1
    simp only [s, rs.zero, (it _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 (orderOf_pos γ).ne') ((rs.ne_zero_iff um).2 ha) this.symm
  refine ⟨one, fun gal => ?_⟩
  have ex (γ : M.F ≃ₐ[RatFunc K] M.F) (h : PreservesValuationSubring₃ γ (Φ.R v)) : ∃ τ : (Φ.F v).F ≃ₐ[RatFunc k] (Φ.F v).F, ∀ f ∈ Φ.R v, τ (Φ.r v f) = Φ.r v (γ f) := by
    obtain ⟨τ, t⟩ := NodalCurveReduction.exists_residueField_equiv_of_mem_iff γ.toRingEquiv rs rs h
    refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun u' => ?_, t⟩
    obtain ⟨u, hu⟩ := hπ.exists_G0_of_ne_zero (c := c (Φ.i v)) (hρ (Φ.i v)) u'
    obtain ⟨m, e⟩ := (a4 v u u').1 hu
    rw [← e, t _ m]
    exact congrArg _ (γ.commutes u)
  have fx (y : (Φ.F v).F) (h : ∀ f ∈ Φ.R v, Φ.r v f = y → ∀ γ : M.F ≃ₐ[RatFunc K] M.F, PreservesValuationSubring₃ γ (Φ.R v) → Φ.r v (γ f) = y) : y ∈ (algebraMap (RatFunc k) _).range := by
    obtain ⟨f, hf⟩ := a3 (Φ.i v) (Pi.single v y)
    have f1 := hf v rfl
    rw [Pi.single_eq_same] at f1
    have key (γ : M.F ≃ₐ[RatFunc K] M.F) : γ f ∈ Φ.R v ∧ Φ.r v (γ f) = if PreservesValuationSubring₃ γ (Φ.R v) then y else 0 := by
      split_ifs with q
      · exact ⟨(q f).2 f1.1, h f f1.1 f1.2 γ q⟩
      have tr (z) : γ.toRingEquiv z ∈ Φ.R v ↔ z ∈ (Φ.R v).comap (γ : M.F →+* M.F) := Iff.rfl
      obtain ⟨w, ⟨w1, w2⟩, -⟩ := Φ.all (Φ.i v) ((Φ.R v).comap (γ : M.F →+* M.F)) ⟨fun a => by rw [← (Φ.ga v).1, ← tr]; exact iff_of_eq (congrArg (· ∈ Φ.R v) (kc γ a)), fun a m => by
        have := NodalCurveReduction.valuation_ringEquiv_eq_one γ.toRingEquiv.symm (NodalCurveReduction.ringEquiv_symm_mem_valuationSubring_iff _ tr) _ ((Φ.ga v).2 a m)
        have x1 : γ.symm M.x = M.x := γ.symm.commutes _
        rwa [show γ.toRingEquiv.symm _ = γ.symm _ from rfl, map_sub γ.symm, map_div₀ γ.symm, map_sub γ.symm, kc, kc, kc, x1] at this⟩
      have ne : w ≠ v := by rintro rfl; exact q fun z => (tr z).trans (by rw [← w2])
      have f2 := hf w w1
      rw [Pi.single_eq_of_ne ne] at f2
      have l := ((Φ.rs w).ker f f2.1).1 f2.2
      rw [w2, ← NodalCurveReduction.valuation_ringEquiv_lt_one_iff₂ γ.toRingEquiv tr] at l
      have m := ((Φ.R v).valuation_le_one_iff _).1 l.le
      exact ⟨m, (rs.ker _ m).2 l⟩
    have e := trace_eq_sum_automorphisms (K := RatFunc K) f
    obtain ⟨u', hu⟩ := b2 (Algebra.trace _ _ f) v rfl (e ▸ sum_mem fun γ _ => (key γ).1)
    have s := ((a4 v _ u').1 hu).2
    rw [e, rs.sum _ _ fun γ _ => (key γ).1] at s
    simp only [(key _).2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at s
    have n : ((Finset.univ.filter fun γ : M.F ≃ₐ[RatFunc K] M.F => PreservesValuationSubring₃ γ (Φ.R v)).card : (Φ.F v).F) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => Iff.rfl⟩⟩).ne'
    exact ⟨u' / (_ : ℕ), by rw [map_div₀, map_natCast, ← s, mul_div_cancel_left₀ _ n]⟩
  let H : Subgroup ((Φ.F v).F ≃ₐ[RatFunc k] (Φ.F v).F) :=
    { carrier := {τ | ∃ γ : M.F ≃ₐ[RatFunc K] M.F, PreservesValuationSubring₃ γ (Φ.R v) ∧ ∀ f ∈ Φ.R v, τ (Φ.r v f) = Φ.r v (γ f)}
      one_mem' := ⟨1, fun _ => Iff.rfl, fun _ _ => rfl⟩
      mul_mem' := fun ⟨γ, a, b⟩ ⟨δ, c, d⟩ => ⟨γ * δ, fun z => (a _).trans (c z), fun f m => by rw [AlgEquiv.mul_apply, d f m, b _ ((c f).2 m), AlgEquiv.mul_apply]⟩
      inv_mem' := fun {τ} ⟨γ, a, b⟩ => ⟨γ.symm, NodalCurveReduction.ringEquiv_symm_mem_valuationSubring_iff γ.toRingEquiv a, fun f m => τ.symm_apply_eq.2 (by rw [b (γ.symm f) ((NodalCurveReduction.ringEquiv_symm_mem_valuationSubring_iff γ.toRingEquiv a f).2 m)]; exact congrArg _ (γ.apply_symm_apply f).symm)⟩ }
  have hb : fixedField H = ⊥ := eq_bot_iff.2 fun y m => mem_bot.2 (fx y fun f a b γ q => by
    obtain ⟨τ, t⟩ := ex γ q
    rw [← t f a, b]
    exact (mem_fixedField_iff _ _).1 m τ ⟨γ, q, t⟩)
  refine ⟨?_, IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.2 (hb ▸ fixedField_le le_top)), fun f m h => fx _ fun g a b γ q => ?_⟩
  · have := finrank_fixedField_eq_card H
    rw [hb, finrank_bot'] at this
    rw [CoordinatisedFunctionField.deg, this]
    choose φ hφ using ex
    refine Set.ncard_congr (t := (H : Set ((Φ.F v).F ≃ₐ[RatFunc k] (Φ.F v).F))) φ (fun γ q => ⟨γ, q, hφ γ q⟩) (fun γ δ q s e => ?_) fun τ ⟨γ, q, t⟩ => ⟨γ, q, AlgEquiv.ext fun y => ?_⟩
    · rw [← mul_inv_eq_one]
      refine one _ fun f m => ?_
      obtain ⟨g, rfl⟩ := δ.surjective f
      have m' := (s g).1 m
      rw [AlgEquiv.mul_apply, show δ⁻¹ (δ g) = g from δ.symm_apply_apply g, ← rs.eq_iff ((q g).2 m') m, ← hφ γ q g m', e, hφ δ s g m']
    · obtain ⟨f, m, rfl⟩ := rs.sur y
      rw [hφ γ q f m, t f m]
  · obtain ⟨τ, t⟩ := ex γ q
    rw [← t g a, b, t f m, h γ q]
end ProPGrothendieck.SurfaceActionWeightCriterion
