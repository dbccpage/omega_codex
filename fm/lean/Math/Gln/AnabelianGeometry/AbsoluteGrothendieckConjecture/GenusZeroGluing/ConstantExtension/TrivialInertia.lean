import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.PlacePullback

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia Polynomial
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

section
variable {k : Type} [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

theorem closureRestrictHom_eq_one_of_not_over (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) {O' : ValuationSubring Ω'} {a : Ω'}
    (hO : IsPlaceOverPoint K O' a) {γ : Ω' ≃ₐ[RatFunc K] Ω'} (hγ : Ine K O' γ)
    (hb : ¬ ∃ a0 : Ω, IsAlgebraic k a0 ∧ closureEmbedding hι hι' u hv a0 = (a - algebraMap K Ω' u) * algebraMap K Ω' v) :
    closureRestrictHom hι hι' u hv γ = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set J := closureEmbedding hι hι' u hv with hJ
  set b := (a - algebraMap K Ω' u) * algebraMap K Ω' v with hbdef
  have hK := hO.2.1
  have hbalg : IsAlgebraic K b :=
    ((hO.1.isIntegral.sub isIntegral_algebraMap).mul isIntegral_algebraMap).isAlgebraic
  have hbO : b ∈ O' := ge_int_mem hK hbalg.isIntegral
  have hJt : J (tt k Ω) - b = (tt K Ω' - a) * algebraMap K Ω' v := by rw [hJ, closureEmbedding_coordinate, bcS, hbdef]; ring
  have h0 : O'.valuation (J (tt k Ω) - b) < 1 := by
    rw [hJt]; exact valuation_mul_lt_one_of_mem₅ ((ValuationSubring.mem_nonunits_iff _).1 hO.2.2) (hK v)
  have hkO : ∀ c : k, algebraMap k Ω c ∈ O'.comap J := algebraMap_mem_comap_closureEmbedding hι hι' u hv hK
  have htop : (O'.comap J).comap (algebraMap (RatFunc (AA k Ω)) Ω) = ⊤ := by
    by_contra hne
    rcases le_or_gt 0 (FunctionFieldAdelesRiemannRoch.ord (pl (O'.comap J) hkO hne) (RatFunc.X : RatFunc (AA k Ω))) with hX | hX
    · obtain ⟨c, hc⟩ := FunctionFieldAdelesRiemannRoch.in_value _ hX
      have hinv := ((FunctionFieldAdelesRiemannRoch.in_one_le_iff _ (xm_ne_zero c)).1 hc).2
      have hx0 : algebraMap (RatFunc (AA k Ω)) Ω (xm c) ≠ 0 := (_root_.map_ne_zero _).2 (xm_ne_zero c)
      have h1 : (O'.comap J).valuation (algebraMap (RatFunc (AA k Ω)) Ω (xm c)) < 1 := by
        rw [FunctionFieldAdelesRiemannRoch.valuation_lt_one_iff_inv_not_mem₃ _ hx0, ← map_inv₀]; exact hinv
      rw [comap_closureEmbedding_valuation_lt_one_iff hι hι' u hv O' hx0, algebraMap_xm_eq_X_sub, map_sub] at h1
      have hcalg : IsAlgebraic k (algebraMap (AA k Ω) Ω c) := mem_algebraicClosure_iff.1 c.2
      have hd : J (algebraMap (AA k Ω) Ω c) - b =
          (J (tt k Ω) - b) - (J (tt k Ω) - J (algebraMap (AA k Ω) Ω c)) := by ring
      have hlt : O'.valuation (J (algebraMap (AA k Ω) Ω c) - b) < 1 := by
        rw [hd]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h0 h1)
      by_cases heq : J (algebraMap (AA k Ω) Ω c) - b = 0
      · exact hb ⟨_, hcalg, sub_eq_zero.1 heq⟩
      · have := valuation_eq_one_of_isAlgebraic₂ hK ((isAlgebraic_closureEmbedding hι hι' u hv hcalg).sub hbalg) heq
        rw [this] at hlt; exact lt_irrefl _ hlt
    · have hXn : (RatFunc.X : RatFunc (AA k Ω)) ∉ (pl (O'.comap J) hkO hne).1 := by
        rw [FunctionFieldAdelesRiemannRoch.mem_iff_ord]; omega
      apply hXn
      show algebraMap (RatFunc (AA k Ω)) Ω RatFunc.X ∈ O'.comap J
      rw [ge_phi_X, ValuationSubring.mem_comap]
      have e : J (tt k Ω) = (J (tt k Ω) - b) + b := by ring
      rw [e]
      exact O'.add_mem _ _ ((O'.valuation_le_one_iff _).1 h0.le) hbO
  have := IsAlgClosure.isAlgebraic (R := RatFunc (AA k Ω)) (K := Ω)
  have hall : ∀ z : Ω, z ∈ O'.comap J := fun z =>
    ge_int_mem (K := RatFunc (AA k Ω)) (fun f => by rw [← ValuationSubring.mem_comap, htop]; trivial) (Algebra.IsIntegral.isIntegral z)
  have hunit : ∀ z : Ω, z ≠ 0 → O'.valuation (J z) = 1 := fun z hz =>
    valuation_eq_one_of_inv_mem ((map_ne_zero J).2 hz) (hall z) (by rw [← map_inv₀]; exact hall z⁻¹)
  obtain ⟨a', -, hne', -, -⟩ := ge_at hO
  have := ge_gal (K := K) (Ω := Ω')
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω'
  have hmod : ∀ w : Ω', O'.valuation w = 1 → O'.valuation (γ w - w) < 1 := fun w hw => by
    have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero] at hw; exact zero_ne_one hw
    obtain ⟨c, hc0, hc⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_congruentToConstant_of_unit (V := pl O' hK hne') rfl hw
    have h1 := FunctionFieldAdelesRiemannRoch.acts_unit (ge_A_mem hK) (σ := kap γ hγ.1) hγ.2 hc0 hc
    unfold FunctionFieldAdelesRiemannRoch.actsByConstant FunctionFieldAdelesRiemannRoch.congruentToConstant at h1
    rw [map_one] at h1
    have e : γ w - w = w * (kap γ hγ.1 w / w - 1) := by
      show γ w - w = w * (γ w / w - 1)
      field_simp
    rw [e, Valuation.map_mul, hw, one_mul]; exact h1
  ext z
  rw [AlgEquiv.one_apply]
  by_contra hz
  have h1 := hunit _ (sub_ne_zero.2 hz)
  rw [map_sub, closureEmbedding_closureRestrictHom] at h1
  have hz0 : z ≠ 0 := by rintro rfl; apply hz; rw [map_zero]
  have h2 := hmod (J z) (hunit z hz0)
  rw [h1] at h2; exact lt_irrefl _ h2

end
end
end AbsoluteGrothendieck.GenusZeroProLGluing
