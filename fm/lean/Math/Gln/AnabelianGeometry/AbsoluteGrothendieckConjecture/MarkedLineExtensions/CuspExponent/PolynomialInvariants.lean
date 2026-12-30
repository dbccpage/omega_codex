import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.RootAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.GroupComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.TranscendentalValuations

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.Lc Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem exists_ratFunc_eq_of_geometric_fixed {z : Ω} (hz : ∀ γ ∈ Geo K Ω, γ z = z) :
    ∃ F : RatFunc (AA K Ω), algebraMap (RatFunc (AA K Ω)) Ω F = z := by
  have : CharZero (AA K Ω) := charZero_of_injective_algebraMap (algebraMap K (AA K Ω)).injective
  have : CharZero (RatFunc (AA K Ω)) :=
    charZero_of_injective_algebraMap (algebraMap (AA K Ω) (RatFunc (AA K Ω))).injective
  have := AbsoluteGrothendieck.CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ (RatFunc (AA K Ω)) Ω
  obtain ⟨F, hF⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed z).2 fun σ => by
    have h := hz _ (ge_iota_geo σ)
    rwa [ge_iota_apply] at h)
  exact ⟨F, hF⟩

theorem algebraMap_ratFunc_eq_ev_num (F : RatFunc (AA K Ω)) (hpole : ∀ (V : ValuationSubring Ω) (a : Ω), IsPlaceOverPoint K V a →
      algebraMap (RatFunc (AA K Ω)) Ω F * (algebraMap (RatFunc K) Ω RatFunc.X - a) ∈ V.nonunits) :
    algebraMap (RatFunc (AA K Ω)) Ω F = ev K Ω F.num := by
  have hne : algebraMap (AA K Ω)[X] (RatFunc (AA K Ω)) F.denom ≠ 0 := RatFunc.algebraMap_ne_zero F.denom_ne_zero
  have e1 : F * algebraMap (AA K Ω)[X] (RatFunc (AA K Ω)) F.denom = algebraMap _ _ F.num :=
    ((div_eq_iff hne).1 (RatFunc.num_div_denom F)).symm
  have hφ : algebraMap (RatFunc (AA K Ω)) Ω F * ev K Ω F.denom = ev K Ω F.num := by
    rw [← ge_phi_poly, ← ge_phi_poly, ← map_mul, e1]
  suffices hQ : F.denom = 1 by
    rw [← hφ, hQ, map_one, mul_one]
  by_contra hQ
  have hd : F.denom.degree ≠ 0 := fun h => hQ (eq_one_of_monic_natDegree_zero (RatFunc.monic_denom F)
    (natDegree_eq_of_degree_eq_some h))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root F.denom hd
  obtain ⟨u, w, huw⟩ := RatFunc.isCoprime_num_denom F
  have hPa : F.num.eval a ≠ 0 := by
    intro h0
    have := congrArg (eval a) huw
    rw [eval_add, eval_mul, eval_mul, h0, ha.eq_zero, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  obtain ⟨V, hV⟩ := AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃.exists_valuationSubring_eval_eq_zero_iff (k := AA K Ω) (tt K Ω) (ge_tr K Ω) a
  have hev : ∀ q : (AA K Ω)[X], aeval (tt K Ω) q = ev K Ω q := fun q => by rw [aeval_def]; rfl
  have hta : aeval (tt K Ω) (X - C a) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a := by
    rw [map_sub, aeval_X, aeval_C]
  have hAt : IsPlaceOverPoint K V (algebraMap (AA K Ω) Ω a) := by
    refine ⟨mem_algebraicClosure_iff.1 a.2, fun c => ?_, ?_⟩
    · have h := (hV (C (algebraMap K (AA K Ω) c))).1
      rwa [aeval_C, ← IsScalarTower.algebraMap_apply] at h
    · have h := (hV (X - C a)).2.1 (by simp)
      rw [hta] at h
      exact (ValuationSubring.mem_nonunits_iff _).2 h
  have h1 := (ValuationSubring.mem_nonunits_iff _).1 (hpole V _ hAt)
  have hP1 : V.valuation (ev K Ω F.num) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).2 (hev _ ▸ (hV _).1)) (not_lt.1 fun h => hPa ((hV _).2.2 ?_))
    rwa [hev]
  have hQ1 : V.valuation (ev K Ω (F.denom /ₘ (X - C a))) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (hev _ ▸ (hV _).1)
  have hQv : ev K Ω F.denom = (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a) *
      ev K Ω (F.denom /ₘ (X - C a)) := by
    conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.2 ha]
    rw [map_mul, ← hev, hta]
  have hx0 : V.valuation (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (X_sub_algebraic_ne_zero (mem_algebraicClosure_iff.1 a.2))
  have key : V.valuation (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a) =
      V.valuation (algebraMap (RatFunc (AA K Ω)) Ω F *
        (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a)) *
      (V.valuation (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a) *
        V.valuation (ev K Ω (F.denom /ₘ (X - C a)))) := by
    rw [← map_mul, ← map_mul, ← hQv, mul_comm (algebraMap _ Ω F), mul_assoc, hφ, map_mul, hP1, mul_one]
  have h3 : V.valuation (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a) *
      V.valuation (ev K Ω (F.denom /ₘ (X - C a))) ≤
      V.valuation (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a) := mul_le_of_le_one_right' hQ1
  have h2 := mul_le_mul_right h3 (V.valuation (algebraMap (RatFunc (AA K Ω)) Ω F *
    (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap (AA K Ω) Ω a)))
  rw [← key] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 (mul_lt_of_lt_one_left (zero_lt_iff.2 hx0) h1))

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
