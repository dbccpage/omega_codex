import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.OrderInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem placeComapRingEquiv_injective (ψ : F ≃+* F) (hψ : ∀ s : k, ψ (algebraMap k F s) ∈ Set.range (algebraMap k F))
    {V W : Place k F} (h : placeComapRingEquiv₂ ψ hψ V = placeComapRingEquiv₂ ψ hψ W) : V = W :=
  place_ext_mem₂ fun z => by
    have := SetLike.ext_iff.1 (congrArg Subtype.val h) (ψ.symm z)
    rwa [mem_placeComapRingEquiv_iff, mem_placeComapRingEquiv_iff, RingEquiv.apply_symm_apply] at this

theorem placeComapRingEquiv_valuation_lt_one_iff (ψ : F ≃+* F) (hψ : ∀ s : k, ψ (algebraMap k F s) ∈ Set.range (algebraMap k F))
    (P : Place k F) (x : F) : (placeComapRingEquiv₂ ψ hψ P).1.valuation x < 1 ↔ P.1.valuation (ψ x) < 1 := by
  rw [val_lt_one_iff, val_lt_one_iff, ord_placeComapRingEquiv, EmbeddingLike.map_eq_zero_iff]

end

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M0 Mf : Type} [Field M0] [Algebra (RatFunc k) M0]
  [FiniteDimensional (RatFunc k) M0] [Algebra k M0] [IsScalarTower k (RatFunc k) M0] [Field Mf]
  [Algebra (RatFunc k) Mf] [FiniteDimensional (RatFunc k) Mf] [Algebra k Mf] [IsScalarTower k (RatFunc k) Mf]
  [Algebra M0 Mf] [FiniteDimensional M0 Mf] [IsScalarTower k M0 Mf]

theorem valuation_lt_one_iff_place_restriction (V : Place k Mf) (x : M0) :
    V.1.valuation (algebraMap M0 Mf x) < 1 ↔ (placeUnder₂ M0 V).1.valuation x < 1 := by
  obtain ⟨π, hπ⟩ := exists_isUnif_thm (placeUnder₂ M0 V)
  have he := ((fundamentalEquality_holds k M0 Mf).2 (placeUnder₂ M0 V) π hπ).2.1 V rfl
  rw [val_lt_one_iff, val_lt_one_iff, ord_algebraMap_eq_ramification_mul (V' := V) (V := placeUnder₂ M0 V) rfl hπ x,
    map_eq_zero_iff _ (algebraMap M0 Mf).injective]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; by_contra h'; push_neg at h'; nlinarith
  · rintro (h | h)
    · exact Or.inl h
    · right; nlinarith

end

section
variable {k Mf : Type} [Field k] [Field Mf] [Algebra k Mf] {Γ : Type} [Group Γ] (am : Γ →* RingAut Mf)
  (M0 : IntermediateField k Mf) (hn : ∀ e : Γ, ∀ z ∈ M0, am e z ∈ M0)

def qψ (e : Γ) : M0 ≃+* M0 where
  toFun z := ⟨am e z, hn e z z.2⟩
  invFun z := ⟨am e⁻¹ z, hn e⁻¹ z z.2⟩
  left_inv z := Subtype.ext (by
    show am e⁻¹ (am e (z : Mf)) = z
    rw [map_inv]; exact (am e).symm_apply_apply z)
  right_inv z := Subtype.ext (by
    show am e (am e⁻¹ (z : Mf)) = z
    rw [map_inv]; exact (am e).apply_symm_apply z)
  map_mul' x y := Subtype.ext (map_mul (am e) (x : Mf) (y : Mf))
  map_add' x y := Subtype.ext (map_add (am e) (x : Mf) (y : Mf))

theorem qψ_coe (e : Γ) (z : M0) : ((qψ am M0 hn e z : M0) : Mf) = am e z := rfl

end
end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
