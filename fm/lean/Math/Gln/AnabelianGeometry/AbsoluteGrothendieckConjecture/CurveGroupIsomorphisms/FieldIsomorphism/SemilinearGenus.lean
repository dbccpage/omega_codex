import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Descent.SinglePoleFunction

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

theorem constExt_surjective {k k' : Type} [Field k] [Field k'] [Algebra k k'] (hs : Function.Surjective (algebraMap k k')) :
    Function.Surjective (constExt k k') := fun g => by
  have h : ∀ q : Polynomial k, constExt k k' (algebraMap _ _ q) = algebraMap _ _ (q.map (algebraMap k k')) :=
    fun q => by
      rw [constExt, RatFunc.coe_mapRingHom_eq_coe_map, ← div_one (algebraMap _ (RatFunc k) q),
        ← map_one (algebraMap (Polynomial k) (RatFunc k)), RatFunc.map_apply_div]
      simp
  obtain ⟨a, ha⟩ := Polynomial.map_surjective _ hs g.num
  obtain ⟨b, hb⟩ := Polynomial.map_surjective _ hs g.denom
  exact ⟨algebraMap _ _ a / algebraMap _ _ b, by rw [map_div₀, h, h, ha, hb, RatFunc.num_div_denom]⟩

theorem genus_le_of_semilinear_ringEquiv {k k' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Algebra k k'] (hs : Function.Surjective (algebraMap k k')) {M M' : Type} [Field M]
    [A : Algebra (RatFunc k) M] [f1 : FiniteDimensional (RatFunc k) M] [Algebra k M]
    [f2 : IsScalarTower k (RatFunc k) M]
    [Field M'] [Algebra (RatFunc k') M'] [FiniteDimensional (RatFunc k') M'] [Algebra k' M']
    [IsScalarTower k' (RatFunc k') M'] (ψ : M ≃+* M')
    (h : ∀ c : k, ψ (algebraMap k M c) = algebraMap k' M' (algebraMap k k' c)) : gen k M ≤ gen k' M' := by
  let A' : Algebra (RatFunc k) M :=
    ((ψ.symm.toRingHom.comp (algebraMap (RatFunc k') M')).comp (constExt k k')).toAlgebra
  have hb : ∀ g : RatFunc k, ψ (@algebraMap (RatFunc k) M _ _ A' g) = algebraMap (RatFunc k') M' (constExt k k' g) :=
    fun g => ψ.apply_symm_apply _
  have hd : @Module.finrank (RatFunc k) M _ _ A'.toModule = Module.finrank (RatFunc k') M' :=
    @Algebra.finrank_eq_of_equiv_equiv (RatFunc k) M _ _ A' (RatFunc k') M' _ _ _
      (RingEquiv.ofBijective (constExt k k') ⟨(constExt k k').injective, constExt_surjective hs⟩) ψ
      (RingHom.ext fun g => (hb g).symm)
  have hf : @FiniteDimensional (RatFunc k) M _ _ A'.toModule :=
    Module.finite_of_finrank_pos (by rw [hd]; exact Module.finrank_pos)
  have ht : @IsScalarTower k (RatFunc k) M _ A'.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq k (RatFunc k) M _ _ _ _ A' _ fun c => ψ.injective (by
      rw [hb, h, IsScalarTower.algebraMap_apply k' (RatFunc k') M']
      exact congrArg _ (ext_constExt_C k k' c).symm)
  rw [← @CurveFundamentalGroupGenerators.De.genus_eq_of_change_of_coordinate k _ _ _ M _ A f1 _ f2 A' hf ht]
  exact @ex_gen_le k _ _ _ M _ A' hf _ ht k' _ _ _ _ M' _ _ _ _ _ ψ.toRingHom
    (@IsConstExt.mk k k' _ _ _ M M' _ _ A' _ _ _ ψ.toRingHom hb h hd.symm)

theorem gl_gen {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (σ : k ≃+* k) {M M' : Type} [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    [Field M'] [Algebra (RatFunc k) M'] [FiniteDimensional (RatFunc k) M'] [Algebra k M']
    [IsScalarTower k (RatFunc k) M'] (ψ : M ≃+* M')
    (h : ∀ c : k, ψ (algebraMap k M c) = algebraMap k M' (σ c)) : gen k M ≤ gen k M' :=
  @genus_le_of_semilinear_ringEquiv k k _ _ _ _ _ _ σ.toRingHom.toAlgebra σ.surjective M M' _ _ _ _ _ _ _ _ _ _ ψ h

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.FieldIsomorphism
