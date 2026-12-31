import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FixedFields.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.CharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.KummerClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Specialisation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusAutomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.EulerProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.ClassNumber
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ReducedBasis.Main

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem natCard_eq_natCard_dual (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Finite W] :
    Nat.card W = Nat.card (Module.Dual K W) :=
  Nat.card_congr (Module.Free.chooseBasis K W).toDualEquiv.toEquiv

theorem natCard_le_natCard_zmod_characters (p : ℕ) [Fact p.Prime] (Q : Type) [CommGroup Q] [Finite Q] (h : ∀ a : Q, a ^ p = 1) :
    Nat.card Q ≤ Nat.card (Q →* Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule fun x => h x.toMul
  have : Finite (Q →* Multiplicative (ZMod p)) := Finite.of_injective _ DFunLike.coe_injective
  have h1 : Nat.card (Additive Q) = Nat.card (Module.Dual (ZMod p) (Additive Q)) :=
    natCard_eq_natCard_dual (ZMod p) (Additive Q)
  refine le_trans (le_of_eq h1) (Nat.card_le_card_of_injective
    (fun φ => AddMonoidHom.toMultiplicativeRight φ.toAddMonoidHom) fun φ ψ e => ?_)
  exact LinearMap.toAddMonoidHom_injective (AddMonoidHom.toMultiplicativeRight.injective e)

theorem exists_characters_card_le_mul (p : ℕ) [Fact p.Prime] {A G : Type} [Group A] [Group G] [Finite G] (h : ∀ a : G, a ^ p = 1)
    (hc : ∀ a b : G, a * b = b * a) (I : Subgroup G) (e : A →* G) (he : Function.Surjective e) :
    ∃ T : Finset (A →* Multiplicative (ZMod p)), (∀ χ ∈ T, ∀ δ, e δ ∈ I → χ δ = 1) ∧ Nat.card G ≤ T.card * Nat.card I := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : CommGroup G := { ‹Group G› with mul_comm := hc }
  have : Finite ((G ⧸ I) →* Multiplicative (ZMod p)) := Finite.of_injective _ DFunLike.coe_injective
  have := Fintype.ofFinite ((G ⧸ I) →* Multiplicative (ZMod p))
  have hs : Function.Surjective ((QuotientGroup.mk' I).comp e) := (QuotientGroup.mk'_surjective I).comp he
  refine ⟨Finset.univ.image fun χ : (G ⧸ I) →* Multiplicative (ZMod p) => χ.comp ((QuotientGroup.mk' I).comp e), ?_, ?_⟩
  · intro χ hχ δ hδ
    obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.mp hχ
    change ψ (e δ : G ⧸ I) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hδ, map_one]
  · rw [Finset.card_image_of_injective _ fun a b hab => (MonoidHom.cancel_right hs).mp hab, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Subgroup.card_eq_card_quotient_mul_card_subgroup I]
    refine Nat.mul_le_mul_right _ (natCard_le_natCard_zmod_characters p _ fun a => ?_)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective I a
    rw [← map_pow, h, map_one]

theorem loc_three : UnramifiedQuotientRankBound := by
  intro k _ _ _ M D L i q p hq hp hE I hI
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra L.F M.F := i.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc k) L.F M.F := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : FiniteDimensional L.F M.F := Module.Finite.of_restrictScalars_finite (RatFunc k) _ _
  have hD : ∀ δ : M.F ≃ₐ[L.F] M.F, δ.restrictScalars (RatFunc k) ∈ D := fun δ => by
    rw [← IntermediateField.fixingSubgroup_fixedField D]
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := (hq.1 x).mpr fun γ hγ => hx ⟨γ, hγ⟩
    exact δ.commutes y
  let e : (M.F ≃ₐ[L.F] M.F) →* D :=
    { toFun := fun δ => ⟨δ.restrictScalars (RatFunc k), hD δ⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have he : Function.Surjective e := fun γ =>
    ⟨{ γ.1.toRingEquiv with commutes' := fun y => (hq.1 _).mp ⟨y, rfl⟩ γ.1 γ.2 }, rfl⟩
  have : IsGalois L.F M.F := IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.mpr fun x hx => by
    obtain ⟨y, rfl⟩ := (hq.1 x).mpr fun γ hγ => by
      obtain ⟨δ, hδ⟩ := he ⟨γ, hγ⟩
      rw [← show (e δ).1 = γ from congrArg Subtype.val hδ]
      exact hx ⟨δ, trivial⟩
    exact IntermediateField.algebraMap_mem _ y)
  obtain ⟨T, hT, hc⟩ := exists_characters_card_le_mul p (G := D) (fun a => Subtype.ext (Subgroup.mem_bot.mp (hE a.1 a.2).1))
    (fun a b => Subtype.ext (by
      have h := Subgroup.mem_bot.mp ((hE a.1 a.2).2 b.1 b.2)
      rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h)) I e he
  obtain ⟨V0⟩ := exists_place (k := k) (F := L.F)
  obtain ⟨d, hd, hle⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.card_unramified_characters_le_pow (AbsoluteGrothendieck.ClassGroupPTorsion.ku2 (AbsoluteGrothendieck.ClassGroupPTorsion.pc p k L.F AbsoluteGrothendieck.ClassGroupPTorsion.sp
    (AbsoluteGrothendieck.ClassGroupPTorsion.pf AbsoluteGrothendieck.ClassGroupPTorsion.fr (AbsoluteGrothendieck.ClassGroupPTorsion.pRankBoundOfDivisorCount_of_newtonEulerProduct AbsoluteGrothendieck.ClassGroupPTorsion.zn AbsoluteGrothendieck.ClassGroupPTorsion.zc)) (by apply AbsoluteGrothendieck.ClassGroupPTorsion.nb) (by apply AbsoluteGrothendieck.ClassGroupPTorsion.lo))) {V0}
    (Finset.singleton_nonempty _) T fun χ hχ => ⟨isOpen_discrete _, fun V _ O hO δ hδ => hT χ hχ δ
      (hI ⟨O, fun c => by
        have h : algebraMap k L.F c ∈ O.comap (algebraMap L.F M.F) := hO ▸ V.2.1 c
        rw [IsScalarTower.algebraMap_apply k (RatFunc k)] at h ⊢
        rw [IsScalarTower.algebraMap_apply (RatFunc k) L.F M.F]
        exact h, fun h => V.2.2 (by rw [← hO, h]; rfl)⟩ (e δ) fun f => (hδ f).symm)⟩
  rw [Finset.card_singleton] at hd
  exact hc.trans (Nat.mul_le_mul_right _ (hle.trans (Nat.pow_le_pow_right hp.pos (by omega))))
end ProPGrothendieck.NodalCurveReduction
