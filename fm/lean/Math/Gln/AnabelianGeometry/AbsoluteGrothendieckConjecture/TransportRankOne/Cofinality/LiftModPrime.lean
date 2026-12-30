import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.UniversalCrossedHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Coordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SecondMomentDistributions.MM

variable {p : ℕ} [Fact p.Prime]

theorem exists_padic_lift_hom_mod_prime {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {R : ℕ} {b : Fin R → V}
    (hb : IsFreeProPBasis p V R b) (g : V →* Multiplicative (ZMod (p ^ 1))) (hg : IsLocallyConstant g) :
    ∃ l : F → ℤ_[p], IsHom p V l ∧
      ∀ v : V, PadicInt.toZModPow 1 (l v) = Multiplicative.toAdd (g v) := by
  classical
  haveI : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set c : Fin R → ZMod (p ^ 1) := fun r => Multiplicative.toAdd (g (b r)) with hc
  let g' : V →* Multiplicative (ZMod (p ^ 1)) :=
    { toFun := fun v => Multiplicative.ofAdd (∑ r, c r * abelianizationModPow hb 1 v r)
      map_one' := by simp [abelianizationModPow_one]
      map_mul' := fun v w => by
        simp only [abelianizationModPow_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, ofAdd_add] }
  have hg' : IsLocallyConstant g' :=
    (abelianizationModPow_lc hb 1).comp fun a => Multiplicative.ofAdd (∑ r, c r * a r)
  have hgen : ∀ i, g' (b i) = g (b i) := fun i => by
    show Multiplicative.ofAdd (∑ r, c r * abelianizationModPow hb 1 (b i) r) = g (b i)
    rw [abelianizationModPow_gen]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hc,
      ofAdd_toAdd]
  have huniq := (hb (Multiplicative (ZMod (p ^ 1))) (isPGroup_multiplicative_zmod_pow₃ p 1) (fun i => g (b i))).unique
    ⟨hg', hgen⟩ ⟨hg, fun _ => rfl⟩
  refine ⟨fun x => if hx : x ∈ V then ∑ r, ((c r).val : ℤ_[p]) * padicAbelianization hb ⟨x, hx⟩ r else 0,
    ⟨?_, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc0 : Continuous fun v : V => ∑ r, ((c r).val : ℤ_[p]) * padicAbelianization hb v r :=
      continuous_finsetSum _ fun r _ => continuous_const.mul ((continuous_apply r).comp (cl_ab_cont p hb))
    refine hc0.congr fun v => ?_
    simp only [Set.domRestrict_apply, dif_pos v.2]
  · intro x hx y hy
    simp only [dif_pos hx, dif_pos hy, dif_pos (V.mul_mem hx hy)]
    rw [show (⟨x * y, V.mul_mem hx hy⟩ : V) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, padicAbelianization_mul]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro v
    simp only [dif_pos v.2, Subtype.coe_eta, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val,
      padicAbelianization_spec]
    exact congrArg (fun φ : V →* Multiplicative (ZMod (p ^ 1)) => Multiplicative.toAdd (φ v)) huniq

end AbsoluteGrothendieck.TransportRankOne.Cof
