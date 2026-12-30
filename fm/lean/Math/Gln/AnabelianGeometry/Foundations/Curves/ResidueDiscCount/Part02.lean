import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Part01
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.ZeroDivisorDegree
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.RestrictedPlace
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerLemmas
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.H

theorem order_norm_eq_sum_over_zeros_separable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : IsFunField Ω F) {x : F} (hx : Transcendental Ω x) (L : IntermediateField Ω F) (hL : L = Ω⟮x⟯)
    (hs : Algebra.IsSeparable L F)
    (f : F) (E : HDiv Ω F) (hD : ArtinSchreierPicard.IsPrincipalDivisorOf f E) (m : ℤ) (p q : Polynomial Ω) (hp : p.eval 0 ≠ 0)
    (hq : q.eval 0 ≠ 0) (hN : algebraMap L F (Algebra.norm L f) * aeval x q = x ^ m * aeval x p) :
    m = E.sum fun Q n => if Q.1.valuation x < 1 then n else 0 := by
  subst hL
  set L := Ω⟮x⟯
  haveI : FiniteDimensional L F := FunctionFieldTranscendence.fd hF.1 hF.2.1.choose_spec.1 hF.2.1.choose_spec.2 hx
  haveI := hs
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  obtain ⟨Q0, hQ0⟩ := PadicSections.Y.exists_zero_of_transcendental₂ hx
  set P := LNormA_res (F' := L) Q0 with hP
  letI : Algebra P.1 F := ((algebraMap L F).comp (algebraMap P.1 L)).toAlgebra
  haveI : IsScalarTower P.1 L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := place_isDiscreteValuationRing₂ (PadicSections.Y.isFunField_adjoin_transcendental₃ hF hx) P
  have hu := PadicSections.Y.isUnif_restrictPlace_generator hx0 Q0 hQ0
  have hNm := valuation_norm_eq_pow_divisor_norm P hF hu f hD.1 E hD.2
  set y : L := ⟨x, IntermediateField.mem_adjoin_simple_self Ω x⟩ with hy
  have hN' : Algebra.norm L f * aeval y q = y ^ m * aeval y p := by
    apply (algebraMap L F).injective
    rw [map_mul, map_mul, map_zpow₀, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
    exact hN
  have hv := congrArg P.1.valuation hN'
  rw [map_mul, map_mul, map_zpow₀, valuation_aeval_eq_one_of_eval_zero_ne₂ P y hu.1 q hq, valuation_aeval_eq_one_of_eval_zero_ne₂ P y hu.1 p hp, mul_one,
    mul_one, hNm] at hv
  have hv0 := Voc_unif_ne_zero P hu
  have e := zpow_right_injective₀ (zero_lt_iff.2 hv0) (ne_of_lt hu.1) hv
  rw [← e, divisor_norm_apply P E, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ => ?_
  exact if_congr (PadicSections.Y.restrictPlace_eq_iff_zero hx0 Q0 hQ0 Q) rfl rfl


def OrderOfNormSeparable : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (u f : F) (E : HDiv K F) (z : K)
  (m : ℤ) (p q : Polynomial K), IsFunField K F → Transcendental K u → Algebra.IsSeparable K⟮u⟯ F → ArtinSchreierPicard.IsPrincipalDivisorOf f E →
  p.eval z ≠ 0 → q.eval z ≠ 0 →
  algebraMap K⟮u⟯ F (Algebra.norm K⟮u⟯ f) * aeval u q = (u - algebraMap K F z) ^ m * aeval u p →
  m = E.sum fun Q n => if ArtinSchreierPicard.Val Q u z then n else 0

theorem orderOfNormSeparable_holds : OrderOfNormSeparable := by
  intro Ω F _ _ _ _ u f E z m p q hF hu hsep hD hp hq hN
  set x := u - algebraMap Ω F z with hxdef
  have hx : Transcendental Ω x := fun h => hu (by
    have := h.add (isAlgebraic_algebraMap (R := Ω) (A := F) z)
    rwa [hxdef, sub_add_cancel] at this)
  have hL : Ω⟮u⟯ = Ω⟮x⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      have e : u = x + algebraMap Ω F z := by rw [hxdef, sub_add_cancel]
      rw [e]; exact add_mem (IntermediateField.mem_adjoin_simple_self Ω x) (IntermediateField.algebraMap_mem _ z)
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact sub_mem (IntermediateField.mem_adjoin_simple_self Ω u) (IntermediateField.algebraMap_mem _ z)
  have hcomp : ∀ r : Polynomial Ω, aeval x (r.comp (X + C z)) = aeval u r := by
    intro r; rw [aeval_comp, map_add, aeval_X, aeval_C, hxdef, sub_add_cancel]
  have hev : ∀ r : Polynomial Ω, (r.comp (X + C z)).eval 0 = r.eval z := by
    intro r; rw [eval_comp]; simp
  have key := order_norm_eq_sum_over_zeros_separable hF hx _ hL hsep f E hD m (p.comp (X + C z)) (q.comp (X + C z)) (by rwa [hev])
    (by rwa [hev]) (by rw [hcomp, hcomp]; exact hN)
  rw [key]
  exact Finsupp.sum_congr fun Q _ => if_congr Iff.rfl rfl rfl

end PadicSections.G.LocalCurveModels
