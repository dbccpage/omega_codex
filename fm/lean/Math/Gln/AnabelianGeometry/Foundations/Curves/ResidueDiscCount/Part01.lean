import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Statements
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.ZeroDivisorDegree
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.RestrictedPlace
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerLemmas
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.H

theorem valuation_aeval_eq_one_of_eval_zero_ne₂ {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (P : HPlace Ω L) (y : L)
    (hy : P.1.valuation y < 1) (r : Polynomial Ω) (hr : r.eval 0 ≠ 0) : P.1.valuation (aeval y r) = 1 := by
  have hyP : y ∈ P.1 := (P.1.valuation_le_one_iff y).1 hy.le
  have hmem : ∀ s : Polynomial Ω, aeval y s ∈ P.1 := by
    intro s
    induction s using Polynomial.induction_on with
    | C a => rw [aeval_C]; exact P.2.1 a
    | add s t hs ht => rw [map_add]; exact P.1.add_mem _ _ hs ht
    | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact P.1.mul_mem _ _ h hyP
  have hc : P.1.valuation (algebraMap Ω L (r.coeff 0)) = 1 := by
    have h0 : r.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
    have h1 := P.2.1 (r.coeff 0)
    have h2 := P.2.1 (r.coeff 0)⁻¹
    have h3 := (P.1.valuation_le_one_iff _).2 h1
    have h4 := (P.1.valuation_le_one_iff _).2 h2
    rw [map_inv₀, map_inv₀] at h4
    have hne : P.1.valuation (algebraMap Ω L (r.coeff 0)) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (_root_.map_ne_zero _).2 h0
    exact le_antisymm h3 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h4)
  have e : aeval y r = algebraMap Ω L (r.coeff 0) + y * aeval y r.divX := by
    conv_lhs => rw [← X_mul_divX_add r]
    rw [map_add, map_mul, aeval_X, aeval_C]; ring
  have hlt : P.1.valuation (y * aeval y r.divX) < P.1.valuation (algebraMap Ω L (r.coeff 0)) := by
    rw [hc, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.1.valuation_le_one_iff _).2 (hmem _))) hy
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, hc]

theorem order_norm_eq_sum_over_zeros {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field F] [Algebra Ω F]
    (hF : IsFunField Ω F) {x : F} (hx : Transcendental Ω x) (L : IntermediateField Ω F) (hL : L = Ω⟮x⟯)
    (f : F) (E : HDiv Ω F) (hD : ArtinSchreierPicard.IsPrincipalDivisorOf f E) (m : ℤ) (p q : Polynomial Ω) (hp : p.eval 0 ≠ 0)
    (hq : q.eval 0 ≠ 0) (hN : algebraMap L F (Algebra.norm L f) * aeval x q = x ^ m * aeval x p) :
    m = E.sum fun Q n => if Q.1.valuation x < 1 then n else 0 := by
  subst hL
  set L := Ω⟮x⟯
  haveI : FiniteDimensional L F := FunctionFieldTranscendence.fd hF.1 hF.2.1.choose_spec.1 hF.2.1.choose_spec.2 hx
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  haveI : Algebra.IsSeparable L F := inferInstance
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

theorem orderOfNormAtPoint_holds : OrderOfNormAtPoint := by
  intro l _ Ω κ F _ _ _ _ b u f E z m p q hF hu hD hp hq hN
  haveI : IsAlgClosed Ω := b.ok.1.1
  haveI : CharZero Ω := RingHom.charZero b.j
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
  have key := order_norm_eq_sum_over_zeros hF hx _ hL f E hD m (p.comp (X + C z)) (q.comp (X + C z)) (by rwa [hev]) (by rwa [hev])
    (by rw [hcomp, hcomp]; exact hN)
  rw [key]
  exact Finsupp.sum_congr fun Q _ => if_congr Iff.rfl rfl rfl

end PadicSections.G.LocalCurveModels
