import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.CharacteristicZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

open Polynomial

namespace PadicSections
namespace K

section
variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra K F] [Algebra k F]
  [IsScalarTower k K F]

theorem ClTorB_alg (hb : Function.Bijective (algebraMap k K)) {a : F} (ha : IsAlgebraic K a) :
    IsAlgebraic k a := by
  obtain ⟨P, hP0, hP⟩ := ha
  let e := RingEquiv.ofBijective (algebraMap k K) hb
  refine ⟨P.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 hP0, ?_⟩
  have hc : (algebraMap k K).comp e.symm.toRingHom = RingHom.id K := by
    ext c
    exact e.apply_symm_apply c
  have hm : (P.map e.symm.toRingHom).map (algebraMap k K) = P := by
    rw [Polynomial.map_map, hc, Polynomial.map_id]
  rw [← hm, Polynomial.aeval_map_algebraMap] at hP
  exact hP

theorem ClTorB_funField (hb : Function.Bijective (algebraMap k K)) (hF : B.IsFunField k F) :
    B.IsFunField K F := by
  obtain ⟨⟨s, hs⟩, ⟨x, hx, halg⟩, hcl⟩ := hF
  refine ⟨⟨s, ?_⟩, ⟨x, fun h => hx (ClTorB_alg hb h), ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin k (s : Set F) ≤
        (IntermediateField.adjoin K (s : Set F)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      exact (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin _ _ hw)
    have hz : z ∈ IntermediateField.adjoin k (s : Set F) := by
      rw [hs]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars k).1 (hle hz)
  · have hle : IntermediateField.adjoin k ({x} : Set F) ≤
        (IntermediateField.adjoin K ({x} : Set F)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      exact (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin _ _ hw)
    refine ⟨fun a => ?_⟩
    obtain ⟨P, hP0, hP⟩ := halg.isAlgebraic a
    let i : IntermediateField.adjoin k ({x} : Set F) →+* IntermediateField.adjoin K ({x} : Set F) :=
      { toFun := fun y => ⟨y.1, hle y.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hi : (algebraMap (IntermediateField.adjoin K ({x} : Set F)) F).comp i =
        algebraMap (IntermediateField.adjoin k ({x} : Set F)) F := RingHom.ext fun _ => rfl
    refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).2 hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hi, ← Polynomial.aeval_def]
    exact hP
  · intro a ha
    obtain ⟨c, hc⟩ := hcl a (ClTorB_alg hb ha)
    exact ⟨algebraMap k K c, by rw [← IsScalarTower.algebraMap_apply]; exact hc⟩

open AbsoluteGrothendieck.ResiduesAndForms.C.Res in
theorem ClTorB_ord (q : ℕ) {f : F} {E : B.HDiv k F} (h : B.IsDivOf k F f (q • E))
    (V : Place K F) : (q : ℤ) ∣ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f := by
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord
  split_ifs with hV
  · obtain ⟨t, ht, hv⟩ := hV.choose_spec
    let W : B.HPlace k F := ⟨V.1, fun c => by
      rw [IsScalarTower.algebraMap_apply k K F]; exact V.2.1 _, V.2.2⟩
    have h1 : V.1.valuation f = V.1.valuation t ^ ((q • E) W) := h W t ⟨ht.2.1, ht.2.2⟩
    have h3 : (q • E) W = (q : ℤ) * E W := by rw [Finsupp.smul_apply, nsmul_eq_mul]
    have hne : V.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht.1
    have h2 : V.1.valuation t ^ hV.choose = V.1.valuation t ^ ((q : ℤ) * E W) := by
      rw [← hv, h1, h3]
    rw [(zpow_right_strictAnti₀ (zero_lt_iff.2 hne) ht.2.1).injective h2]
    exact dvd_mul_right _ _
  · exact dvd_zero _

end

theorem ClTorB_char (k : Type) [Field k] (hk : PadicSections.V.IsAlgebraicOverFiniteField k) : ∃ p : ℕ, p.Prime ∧ CharP k p := by
  obtain ⟨p, hp⟩ := CharP.exists k
  refine ⟨p, ?_, hp⟩
  rcases CharP.char_is_prime_or_zero k p with h | h
  · exact h
  · exfalso
    subst h
    haveI : CharZero k := CharP.charP_zero_iff_charZero k |>.1 hp
    have h2 : IsIntegral ℤ (algebraMap ℚ k 2⁻¹) := by
      have := hk (2⁻¹ : k)
      rwa [map_inv₀, map_ofNat]
    have hq : IsIntegral ℤ (2⁻¹ : ℚ) :=
      (isIntegral_algHom_iff ((Algebra.ofId ℚ k).restrictScalars ℤ)
        (algebraMap ℚ k).injective).1 h2
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
    have h3 : ((2 * y : ℤ) : ℚ) = 1 := by
      push_cast
      rw [show ((y : ℤ) : ℚ) = algebraMap ℤ ℚ y from rfl, hy]
      norm_num
    have h4 : 2 * y = 1 := by exact_mod_cast h3
    omega

theorem ClTorB_fin (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hk : PadicSections.V.IsAlgebraicOverFiniteField k) (hF : B.IsFunField k F) (N : ℕ) (hN : 1 ≤ N) :
    Finite (B.Pic0Tors k F N) := by
  obtain ⟨p, hp, hc⟩ := ClTorB_char k hk
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  haveI : Algebra.IsAlgebraic (ZMod p) k :=
    ⟨fun x => (IsIntegral.tower_top (A := ZMod p) (hk x)).isAlgebraic⟩
  haveI : IsAlgClosure (ZMod p) k := ⟨inferInstance, inferInstance⟩
  let e : k ≃ₐ[ZMod p] AbsoluteGrothendieck.ClassGroupPTorsion.Fb p := IsAlgClosure.equiv (ZMod p) k (AlgebraicClosure (ZMod p))
  letI : Algebra k (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) := e.toRingEquiv.toRingHom.toAlgebra
  letI : Algebra (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) F := ((algebraMap k F).comp e.symm.toRingEquiv.toRingHom).toAlgebra
  haveI : IsScalarTower k (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) F := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k F c = algebraMap k F (e.symm (e c))
    rw [e.symm_apply_apply]
  have hb : Function.Bijective (algebraMap k (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p)) := e.bijective
  have hF' := ClTorB_funField hb hF
  obtain ⟨_, hT, hfd⟩ := ClTorA_setup hF'
  obtain ⟨g, hg, -⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.riemannRochLargeDegree_holds₂ (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) F
  have hq : ∀ q : ℕ, q.Prime → {x : B.PicardZero k F | q • x = 0}.Finite := by
    intro q hq
    haveI : Fact q.Prime := ⟨hq⟩
    refine finite_pic0_prime_torsion_of_kummer_bound q hq (2 * g) ?_
    intro r fs hne hind hdiv
    refine AbsoluteGrothendieck.ClassGroupPTorsion.picardPRankBoundFiniteField_holds q p F g r fs hg ⟨hne, hind⟩ fun i V => ?_
    obtain ⟨E, hE⟩ := hdiv i
    exact ClTorB_ord (K := AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) q hE V
  exact (finite_torsion_of_finite_prime_torsion hq N hN).to_subtype

end K
end PadicSections
