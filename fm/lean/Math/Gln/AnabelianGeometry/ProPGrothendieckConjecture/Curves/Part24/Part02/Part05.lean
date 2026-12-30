import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

namespace ProPGrothendieck.CurveTowers.X.E
open Multiplicative ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem curve_towers_aux_property_holds : NormOfFewConditions := by
  intro p hp Y P O le
  obtain ⟨I, h⟩ := intersection_numbers_exist p Y
  obtain ⟨a, b, -, c, -⟩ := h _ P.isOpen
  have ho : ∀ y : P.toSubgroup, IsZeroExtendedHom P.toSubgroup (I _ y) := fun y => (a _).2 ⟨_, y.2, rfl⟩
  have km : ∀ x : ℤ_[p], (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := fun x => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have : O.toSubgroup.FiniteIndex := have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen; Subgroup.finiteIndex_of_finite_quotient
  let _ := (O.toSubgroup.subgroupOf P).fintypeQuotientOfFiniteIndex
  choose! d hd using fun (q : P.toSubgroup ⧸ O.toSubgroup.subgroupOf P) (o : ∃ d : P.toSubgroup, ∀ y : P.toSubgroup, y = q → ¬ (p : ℤ_[p]) ∣ I P d y) => o
  refine ⟨(Finset.univ.image d), Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm, fun e ce z => ?_⟩
  obtain ⟨f, f1, f2⟩ := IR.exists_extension_of_additive_on_open P.isOpen (fun y : P.toSubgroup => (e y).toAdd) ce (map_mul e)
  obtain ⟨y, m, rfl⟩ := (a f).1 f1
  obtain ⟨g, x, l, -, B, E⟩ := exists_surface_generators_dual_basis Y P.isOpen
  replace E : ∀ (w : P.toSubgroup) y, PadicInt.toZMod (I P w y) = ∑ i, PadicInt.toZMod (l i y) * PadicInt.toZMod (I P w (x i)) := fun w y => by
    rw [show I P w y = ∑ i, l i y * I P w (x i) from zC_injective (by simpa using E _ (isForm_padicComplex_comp (ho w)) y)]; simp
  let π : P.toSubgroup →* Multiplicative (_ → ZMod p) := .mk' (fun y => ofAdd fun i => PadicInt.toZMod (l i y)) fun u v => congrArg ofAdd (funext fun i => (congrArg _ ((B i).1.2.2 _ u.2 _ v.2)).trans (map_add _ _ _))
  obtain ⟨w, n, o⟩ : π ⟨y, m⟩ ∈ (O.toSubgroup.subgroupOf P).map π := by_contra fun n => by
    obtain ⟨φ, n, u⟩ := (AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup' ((O.toSubgroup.subgroupOf P).map π))).exists_dual_map_eq_bot_of_notMem (x := (π ⟨y, m⟩).toAdd) n inferInstance
    obtain ⟨v, k, t⟩ := (a (∑ i, ((φ (Pi.single i 1)).val : ℤ_[p]) • l i)).1 (Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (B i).1)))
    refine hd (⟨y, m⟩ : P.toSubgroup) ⟨⟨v, k⟩, fun w r s => n ?_⟩ _ rfl (by rw [b, f2]; exact (z _ (Finset.mem_image_of_mem d (Finset.mem_univ _))).neg_right)
    rw [← mul_inv_cancel_left w ⟨y, m⟩, map_mul, toAdd_mul, map_add, show φ (π (_ * _)).toAdd = 0 from u.le ⟨_, ⟨_, QuotientGroup.eq.1 r, rfl⟩, rfl⟩, add_zero, ← (km _).1 s, t, LinearMap.pi_apply_eq_sum_univ]
    simp [π, mul_comm, -ZMod.natCast_val, ZMod.natCast_zmod_val, Pi.single_apply, eq_comm, show ∀ i, (Pi.single i 1 : _ → ZMod p) = fun j => if j = i then 1 else 0 from fun i => funext fun j => Pi.single_apply _ _ _]
  obtain ⟨-, k, t⟩ := c _ le O.isOpen w n
  obtain ⟨L, r⟩ := exists_monoidHom_eq_form k
  refine ⟨L, (continuous_ofAdd.comp (k.1.comp continuous_subtype_val)).congr r, fun u v s => (km _).2 ?_⟩
  have : (∏ᶠ q : P.toSubgroup ⧸ O.toSubgroup.subgroupOf P, L (MulAut.conjNormal q.out.1 u)).toAdd = I P w v := by
    rw [s, t u fun y _ => O.isNormal'.conj_mem' _ u.2 y, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, toAdd_prod]
    refine Fintype.sum_equiv (.inv _) _ _ fun q => (r _).symm.trans ?_
    simpa [mul_assoc] using (congrFun (form_comp_conj k (y := (q⁻¹.out⁻¹ * q.out⁻¹ :).1) ((QuotientGroup.eq (s := O.toSubgroup.subgroupOf P)).1 (by simp))) (q.out * u * q.out⁻¹)).symm
  rw [this, ← f2, b, b y, map_sub, map_neg, map_neg, E, E v y, sub_eq_zero]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (· * _) (congrFun o i))
end ProPGrothendieck.CurveTowers.X.E
