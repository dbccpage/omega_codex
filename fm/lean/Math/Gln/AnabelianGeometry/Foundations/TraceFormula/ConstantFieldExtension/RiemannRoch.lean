import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Main
import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.TriangularSystem
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.RowVectorAction
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open B2

theorem riemannRochDualLattice_of_riemannRoch : B2.G0 → B2.RiemannRochForAdelicFamily → ConstantExtensionBaseChange.RiemannRochDualLattice := by
  rintro - hR ka K Om _ _ _ _ gen K0 om ψ k F g d D r hg ⟨E, e1, e2⟩ hr h
  have := F.1
  have a := adelic_dual hg
  have i1 : ∀ V, (dv g V)⁻¹.val = (g V).valᵀ := fun V => by rw [dv_apply_eq_inverseTransposeHom]; rfl
  have i2 : dv (dv g) = g := funext fun V => by rw [dv_apply_eq_inverseTransposeHom, dv_apply_eq_inverseTransposeHom]; exact Units.ext rfl
  obtain ⟨p, q, s⟩ := hR ka K Om gen K0 om ψ k F (dv g) (-d) D a ⟨-E, e1 ▸ map_neg (B.degHom ka K) E, fun V t ht => by
    rw [Finsupp.neg_apply, _root_.zpow_neg, ← e2 V t ht, ← det_transpose (g V).val, ← i1]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← det_mul, Units.mul_inv, det_one, map_one]⟩
  have o : h0 (dv (dv g)) (K0 - D) = 1 := by
    rw [i2]
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Subtype.ext ((h _ x.2).trans (h _ y.2).symm)⟩, ⟨⟨0, fun i V t _ => by simp [mv, cV]⟩⟩⟩
  obtain ⟨y, hy⟩ := s.1 o (mv (fun V => (dv g V).val) r) fun i => by
    have : mv (fun V => (dv g V).val) r i = ∑ j, fun V => (dv g V).val i j * r j V := by funext V; simp [mv]
    rw [this]
    exact sum_mem fun j _ => adele_mul_mem F.2.2.2.2.1 (entry_mem_adeles_of_isAdelicFamily a i j) (hr j)
  have hy' : ∀ i, (fun V => r i V - (y ᵥ* (g V).val) i) ∈ PadicSections.K.RrA D := fun i => by
    convert hy i using 1
    funext V
    show _ = ((dv g V)⁻¹.val *ᵥ ((dv g V).val *ᵥ (fun j => r j V) - y)) i
    rw [mulVec_sub, mulVec_mulVec, Units.inv_mul, one_mulVec, i1, mulVec_transpose]; rfl
  rw [o, sub_neg_eq_add, Nat.cast_one, mul_one] at q
  have q1 : (1 : ℚ) < Nat.card ka := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card ka)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le ((one_le_zpow_iff_right₀ q1).1 (le_of_le_of_eq (by exact_mod_cast Nat.pos_of_ne_zero p) q))
  rw [hb, zpow_natCast] at q
  refine ⟨b, hb.symm, Eq.trans (Nat.card_congr ((Equiv.subRight y).subtypeEquiv fun u => forall_congr' fun i => ?_)) (show h0 (dv g) D = _ by exact_mod_cast q)⟩
  rw [← Submodule.add_mem_iff_left _ (hy' i)]
  refine iff_of_eq (congrArg _ (funext fun V => ?_))
  show _ = ((dv g V)⁻¹.val *ᵥ (u - y)) i
  rw [i1, mulVec_transpose, sub_vecMul]
  simp
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
