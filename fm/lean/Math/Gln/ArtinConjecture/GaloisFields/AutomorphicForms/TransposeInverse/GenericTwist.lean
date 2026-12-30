import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountGenericTwist
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenericityThetaTwist
section
variable {R : Type} [Field R] {n : ℕ}

def w0 : GL (Fin n) R :=
  ⟨(1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id, (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id,
    by ext i j; simp [mul_apply, one_apply, Fin.rev_eq_iff],
    by ext i j; simp [mul_apply, one_apply, Fin.rev_eq_iff]⟩

theorem w0_inv : (w0 : GL (Fin n) R)⁻¹ = w0 := Units.ext rfl

theorem w0_conj (g : GL (Fin n) R) (i j : Fin n) :
    (w0 * g * w0⁻¹).val i j = g.val (Fin.rev i) (Fin.rev j) := by
  rw [w0_inv, Units.val_mul, Units.val_mul]
  simp [w0, mul_apply, one_apply, Fin.rev_eq_iff]
  rw [Finset.sum_eq_single (Fin.rev i) (fun b _ hb => if_neg fun e => hb (by rw [e, Fin.rev_rev]))
    (fun h => absurd (Finset.mem_univ _) h), Fin.rev_rev, if_pos rfl]

theorem uni_inv (u : GL (Fin n) R) (h1 : u.val.BlockTriangular id) (h2 : ∀ i, u.val i i = 1) :
    u⁻¹.val.BlockTriangular id ∧ (∀ i, u⁻¹.val i i = 1) ∧
      ∀ i j : Fin n, i.val + 1 = j.val → u⁻¹.val i j = -u.val i j := by
  haveI : Invertible u.val := u.invertible
  have t : u⁻¹.val.BlockTriangular id := by
    have e : u⁻¹.val = u.val⁻¹ := by simp
    rw [e]; exact blockTriangular_inv_of_blockTriangular h1
  have hm : ∀ i j, ∑ k, u.val i k * u⁻¹.val k j = (1 : Matrix (Fin n) (Fin n) R) i j := fun i j => by
    rw [← mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have d : ∀ i, u⁻¹.val i i = 1 := fun i => by
    have := hm i i
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h), h2, one_mul,
      one_apply_eq] at this
    · exact this
    · rcases lt_or_gt_of_ne hk with h | h
      · rw [h1 h, zero_mul]
      · rw [t h, mul_zero]
  refine ⟨t, d, fun i j hij => ?_⟩
  have hne : i ≠ j := fun e => by subst e; omega
  have := hm i j
  rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hne (fun k _ hk => ?_), h2, d, one_mul,
    mul_one, one_apply_ne hne] at this
  · exact eq_neg_of_add_eq_zero_left this
  · rcases lt_or_gt_of_ne hk.1 with h | h
    · rw [h1 h, zero_mul]
    · have : j < k := by
        have h' : k.val ≠ j.val := fun e => hk.2 (Fin.ext e)
        have h'' : i.val < k.val := h
        show j.val < k.val
        omega
      rw [t this, mul_zero]

open ArtinGalois.Fam

theorem transposeInverse_involutive (g : GL (Fin n) R) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g := by
  rw [← inv_inv (inverseTransposeHom₄ g), ← map_inv (inverseTransposeHom₄ : GL (Fin n) R →* GL (Fin n) R)]
  exact Units.ext (transpose_transpose _)

theorem rev_th (u : GL (Fin n) R) (h1 : u.val.BlockTriangular id) (h2 : ∀ i, u.val i i = 1) :
    (w0 * inverseTransposeHom₄ u * w0⁻¹).val.BlockTriangular id ∧ (∀ i, (w0 * inverseTransposeHom₄ u * w0⁻¹).val i i = 1) ∧
      (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then (w0 * inverseTransposeHom₄ u * w0⁻¹).val i j else 0) =
        -∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0 := by
  obtain ⟨t, d, s⟩ := uni_inv u h1 h2
  have k : ∀ i j, (w0 * inverseTransposeHom₄ u * w0⁻¹).val i j = u⁻¹.val (Fin.rev j) (Fin.rev i) := fun i j => by
    rw [w0_conj]; rfl
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [k]; exact t (Fin.rev_lt_rev.2 hij)
  · rw [k]; exact d _
  · simp only [k]
    rw [← Finset.sum_neg_distrib, Finset.sum_comm, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    have ha := a.isLt
    have hb := b.isLt
    by_cases h : a.val + 1 = b.val
    · rw [if_pos h, if_pos (by simp only [Fin.val_rev]; omega), s a b h]
    · rw [if_neg h, if_neg (by simp only [Fin.val_rev]; omega), neg_zero]
end

theorem genTw : ArtinGalois.Fam.GenTw := by
  unfold ArtinGalois.Fam.GenTw
  rintro x n σ σ' ⟨e, he⟩ hσ ψ hc hψ
  obtain ⟨W, ⟨L, a, hL, rfl⟩, hW⟩ := hσ (ψ.mulShift (-1)) (hc.comp (continuous_const.mul continuous_id)) (fun h => hψ (DFunLike.ext _ _ fun t => by
    have := DFunLike.congr_fun h (-t)
    rw [AddChar.mulShift_apply, neg_one_mul, neg_neg, AddChar.one_apply] at this
    exact this.trans (AddChar.one_apply t).symm))
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hW
  let w : GL (Fin n) x.K := w0
  refine ⟨_, ⟨L ∘ₗ σ.π w ∘ₗ e.toLinearMap, e.symm a, fun u h1 h2 b => ?_, rfl⟩, fun h => hg ?_⟩
  · obtain ⟨k1, k2, k3⟩ := rev_th u h1 h2
    have hw : w * ArtinGalois.Fam.inverseTransposeHom₄ u = (w * ArtinGalois.Fam.inverseTransposeHom₄ u * w⁻¹) * w := by group
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, ← Module.End.mul_apply, ← map_mul, hw, map_mul, Module.End.mul_apply, hL _ k1 k2, k3,
      AddChar.mulShift_apply, neg_one_mul, neg_neg]
  · have := congrFun h (ArtinGalois.Fam.inverseTransposeHom₄ (w⁻¹ * g))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.zero_apply] at this
    rw [he, transposeInverse_involutive, LinearEquiv.apply_symm_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at this
    exact this

end ArtinGaloisProofs.GenericityThetaTwist

theorem ArtinGalois.Fam.genTw_holds : ArtinGalois.Fam.GenTw := ArtinGaloisProofs.GenericityThetaTwist.genTw
