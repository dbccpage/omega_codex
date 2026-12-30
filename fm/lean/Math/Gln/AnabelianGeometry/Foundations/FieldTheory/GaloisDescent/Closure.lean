import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.CommutingSubgroup

noncomputable section

namespace PadicSections
namespace G

theorem descentCommutesOfGenerators_holds : DescentCommutesOfGenerators := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ g₁ g₂ al th _ hgeo ph hph hphc g x
  classical
  have := unramifiedOff_extension_isGalois (ka := ka₂) (K := K₂) l S₂
  have := unramifiedOff_extension_isGalois (ka := ka₁) (K := K₁) l S₁
  let Cs := TransportCommutingSubgroup al.toMulEquiv th
  have hCs : ∀ h, h ∈ Cs ↔ ∀ y, al h (th y) = th (h y) := fun h => Iff.rfl
  let D : Subgroup (hcGal ka₂ K₂ l S₂) :=
    { carrier := {h | hcActsAs ka₂ K₂ l S₂ h 0}
      mul_mem' := by
        intro a b ha hb y hy
        have h1 := ha y hy
        have h2 := hb y hy
        rw [pow_zero, pow_one] at h1 h2 ⊢
        rw [AlgEquiv.mul_apply, h2, h1]
      one_mem' := by
        intro y _
        simp
      inv_mem' := by
        intro a ha y hy
        have h1 := ha y hy
        rw [pow_zero, pow_one] at h1 ⊢
        show a.symm y = y
        rw [AlgEquiv.symm_apply_eq]
        exact h1.symm }
  have hDn : D.Normal := ⟨fun n hn h => geometricPartConjInvariant_holds ka₂ K₂ l S₂ n h hn⟩
  have hDC : D ≤ Cs := fun h hh => hgeo h hh
  have hphC : ph ∈ Cs := hphc
  let V : Subgroup (hcGal ka₂ K₂ l S₂) := MulAction.stabilizer _ x ⊓
    (MulAction.stabilizer (hcGal ka₁ K₁ l S₁) (th x)).comap al.toMulEquiv.toMonoidHom
  have hV : IsOpen (V : Set (hcGal ka₂ K₂ l S₂)) := by
    refine IsOpen.inter (stabilizer_isOpen_of_isIntegral x) ?_
    exact (stabilizer_isOpen_of_isIntegral (th x)).preimage al.continuous
  have hVx : ∀ v ∈ V, v x = x ∧ al v (th x) = th x := by
    intro v hv
    exact ⟨hv.1, hv.2⟩
  obtain ⟨m, hm, hNm⟩ := exists_fixing_constants_subset_of_isOpen (Nat.card ka₂) (D ⊔ V)
    (Subgroup.isOpen_mono le_sup_right hV) (fun h hh => by
      apply (le_sup_left : D ≤ D ⊔ V)
      intro y hy
      rw [pow_zero, pow_one]
      obtain ⟨n, hn, hyn⟩ := hy
      exact hh y ⟨n, hn, Subtype.ext (by push_cast; exact hyn)⟩)
  obtain ⟨j, hj⟩ := exists_aut_eq_frobenius_pow_on_constants ka₂ K₂ (hcM ka₂ K₂ l S₂) m hm g
  have hcq : ∀ y : hcM ka₂ K₂ l S₂, (y : AlgebraicClosure K₂) ∈ constSet ka₂ _ →
      ((y ^ Nat.card ka₂ : hcM ka₂ K₂ l S₂) : AlgebraicClosure K₂) ∈ constSet ka₂ _ := by
    intro y ⟨n, hn, hyn⟩
    refine ⟨n, hn, ?_⟩
    push_cast
    rw [← pow_mul, mul_comm, pow_mul, hyn]
  have hpj : ∀ i : ℕ, ∀ y : hcM ka₂ K₂ l S₂,
      (y : AlgebraicClosure K₂) ∈ constSet ka₂ _ → (ph ^ i) y = y ^ (Nat.card ka₂ ^ i) := by
    intro i
    induction i with
    | zero => intro y _; simp
    | succ i ih =>
      intro y hy
      rw [pow_succ, AlgEquiv.mul_apply, hph y hy, pow_one, ih _ (hcq y hy), ← pow_mul, pow_succ',
        mul_comm]
  have hk : (ph ^ j)⁻¹ * g ∈ D ⊔ V := by
    apply hNm
    intro y hy
    have hyc : (y : AlgebraicClosure K₂) ∈ constSet ka₂ _ :=
      ⟨m, hm, by
        have h1 := congrArg (fun z : hcM ka₂ K₂ l S₂ => (z : AlgebraicClosure K₂)) hy
        push_cast at h1
        exact h1⟩
    show (ph ^ j).symm (g y) = y
    rw [AlgEquiv.symm_apply_eq, hj y hy, hpj j y hyc]
  rw [← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul] at hk
  obtain ⟨d, hd, v, hv, hdv⟩ := hk
  have hg : g = (ph ^ j * d) * v := by
    rw [mul_assoc, hdv, mul_inv_cancel_left]
  have hc : ph ^ j * d ∈ Cs := Cs.mul_mem (Cs.pow_mem hphC j) (hDC hd)
  obtain ⟨hv1, hv2⟩ := hVx v hv
  rw [hg, map_mul, AlgEquiv.mul_apply, hv2, (hCs _).1 hc x, AlgEquiv.mul_apply (ph ^ j * d) v, hv1]

end G
end PadicSections

end
