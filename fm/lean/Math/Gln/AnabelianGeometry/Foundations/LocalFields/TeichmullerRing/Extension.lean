import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerRingExtensionProof

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem root_of_pow_card {k : Type} [Field k] [Finite k] (q : ℕ)
    (hq : q = Nat.card k) (b : AlgebraicClosure k) (hb : b ^ q = b) :
    ∃ a : k, algebraMap k (AlgebraicClosure k) a = b := by
  let _ := Fintype.ofFinite k
  have hq' : Fintype.card k = q := by rw [hq, Nat.card_eq_fintype_card]
  set P : k[X] := X ^ q - X with hPdef
  have hr : P.roots = Finset.univ.val := by
    rw [hPdef, ← hq']; exact FiniteField.roots_X_pow_card_sub_X k
  have h1 : 1 < q := hq' ▸ Fintype.one_lt_card
  have hdeg : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq k h1
  have hne : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k h1
  have hc : Multiset.card P.roots = P.natDegree := by
    rw [hr, hdeg, Finset.card_val, Finset.card_univ, hq']
  have hP := C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  have hev := congrArg (Polynomial.aeval b) hP
  rw [map_mul, map_multiset_prod] at hev
  have h0 : Polynomial.aeval b P = 0 := by simp [hPdef, hb]
  rw [h0] at hev
  rcases mul_eq_zero.mp hev with h | h
  · exfalso
    rw [aeval_C, map_eq_zero_iff _ (algebraMap k (AlgebraicClosure k)).injective,
      leadingCoeff_eq_zero] at h
    exact hne h
  · rw [Multiset.prod_eq_zero_iff] at h
    obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp h
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hc
    refine ⟨a, ?_⟩
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hc0
    exact hc0.symm


theorem teichmullerRingExtension_holds : PadicSections.G.GeoOfGalS.TruncatedWittRingHomExt := by
  intro p _ k _ _ _ om q κ hq B _ hp f g hfg
  refine Ideal.Quotient.ringHom_ext ?_
  ext ⟨x, hx⟩
  simp only [RingHom.comp_apply]
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨z, -, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
        (PadicInt.maximalIdeal_eq_span_p (p := p) ▸ PadicInt.sub_zmodRepr_mem z)
      have hz : z = (z.zmodRepr : ℤ_[p]) + (p : ℤ_[p]) * y := by
        rw [mul_comm, hy]; ring
      let ey : ConstructionWittRing om q := ⟨((y : ℚ_[p]) : PadicAlgCl p),
        Subring.subset_closure (Or.inl ⟨y, trivial, rfl⟩)⟩
      have he : (⟨((z : ℚ_[p]) : PadicAlgCl p), Subring.subset_closure (Or.inl ⟨z, trivial, rfl⟩)⟩ :
          ConstructionWittRing om q) = (z.zmodRepr : ConstructionWittRing om q) + (p : ConstructionWittRing om q) * ey := by
        apply Subtype.ext
        simp only [ey, Subring.coe_add, Subring.coe_mul, Subring.coe_natCast]
        conv_lhs => rw [hz]
        push_cast
        rfl
      rw [he]
      simp [hp]
    · obtain ⟨a, rfl⟩ := root_of_pow_card q hq b hb
      have he : (⟨om.om (algebraMap k (AlgebraicClosure k) a),
          Subring.subset_closure (Or.inr ⟨_, hb, rfl⟩)⟩ : ConstructionWittRing om q) = tk om q a := by
        unfold tk
        rw [dif_pos (show om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om q from
          Subring.subset_closure (Or.inr ⟨_, hb, rfl⟩))]
      rw [he]
      exact hfg a
  | zero =>
    show f (Ideal.Quotient.mk _ 0) = g (Ideal.Quotient.mk _ 0)
    simp
  | one =>
    show f (Ideal.Quotient.mk _ 1) = g (Ideal.Quotient.mk _ 1)
    simp
  | add x y hx hy ihx ihy =>
    have := congrArg₂ (· + ·) ihx ihy
    simp only [← map_add] at this
    exact this
  | neg x hx ih =>
    have := congrArg (- ·) ih
    simp only [← map_neg] at this
    exact this
  | mul x y hx hy ihx ihy =>
    have := congrArg₂ (· * ·) ihx ihy
    simp only [← map_mul] at this
    exact this

end TeichmullerRingExtensionProof
end G
end PadicSections
