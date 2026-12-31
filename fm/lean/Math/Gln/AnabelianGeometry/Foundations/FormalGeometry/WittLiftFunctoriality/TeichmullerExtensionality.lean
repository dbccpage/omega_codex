import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings

noncomputable section

namespace PadicSections
namespace G
namespace ModelInclusionHomEquality

open Polynomial KummerReductionSourceData WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem fix_mem [Finite k] {q : ℕ} (hq : q = Nat.card k) (y : AlgebraicClosure k) (hy : y ^ q = y) :
    ∃ a : k, algebraMap k (AlgebraicClosure k) a = y := by
  classical
  let _ := Fintype.ofFinite k
  have h1 : 1 < q := hq ▸ Finite.one_lt_card
  set Q : (AlgebraicClosure k)[X] := X ^ q - X with hQ
  have hQ0 : Q ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ h1
  have hdeg : Q.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq _ h1
  have hroot : ∀ z : AlgebraicClosure k, z ∈ Q.roots.toFinset ↔ z ^ q = z := by
    intro z
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot, hQ]
    simp [sub_eq_zero]
  have hsub : Finset.univ.image (algebraMap k (AlgebraicClosure k)) ⊆ Q.roots.toFinset := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
    rw [hroot, ← map_pow, hq, ← Fintype.card_eq_nat_card, FiniteField.pow_card]
  have hcard : Q.roots.toFinset.card ≤ (Finset.univ.image (algebraMap k (AlgebraicClosure k))).card := by
    rw [Finset.card_image_of_injective _ (algebraMap k (AlgebraicClosure k)).injective,
      Finset.card_univ, Fintype.card_eq_nat_card, ← hq]
    exact (Multiset.toFinset_card_le _).trans (hdeg ▸ card_roots' Q)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hy' : y ∈ Q.roots.toFinset := (hroot y).mpr hy
  rw [← heq] at hy'
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hy'
  exact ⟨a, ha⟩

theorem hom_eq [Finite k] (om : TeichmullerMapData k p) {q : ℕ} (hq : q = Nat.card k) {L : Type} [Field L]
    [CharP L p] (f g : ConstructionWittRing om q →+* L) (h : ∀ a : k, f (tk om q a) = g (tk om q a)) : f = g := by
  ext ⟨x, hx⟩
  have hx' : x ∈ Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪
      om.om '' {x | x ^ q = x}) := hx
  refine Subring.closure_induction (p := fun x hx => f ⟨x, hx⟩ = g ⟨x, hx⟩) ?_ ?_ ?_ ?_ ?_ ?_ hx'
  · rintro x (⟨z, -, rfl⟩ | ⟨y, hy, rfl⟩)
    · have hm := PadicInt.sub_zmodRepr_mem z
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
      obtain ⟨w, hw⟩ := hm
      have hwm : ((w : ℚ_[p]) : PadicAlgCl p) ∈ TeichmullerWittSubring k om q :=
        Subring.subset_closure (Or.inl ⟨w, trivial, rfl⟩)
      have he : (⟨((z : ℚ_[p]) : PadicAlgCl p), Subring.subset_closure (Or.inl ⟨z, trivial, rfl⟩)⟩ :
          ConstructionWittRing om q) = (z.zmodRepr : ConstructionWittRing om q) + (p : ConstructionWittRing om q) * ⟨_, hwm⟩ := by
        apply Subtype.ext
        have hz : z = (z.zmodRepr : ℤ_[p]) + w * p := by rw [hw]; ring
        simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_natCast]
        conv_lhs => rw [hz]
        push_cast
        ring
      rw [he]
      simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero L p, zero_mul]
    · obtain ⟨a, ha⟩ := fix_mem hq y hy
      subst ha
      have hmem : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om q :=
        Subring.subset_closure (Or.inr (Set.mem_image_of_mem _ hy))
      have he : (⟨om.om (algebraMap k (AlgebraicClosure k) a), hmem⟩ : ConstructionWittRing om q) = tk om q a := by
        unfold tk
        rw [dif_pos hmem]
      exact (congrArg f he).trans ((h a).trans (congrArg g he).symm)
  · exact (map_zero f).trans (map_zero g).symm
  · exact (map_one f).trans (map_one g).symm
  · intro x y hx hy h1 h2
    exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· + ·) h1 h2).trans (map_add g _ _).symm)
  · intro x hx h1
    exact (map_neg f ⟨x, hx⟩).trans ((congrArg _ h1).trans (map_neg g _).symm)
  · intro x y hx hy h1 h2
    exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· * ·) h1 h2).trans (map_mul g _ _).symm)

theorem hom_eq_Rk [Finite k] (om : TeichmullerMapData k p) {q : ℕ} (hq : q = Nat.card k) (κ : ℕ) {L : Type}
    [Field L] [CharP L p] (f g : WittLevelRing om q κ →+* L)
    (h : ∀ a : k, f (Ideal.Quotient.mk _ (tk om q a)) = g (Ideal.Quotient.mk _ (tk om q a))) :
    f = g :=
  Ideal.Quotient.ringHom_ext (hom_eq om hq _ _ h)

end ModelInclusionHomEquality
end G
end PadicSections
