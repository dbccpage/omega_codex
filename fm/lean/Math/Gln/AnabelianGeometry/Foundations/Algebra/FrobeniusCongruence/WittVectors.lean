import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements

noncomputable section

namespace PadicSections
namespace G
namespace WittVectorFrobeniusCongruence

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem teich_pow (om : TeichmullerMapData k p) (x : AlgebraicClosure k) :
    ∀ n : ℕ, om.om (x ^ (n + 1)) = om.om x ^ (n + 1)
  | 0 => by simp
  | n + 1 => by rw [pow_succ, om.mul, teich_pow om x n, ← pow_succ]

theorem exists_padicInt_pow_sub_self_eq_mul (f : ℕ) (x : ℤ_[p]) : ∃ z : ℤ_[p], x ^ (p ^ f) - x = (p : ℤ_[p]) * z := by
  have h : x ^ (p ^ f) - x ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub,
      map_pow, ZMod.pow_card_pow, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h
  exact ⟨z, by rw [← hz, mul_comm]⟩


theorem w_cong (om : TeichmullerMapData k p) (f : ℕ) :
    ∀ w : TeichmullerWittSubring k om (p ^ f), ∃ b : TeichmullerWittSubring k om (p ^ f), w ^ (p ^ f) - w = (p : TeichmullerWittSubring k om (p ^ f)) * b := by
  intro w
  set I : Ideal (TeichmullerWittSubring k om (p ^ f)) := Ideal.span {(p : TeichmullerWittSubring k om (p ^ f))}
  suffices h : w ^ (p ^ f) - w ∈ I by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨b, by rw [← hb, mul_comm]⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  by_cases hnt : Nontrivial (TeichmullerWittSubring k om (p ^ f) ⧸ I)
  · have hp0 : ((p : ℕ) : TeichmullerWittSubring k om (p ^ f) ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have : CharP (TeichmullerWittSubring k om (p ^ f) ⧸ I) p :=
      (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
    have key : ∀ (x : PadicAlgCl p) (hx : x ∈ TeichmullerWittSubring k om (p ^ f)),
        Ideal.Quotient.mk I (⟨x, hx⟩ : TeichmullerWittSubring k om (p ^ f)) ^ (p ^ f) =
          Ideal.Quotient.mk I (⟨x, hx⟩ : TeichmullerWittSubring k om (p ^ f)) := by
      intro x hx
      induction hx using Subring.closure_induction with
      | mem x hx =>
        rcases hx with ⟨z, -, rfl⟩ | ⟨y, hy, rfl⟩
        · obtain ⟨z', hz'⟩ := exists_padicInt_pow_sub_self_eq_mul (p := p) f z
          have hm : ((z' : ℚ_[p]) : PadicAlgCl p) ∈ TeichmullerWittSubring k om (p ^ f) :=
            Subring.subset_closure (Or.inl ⟨z', Set.mem_univ _, rfl⟩)
          rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          have he : (⟨_, Subring.subset_closure (Or.inl ⟨z, Set.mem_univ _, rfl⟩)⟩ :
              TeichmullerWittSubring k om (p ^ f)) ^ (p ^ f) - ⟨_, Subring.subset_closure (Or.inl ⟨z, Set.mem_univ _, rfl⟩)⟩
              = (p : TeichmullerWittSubring k om (p ^ f)) * ⟨_, hm⟩ := by
            apply Subtype.ext
            simp only [SubmonoidClass.coe_pow, AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_natCast]
            have h2 := congrArg (fun t : ℤ_[p] => ((t : ℚ_[p]) : PadicAlgCl p)) hz'
            simp only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_natCast,
              map_sub, map_pow, map_mul, map_natCast] at h2
            exact h2
          rw [he]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
        · rw [← map_pow]
          congr 1
          apply Subtype.ext
          simp only [SubmonoidClass.coe_pow]
          have h1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
          rw [← Nat.sub_add_cancel h1, ← teich_pow, Nat.sub_add_cancel h1, hy]
      | zero => rw [show (⟨0, _⟩ : TeichmullerWittSubring k om (p ^ f)) = 0 from rfl, map_zero, zero_pow]
                exact (pow_pos (Fact.out : p.Prime).pos f).ne'
      | one => rw [show (⟨1, _⟩ : TeichmullerWittSubring k om (p ^ f)) = 1 from rfl, map_one, one_pow]
      | add x y hx hy h1 h2 =>
        rw [show (⟨x + y, _⟩ : TeichmullerWittSubring k om (p ^ f)) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add,
          ← iterateFrobenius_def, map_add, iterateFrobenius_def, iterateFrobenius_def, h1, h2]
      | neg x hx h1 =>
        rw [show (⟨-x, _⟩ : TeichmullerWittSubring k om (p ^ f)) = -⟨x, hx⟩ from rfl, map_neg,
          ← iterateFrobenius_def, map_neg, iterateFrobenius_def, h1]
      | mul x y hx hy h1 h2 =>
        rw [show (⟨x * y, _⟩ : TeichmullerWittSubring k om (p ^ f)) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, mul_pow, h1, h2]
    rw [map_sub, map_pow, key w.1 w.2, sub_self]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

end WittVectorFrobeniusCongruence
end G
end PadicSections
