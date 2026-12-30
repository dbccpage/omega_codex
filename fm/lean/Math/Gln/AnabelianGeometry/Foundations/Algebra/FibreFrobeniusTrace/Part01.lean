import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.ResiduePart01
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.SmallElementsDivisible

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsW

open Polynomial KummerReductionSourceData WittFunctionFieldModel OmExR WResA

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem two_le (Q F : ℕ) (hQ : Q = p ^ F) (hF : 1 ≤ F) : 2 ≤ Q := by
  rw [hQ]
  calc 2 ≤ p := (Fact.out : p.Prime).two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ F := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hF

theorem divp (om : TeichmullerMapData k p) (Q F : ℕ) (hQ : Q = p ^ F) (hF : 1 ≤ F) (w : TeichmullerWittSubring k om Q)
    (hw : ‖(w : PadicAlgCl p)‖ < 1) : ∃ v : TeichmullerWittSubring k om Q, w = (p : TeichmullerWittSubring k om Q) * v := by
  obtain ⟨ε, hε, hsm⟩ := WResN.small_div om Q (two_le Q F hQ hF)
  have hit : ∀ m : ℕ, ∃ v : TeichmullerWittSubring k om Q, w ^ (Q ^ m) = w + (p : TeichmullerWittSubring k om Q) * v := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨u, hu⟩ := WResF.fp_all om Q F hQ (w ^ (Q ^ m))
      refine ⟨v + u, ?_⟩
      rw [pow_succ, pow_mul, hu, hv]
      ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hw
  obtain ⟨v, hv⟩ := hit n
  have hle : n ≤ Q ^ n := (Nat.lt_pow_self (by have := two_le Q F hQ hF; omega)).le
  have hsmall : ‖((w ^ (Q ^ n) : TeichmullerWittSubring k om Q) : PadicAlgCl p)‖ < ε := by
    rw [show ((w ^ (Q ^ n) : TeichmullerWittSubring k om Q) : PadicAlgCl p) = (w : PadicAlgCl p) ^ (Q ^ n) from rfl, norm_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hw.le hle) hn
  obtain ⟨v2, hv2⟩ := hsm _ hsmall
  refine ⟨v2 - v, ?_⟩
  rw [mul_sub, ← hv2, hv]
  ring


variable [CharP k p]

def FrobeniusPowerFixedSubring (F : ℕ) : Subring (AlgebraicClosure k) :=
  haveI : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  RingHom.eqLocus (iterateFrobenius (AlgebraicClosure k) p F) (RingHom.id _)

theorem mem_frobeniusPowerFixedSubring (F : ℕ) (x : AlgebraicClosure k) : x ∈ FrobeniusPowerFixedSubring (p := p) F ↔ x ^ (p ^ F) = x := by
  have : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  unfold FrobeniusPowerFixedSubring
  rw [RingHom.mem_eqLocus, iterateFrobenius_def]
  rfl

omit [CharP k p] in
theorem reduction_teichmuller_eq_psi (om : TeichmullerMapData k p) (Q : ℕ) (hadd : IsAdditiveModMaximalIdeal om) (x : AlgebraicClosure k)
    (h : om.om x ∈ TeichmullerWittSubring k om Q) : rho om Q ⟨om.om x, h⟩ = psi om hadd x := rfl

theorem rho_mem (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (Q F : ℕ) (hQ : Q = p ^ F)
    (w : TeichmullerWittSubring k om Q) : rho om Q w ∈ (FrobeniusPowerFixedSubring (p := p) (k := k) F).map (psi om hadd) := by
  obtain ⟨y, hy⟩ := w
  have key : ∀ (x : PadicAlgCl p) (hx : x ∈ Subring.closure
      ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ om.om '' {x | x ^ Q = x})),
      rho om Q (⟨x, hx⟩ : TeichmullerWittSubring k om Q) ∈ (FrobeniusPowerFixedSubring (p := p) (k := k) F).map (psi om hadd) := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨z, -, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range z
        have hn' : ‖z - n‖ < 1 := PadicInt.mem_nonunits.1 hn
        set w0 : TeichmullerWittSubring k om Q := ⟨((z : ℚ_[p]) : PadicAlgCl p),
          Subring.subset_closure (Or.inl ⟨z, trivial, rfl⟩)⟩ with hw0
        have h0 : rho om Q (w0 - n) = 0 := by
          rw [rho_eq_zero]
          have e : ((w0 - n : TeichmullerWittSubring k om Q) : PadicAlgCl p) = (((z - n : ℤ_[p]) : ℚ_[p]) : PadicAlgCl p) := by
            rw [hw0]; push_cast
            simp only [PadicInt.coe_sub, PadicInt.coe_natCast, map_sub, map_natCast]
          rw [e, PadicAlgCl.norm_extends]
          exact hn'
        have h1 : rho om Q w0 = n := by
          rw [map_sub, map_natCast, sub_eq_zero] at h0
          exact h0
        rw [h1]
        exact ⟨n, by exact natCast_mem (FrobeniusPowerFixedSubring (p := p) (k := k) F) n, map_natCast _ n⟩
      · refine ⟨t, (mem_frobeniusPowerFixedSubring F t).2 (hQ ▸ ht), ?_⟩
        rfl
    | zero => exact Subring.zero_mem _
    | one => exact ⟨1, Subring.one_mem _, (map_one _).trans (map_one (rho om Q)).symm⟩
    | add x y hx hy ihx ihy =>
      have e := map_add (rho om Q) (⟨x, hx⟩ : TeichmullerWittSubring k om Q) ⟨y, hy⟩
      exact e ▸ Subring.add_mem _ ihx ihy
    | neg x hx ihx =>
      have e := map_neg (rho om Q) (⟨x, hx⟩ : TeichmullerWittSubring k om Q)
      exact e ▸ Subring.neg_mem _ ihx
    | mul x y hx hy ihx ihy =>
      have e := map_mul (rho om Q) (⟨x, hx⟩ : TeichmullerWittSubring k om Q) ⟨y, hy⟩
      exact e ▸ Subring.mul_mem _ ihx ihy
  exact key y hy

end FibPtsW
end G
end PadicSections
