import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.Part02

noncomputable section

namespace PadicSections
namespace G
namespace TeichmuellerIterate

open Polynomial

variable {A : Type} [CommRing A]

def sIter (si : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => si.comp (sIter si n)

theorem sIter_apply (si : A →+* A) (n : ℕ) (a : A) : sIter si n a = si^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change si (sIter si n a) = _
    rw [ih]

theorem dat_closure {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) (hy : D.si D.y = D.y ^ q) (n : ℕ)
    (a : A) : a ∈ Subring.closure (Set.range (sIter D.si n) ∪ {D.y}) := by
  induction n generalizing a with
  | zero =>
    exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
  | succ n ih =>
    have key : ∀ b, sIter D.si n b ∈ Subring.closure (Set.range (sIter D.si (n + 1)) ∪ {D.y}) := by
      intro b
      obtain ⟨c, rfl⟩ := D.dec.2 b
      simp only [map_sum, map_mul, map_pow]
      refine Subring.sum_mem _ (fun i _ => Subring.mul_mem _ ?_ (pow_mem ?_ _))
      · refine Subring.subset_closure (Or.inl ⟨c i, ?_⟩)
        rw [sIter_apply, sIter_apply, Function.iterate_succ_apply]
      · have hyn : ∀ m, sIter D.si m D.y = D.y ^ (q ^ m) := by
          intro m
          induction m with
          | zero => simp [sIter]
          | succ m ihm =>
            change D.si (sIter D.si m D.y) = _
            rw [ihm, map_pow, hy, ← pow_mul, pow_succ, mul_comm q]
        rw [hyn]
        have hy1 : D.y ∈ Subring.closure (Set.range (sIter D.si (n + 1)) ∪ {D.y}) :=
          Subring.subset_closure (Set.mem_union_right _ rfl)
        exact pow_mem hy1 _
    have ha := ih a
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩ | hx
      · exact key b
      · exact Subring.subset_closure (Or.inr hx)
    | zero => exact Subring.zero_mem _
    | one => exact Subring.one_mem _
    | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
    | neg x _ hx => exact Subring.neg_mem _ hx
    | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy

theorem iter_cong (si : A →+* A) (P N : ℕ) (h : ∀ a, ∃ c, si a - a ^ N = (P : A) * c) (x : A)
    (n : ℕ) : ∃ c, sIter si n x - x ^ (N ^ n) = (P : A) * c := by
  induction n with
  | zero => exact ⟨0, by simp [sIter]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := h (x ^ (N ^ n))
    have e1 : sIter si (n + 1) x = si (x ^ (N ^ n)) + P * si c := by
      change si (sIter si n x) = _
      rw [show sIter si n x = x ^ (N ^ n) + P * c by rw [← hc]; ring, map_add, map_mul, map_natCast]
    refine ⟨d + si c, ?_⟩
    rw [e1, show x ^ N ^ (n + 1) = (x ^ N ^ n) ^ N by rw [← pow_mul, pow_succ]]
    linear_combination hd

section W
open FibPtsW FibPtsW2 FibPtsW3 KummerReductionSourceData WittFunctionFieldModel
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (Q F : ℕ) (hQ : Q = p ^ F) (κ : ℕ)

theorem truncatedWittResidueMap_pow_eq_self (hκ : 1 ≤ κ) (a : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) :
    truncatedWittResidueMap₂ om hadd Q F hQ κ hκ a ^ Q = truncatedWittResidueMap₂ om hadd Q F hQ κ hκ a := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [truncatedWittResidueMap_mk]
  exact wittResidueMap_pow_eq_self om hadd Q F hQ w

def teich (hκ : 1 ≤ κ) (a : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ) :
    TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ :=
  Ideal.Quotient.mk _ ⟨om.om (truncatedWittResidueMap₂ om hadd Q F hQ κ hκ a),
    teichmuller_mem_of_pow_eq_self om Q F hQ _ (truncatedWittResidueMap_pow_eq_self om hadd Q F hQ κ hκ a)⟩

theorem teich_pow (hF : 1 ≤ F) (hκ : 1 ≤ κ) (a : TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om Q) (p : TeichmullerWittSubring k om Q) κ)
    (F0 : ℕ) (hF0 : 1 ≤ F0) :
    a ^ ((p ^ F0) ^ (κ - 1)) = teich om hadd Q F hQ κ hκ a ^ ((p ^ F0) ^ (κ - 1)) := by
  have hres : truncatedWittResidueMap₂ om hadd Q F hQ κ hκ (a - teich om hadd Q F hQ κ hκ a) = 0 := by
    rw [map_sub, teich, truncatedWittResidueMap_mk, wittResidueMap_teichmuller, sub_self]
  rw [truncatedWittResidueMap_eq_zero_iff_mem_span om hadd Q F hQ κ hF hκ, Ideal.mem_span_singleton] at hres
  have h1 := dvd_sub_pow_of_dvd_sub hres (κ - 1)
  rw [show κ - 1 + 1 = κ by omega, truncatedWitt_prime_pow_eq_zero, zero_dvd_iff, sub_eq_zero] at h1
  have e : (p ^ F0) ^ (κ - 1) = p ^ (κ - 1) * p ^ ((F0 - 1) * (κ - 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have : F0 = (F0 - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [e, pow_mul, h1, ← pow_mul]

end W

section I0
open KummerReductionSourceData WittFunctionFieldModel GeoOfTrD
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q j κ : ℕ) (Fs : Finset k)

theorem i0_alg (P : (WittLevelRing om q κ)[X]) :
    i0 om q j κ Fs (algebraMap _ (A0k om q κ Fs) P) =
      algebraMap _ (A0k om (q ^ j) κ Fs) (P.map (iR om q j κ)) :=
  IsLocalization.lift_eq _ _

end I0

end TeichmuellerIterate
end G
end PadicSections
