import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.DistinctPlaces
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ValueMultiplicative

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def placesSeparatedByFunction : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ x z : B.HPlace κ F, x ≠ z →
  ∃ t : L, algebraMap L F t ∈ x.1 ∧ algebraMap L F t ∈ z.1 ∧ algebraMap L F t⁻¹ ∈ x.1 ∧
    algebraMap L F t⁻¹ ∈ z.1 ∧ vl x (algebraMap L F t) ≠ vl z (algebraMap L F t)

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem placeReduction_ne_of_separating {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hRd : IsConstantReduction (k := k) (L := L) w u rd rp)
    (x z : B.HPlace κ F) (t : L)
    (hd : w.valuation (vl x (algebraMap L F t) - vl z (algebraMap L F t)) = 1)
    (hd' : w.valuation (vl x (algebraMap L F t⁻¹) - vl z (algebraMap L F t⁻¹)) = 1) :
    rp x ≠ rp z := by
  intro hxz
  obtain ⟨-, -, h3, -, h5, -, h7⟩ := hRd
  have key : ∀ s : L, s ∈ (rp x).1 →
      w.valuation (vl x (algebraMap L F s) - vl z (algebraMap L F s)) < 1 := by
    intro s hs
    obtain ⟨hsu, -⟩ := h3 s
    have H := h7 ⟨_, hsu⟩ (rp x) (fun x' hx' => (h5 x' s (hx' ▸ hs)).1)
    have e1 := H.2 x rfl
    have e2 := H.2 z hxz.symm
    have : vl x (algebraMap L F s) - vl z (algebraMap L F s) =
        (vl x (algebraMap L F s) - algebraMap k κ (vl (rp x) (rd ⟨_, hsu⟩))) -
        (vl z (algebraMap L F s) - algebraMap k κ (vl (rp x) (rd ⟨_, hsu⟩))) := by ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt e1 e2)
  rcases (rp x).1.mem_or_inv_mem t with ht | ht
  · exact absurd hd (ne_of_lt (key t ht))
  · exact absurd hd' (ne_of_lt (key t⁻¹ ht))

end

theorem placeReductionInjectiveOnFinite_of_separated (h1 : placesSeparatedByFunction) : placeReductionInjectiveOnFinite := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop hex T
  have H := h1 k L κ F hL hF htr hcomp htop hex
  let tt : B.HPlace κ F × B.HPlace κ F → L := fun p =>
    if h : p.1 ≠ p.2 then (H p.1 p.2 h).choose else 1
  let d : B.HPlace κ F × B.HPlace κ F → Finset κ := fun p =>
    {vl p.1 (algebraMap L F (tt p)) - vl p.2 (algebraMap L F (tt p)),
      vl p.1 (algebraMap L F (tt p)⁻¹) - vl p.2 (algebraMap L F (tt p)⁻¹)}
  have hspec : ∀ p : B.HPlace κ F × B.HPlace κ F, p.1 ≠ p.2 →
      algebraMap L F (tt p) ∈ p.1.1 ∧ algebraMap L F (tt p) ∈ p.2.1 ∧
      algebraMap L F (tt p)⁻¹ ∈ p.1.1 ∧ algebraMap L F (tt p)⁻¹ ∈ p.2.1 ∧
      vl p.1 (algebraMap L F (tt p)) ≠ vl p.2 (algebraMap L F (tt p)) := fun p hp => by
    have e : tt p = (H p.1 p.2 hp).choose := dif_pos hp
    rw [e]
    exact (H p.1 p.2 hp).choose_spec
  have hinv : ∀ (y : B.HPlace κ F) (s : F), s ∈ y.1 → s⁻¹ ∈ y.1 → vl y s⁻¹ = (vl y s)⁻¹ := by
    intro y s hs hs'
    by_cases hs0 : s = 0
    · subst hs0
      rw [inv_zero, vl_eq_of_isFunField_of_valuation_lt_one hF y 0 0 (by simp), inv_zero]
    have hm := vl_mul_of_isFunField hF y s s⁻¹ hs hs'
    rw [mul_inv_cancel₀ hs0, vl_eq_of_isFunField_of_valuation_lt_one hF y 1 1 (by simp)] at hm
    exact eq_inv_of_mul_eq_one_right hm.symm
  refine ⟨T.offDiag.biUnion d, ?_, ?_⟩
  · intro h0
    obtain ⟨p, hp, hp0⟩ := Finset.mem_biUnion.1 h0
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.1 hp).2.2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hspec p hne
    simp only [d, Finset.mem_insert, Finset.mem_singleton] at hp0
    rcases hp0 with h | h
    · exact a5 (sub_eq_zero.1 h.symm)
    · rw [map_inv₀] at a3 a4 h
      rw [hinv _ _ a1 a3, hinv _ _ a2 a4] at h
      exact a5 (inv_injective (sub_eq_zero.1 h.symm))
  · intro w u rd rp hRd hSu x hx z hz hxz
    by_contra hne
    have hp : (x, z) ∈ T.offDiag := Finset.mem_offDiag.2 ⟨hx, hz, hne⟩
    have m1 : vl x (algebraMap L F (tt (x, z))) - vl z (algebraMap L F (tt (x, z))) ∈ T.offDiag.biUnion d :=
      Finset.mem_biUnion.2 ⟨(x, z), hp, by simp [d]⟩
    have m2 : vl x (algebraMap L F (tt (x, z))⁻¹) - vl z (algebraMap L F (tt (x, z))⁻¹) ∈
        T.offDiag.biUnion d := Finset.mem_biUnion.2 ⟨(x, z), hp, by simp [d]⟩
    exact placeReduction_ne_of_separating hRd x z (tt (x, z)) (hSu _ m1) (hSu _ m2) hxz

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
