import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Specialization

noncomputable section

namespace PadicSections
namespace G
namespace FixedOfSplitRoots

open Polynomial HE LineArithmeticStep ConstantResidueUnique ResidueMapToConstants PolynomialResidueEval

variable (p : ℕ) [Fact p.Prime]

def RootsIn (F : Polynomial (Polynomial (ZMod p))) (α : RatFuncZModClosure p) : Prop :=
  ∀ t ∈ kF p, (F.map (aeval α : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom).eval t = 0 →
    ∃ g : Polynomial (ZMod p), t = aeval α g

theorem fix_of_split (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
    (hα : W.valuation (cX p - α) < 1) (F : Polynomial (Polynomial (ZMod p))) (hFm : F.Monic)
    (R : Multiset (RatFuncZModClosure p)) (hF : F.map (aX p) = (R.map (fun a => X - C a)).prod)
    (A B : Polynomial (Polynomial (ZMod p))) (D : Polynomial (ZMod p))
    (hABD : A * F + B * derivative F = C D) (hD : aeval α D ≠ 0) (hR : RootsIn p F α)
    {θ : RatFuncZModClosure p} (hθ : θ ∈ R) (c : RatFuncZModGaloisGroup p) (hc : CKeeps c W) : c θ = θ := by
  classical
  have hroot : ∀ ρ ∈ R, (F.map (aX p)).eval ρ = 0 := by
    intro ρ hρ
    rw [hF, Polynomial.eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨ρ, hρ, rfl⟩,
      by simp⟩)
  have hθW : θ ∈ W := root_mem p W hαk hα F hFm (hroot θ hθ)
  set t := (rW p W hαk hα ⟨θ, hθW⟩ : kF p) with ht
  have hteval : (F.map (aeval α : Polynomial (ZMod p) →ₐ[ZMod p] RatFuncZModClosure p).toRingHom).eval
      (t : RatFuncZModClosure p) = 0 := by
    rw [ht, r_eval p W hαk hα F hθW]
    have : (F.map (ιW p W hαk hα)).eval ⟨θ, hθW⟩ = 0 := by
      apply Subtype.ext
      have h0 := hroot θ hθ
      rw [Polynomial.eval_map] at h0 ⊢
      rw [← W.subtype_apply, Polynomial.hom_eval₂]
      exact h0
    rw [this, map_zero]; rfl
  obtain ⟨g, hg⟩ := hR t t.2 hteval
  have hclose : W.valuation (c θ - θ) < 1 := by
    refine SplitPlaceFixedPolynomial.close p W hαk hα c hc θ g ?_
    rw [← hg]
    exact valuation_sub_rW_lt_one p W hαk hα ⟨θ, hθW⟩
  by_contra hne
  have hcR : c θ ∈ R := by
    have h1 : (F.map (aX p)).eval (c θ) = 0 := by
      have : (F.map (aX p)).eval (c θ) = c ((F.map (aX p)).eval θ) := by
        rw [Polynomial.eval_map, Polynomial.eval_map]
        have h2 := Polynomial.hom_eval₂ F (aX p) (c : RatFuncZModClosure p →+* RatFuncZModClosure p) θ
        change _ = (c : RatFuncZModClosure p →+* RatFuncZModClosure p) _
        rw [h2]
        congr 1
        ext q
        · exact (aut_apply_aX p c (C q)).symm
        · exact (aut_apply_aX p c X).symm
      rw [this, hroot θ hθ, map_zero]
    rw [hF, Polynomial.eval_multiset_prod] at h1
    obtain ⟨u, hu, hu0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hu
    simp only [eval_sub, eval_X, eval_C] at hu0
    rw [sub_eq_zero.mp hu0]; exact ha
  have hcE : c θ ∈ R.erase θ := (Multiset.mem_erase_of_ne hne).mpr hcR
  have hid := congrArg (fun P => (P.map (aX p)).eval θ) hABD
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at hid
  rw [hroot θ hθ, mul_zero, zero_add, hF, Polynomial.eval_multiset_prod_X_sub_C_derivative hθ] at hid
  have hDv : ¬ W.valuation (aX p D) < 1 := by
    intro hlt
    have h0 : ((rW p W hαk hα (ιW p W hαk hα D) : kF p) : RatFuncZModClosure p) = 0 :=
      rW_eq_of_valuation_sub_lt_one p W hαk hα _ (kF p).zero_mem (by rw [sub_zero]; exact hlt)
    rw [r_ιW] at h0
    exact hD h0
  have hB := (W.valuation_le_one_iff _).mpr (eval_mem p W hαk hα B hθW)
  have hmemE : ∀ a ∈ R.erase θ, θ - a ∈ W := fun a ha =>
    W.sub_mem hθW (root_mem p W hαk hα F hFm (hroot a (Multiset.mem_of_mem_erase ha)))
  rw [← Multiset.cons_erase hcE, Multiset.map_cons, Multiset.prod_cons] at hid
  have hrest : (((R.erase θ).erase (c θ)).map (fun a => θ - a)).prod ∈ W := by
    apply Subring.multiset_prod_mem
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    exact hmemE a (Multiset.mem_of_mem_erase ha)
  have hrest' := (W.valuation_le_one_iff _).mpr hrest
  have hfac : W.valuation (θ - c θ) < 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact hclose
  apply hDv
  rw [← hid, map_mul, map_mul]
  calc W.valuation ((B.map (aX p)).eval θ) * (W.valuation (θ - c θ) * W.valuation _)
      ≤ W.valuation (θ - c θ) * W.valuation _ := mul_le_of_le_one_left' hB
    _ ≤ W.valuation (θ - c θ) := mul_le_of_le_one_right' hrest'
    _ < 1 := hfac

end FixedOfSplitRoots
end G
end PadicSections
