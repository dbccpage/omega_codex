import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Places
import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.PoleProduct
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Pole

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter Polynomial Galois.PrimeSums

namespace Pole
variable {L : Type} [Field L] [NumberField L] {p N : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)

def factor (q b : ℕ) (Z : Multiset ℂ) (s : ℂ) : ℂ :=
  ((Multiset.replicate b (q : ℂ) + Z).map fun z => 1 - z * (q : ℂ) ^ (-s)).prod⁻¹

theorem two_le (w : Place L) : 2 ≤ w.asIdeal.absNorm := mod_cast two_le_absNorm w

theorem eventually_eq_factor {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]}
    (h : LFunctions.HasZetaFactor ρ ι) :
    ∃ b, 0 < b ∧ ∀ᶠ w : Place L in cofinite, ∀ σ, IsFrobenius w σ → ∃ Z : Multiset ℂ, Z.card ≤ N ∧
      (∀ z ∈ Z, ‖z‖ ≤ √(w.asIdeal.absNorm : ℝ)) ∧
      eulerFactor ι w (ρ σ).val.charpolyRev = factor w.asIdeal.absNorm b Z := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b, hb, h.mono fun w hw σ hσ => ?_⟩
  obtain ⟨Z, hroots, hZ⟩ := hw σ hσ
  rw [matrixOver, Matrix.charpoly_map, Polynomial.map_map] at hroots
  refine ⟨Z, (Multiset.card_le_card (le_add_self.trans hroots.ge)).trans
    ((card_roots' _).trans (by simp)), hZ, funext fun s => ?_⟩
  rw [eulerFactor, ← eval_map, ← Matrix.reverse_charpoly,
    LFunctions.Pole.eval_map_reverse _ (Matrix.charpoly_monic _)
      (Complex.cpow_ne_zero_iff.2 (.inl (Nat.cast_ne_zero.2 (two_pos.trans_le (two_le w)).ne'))),
    hroots, factor]

end Pole

open Pole in
theorem poleInduced (four : IntegralRep.Main) : PoleInduced := by
  intro K L _ _ _ _ _ p N _ ρ ι hρ S P c f h₀ hP hf analytic
  obtain ⟨b, hb, hρ⟩ := eventually_eq_factor ι hρ
  have good : ∀ᶠ v : Place K in cofinite, v ∉ S ∧ ∃ Z : Above L v → Multiset ℂ,
      (∀ w, (Z w).card ≤ N) ∧ (∀ w, ∀ z ∈ Z w, ‖z‖ ≤ √(w.1.asIdeal.absNorm : ℝ)) ∧
      ∀ s, eulerFactor ι v (P v) s = ∏ᶠ w, factor w.1.asIdeal.absNorm b (Z w) s := by
    filter_upwards [S.eventually_cofinite_notMem, eventually_above K hρ, hP] with v hS hv ⟨σ, hσ, h⟩
    choose Z hN hZ e using fun w => hv w _ (hσ w)
    exact ⟨hS, Z, hN, hZ, fun s => by simp only [h, eulerFactor_induced, e]⟩
  obtain ⟨T, hT⟩ := (eventually_cofinite.1 good).exists_finset
  choose! hS Z hN hZ product using fun v (hv : v ∉ T) => not_not.1 (mt (hT v).2 hv)
  obtain ⟨c', E, hE, hf⟩ := exists_hasProd_of_subset ι (T := T) (fun v => not_imp_not.1 (hS v)) h₀ hf
  obtain ⟨T', hT'⟩ := exists_finset_above L T
  let lift (w : Place L) : Above L (w.under (𝓞 K)) := ⟨w, ⟨rfl⟩⟩
  have outside (w : {w // w ∉ T'}) := mt (hT' w.1).2 w.2
  have converges (t : ℝ) (ht : 1 < t) :
      Summable fun w : {w // w ∉ T'} => (w.1.asIdeal.absNorm : ℝ) ^ (-t) :=
    (summable_weight ht).subtype _
  obtain ⟨g, hg, unbounded⟩ := LFunctions.Pole.exists_unbounded (fun _ => two_le _) hb converges
    (mt (T'.summable_compl_iff (f := (weight · 1))).1 (LFunctions.Pole.not_summable four L))
    (fun w => hN _ (outside w) (lift w.1)) fun w => hZ _ (outside w) (lift w.1)
  refine not_analyticOnNhd_of_eq (f := f * E) (c := c') (fun s hs => (hg s hs).1) unbounded
    (fun s hc hs => (hf s hc).unique ?_) fun s hs => (analytic s hs).mul (hE.analyticAt s)
  refine (hasProd_above hT' (fun w => factor w.asIdeal.absNorm b (Z _ (lift w)) s)
    (hg s hs).2).congr_fun fun ⟨v, hv⟩ => (product v hv s).trans (finprod_congr fun ⟨w, hw⟩ => ?_)
  obtain rfl : w.under (𝓞 K) = v := Above.under_eq ⟨w, hw⟩
  rfl

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
