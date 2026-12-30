import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.GaussUnitDivisor

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

theorem isDivOf_push₅ {K F : Type} [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F) {f : F}
    {D : HDiv K F} (hf : IsDivOf K F f D) : IsDivOf K F (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hf V _ (IsUnif.of_push s V ht)

theorem isDivOf_unique₁₀ {K F : Type} [Field K] [Field F] [Algebra K F]
    (hU : ∀ V : HPlace K F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv K F}
    (hD : IsDivOf K F f D) (hD' : IsDivOf K F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  have e : V.1.valuation t ^ D V = V.1.valuation t ^ D' V := by rw [← hD V t ht, ← hD' V t ht]
  have h1 := (RDiscZeroB_le V ht (m := D V) (n := D' V)).1 e.le
  have h2 := (RDiscZeroB_le V ht (m := D' V) (n := D V)).1 e.ge
  omega

theorem const_eq_of_valuation_sub_lt_one₈ {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F)
    {t : F} {c c' : K} (h : V.1.valuation (t - algebraMap K F c) < 1)
    (h' : V.1.valuation (t - algebraMap K F c') < 1) : c = c' := by
  by_contra hne
  have hd : V.1.valuation (algebraMap K F (c' - c)) < 1 := by
    have e : algebraMap K F (c' - c) = (t - algebraMap K F c) - (t - algebraMap K F c') := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h h')
  have hne' : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have h1 : V.1.valuation (algebraMap K F (c' - c)⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have hmul : V.1.valuation (algebraMap K F (c' - c)) * V.1.valuation (algebraMap K F (c' - c)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hne', map_one, map_one]
  have : (1 : V.1.ValueGroup) ≤ V.1.valuation (algebraMap K F (c' - c)) := by
    calc (1 : V.1.ValueGroup) = _ := hmul.symm
      _ ≤ V.1.valuation (algebraMap K F (c' - c)) := mul_le_of_le_one_right' h1
  exact absurd hd (not_lt.2 this)

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

open Classical in
theorem discFactorProduct_fixed (G : V.GoodRed E O F Fb) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    (t : F) (τ : HPlace E F → E) (D0 : HDiv E F) (n : ℤ → ℕ) (σ : ConstantPreservingAut₃ E F) (sE : E → E)
    (hc : ∀ c : E, σ.σ (algebraMap E F c) = algebraMap E F (sE c)) (ht : σ.σ t = t)
    (hdisc : ∀ P, G.RedAt (HPlace.push σ P) W ↔ G.RedAt P W)
    (hD : ∀ P, D0 (HPlace.push σ P) = D0 P)
    (hτ : ∀ P, G.RedAt P W → τ (HPlace.push σ P) = sE (τ P)) :
    σ.σ (DiscFactorProduct G W t τ D0 n) = DiscFactorProduct G W t τ D0 n := by
  unfold DiscFactorProduct
  rw [map_prod]
  simp only [map_pow, map_sub, ht, hc]
  refine Finset.prod_nbij' (HPlace.push σ) (HPlace.push σ.inv) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP
    refine Finset.mem_filter.2 ⟨?_, (hdisc P).2 h2⟩
    rw [Finsupp.mem_support_iff, hD]; exact Finsupp.mem_support_iff.1 h1
  · intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP
    have e := HPlace.push_inv σ P
    refine Finset.mem_filter.2 ⟨?_, (hdisc _).1 (by rw [e]; exact h2)⟩
    rw [Finsupp.mem_support_iff, ← hD, e]; exact Finsupp.mem_support_iff.1 h1
  · intro P _; exact HPlace.inv_push σ P
  · intro P _; exact HPlace.push_inv σ P
  · intro P hP
    rw [hτ P (Finset.mem_filter.1 hP).2, hD]

theorem redAt_push_of_redAt₂ (G : V.GoodRed E O F Fb) (σ : ConstantPreservingAut₃ E F)
    (hA : ∀ f, f ∈ G.A ↔ σ.σ f ∈ G.A) (hred : ∀ f ∈ G.A, G.red (σ.σ f) = G.red f)
    (P : HPlace E F) (W : HPlace (IsLocalRing.ResidueField O) Fb) (h : G.RedAt P W) :
    G.RedAt (HPlace.push σ P) W := by
  obtain ⟨f, hfA, hreg, hfW⟩ := h
  refine ⟨σ.σ f, (hA f).1 hfA, fun V' hV' => ?_, by rw [hred f hfA]; exact hfW⟩
  have e := HPlace.push_inv σ V'
  rw [← e]
  change σ.σ.symm (σ.σ f) ∈ (HPlace.push σ.inv V').1
  rw [RingEquiv.symm_apply_apply]
  exact hreg _ (fun h => hV' (by rw [← e, h]))

theorem redAt_push_iff (G : V.GoodRed E O F Fb) (σ : ConstantPreservingAut₃ E F)
    (hA : ∀ f, f ∈ G.A ↔ σ.σ f ∈ G.A) (hred : ∀ f ∈ G.A, G.red (σ.σ f) = G.red f)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) (P : HPlace E F) :
    G.RedAt (HPlace.push σ P) W ↔ G.RedAt P W := by
  refine ⟨fun h => ?_, redAt_push_of_redAt₂ G σ hA hred P W⟩
  have hA' : ∀ f, f ∈ G.A ↔ σ.inv.σ f ∈ G.A := fun f => by
    change f ∈ G.A ↔ σ.σ.symm f ∈ G.A
    rw [hA (σ.σ.symm f), RingEquiv.apply_symm_apply]
  have hred' : ∀ f ∈ G.A, G.red (σ.inv.σ f) = G.red f := fun f hf => by
    change G.red (σ.σ.symm f) = G.red f
    have h1 : σ.σ.symm f ∈ G.A := (hA' f).1 hf
    rw [← hred _ h1, RingEquiv.apply_symm_apply]
  have := redAt_push_of_redAt₂ G σ.inv hA' hred' _ W h
  rwa [HPlace.inv_push] at this

theorem valuation_push_sub_const_lt_one (σ : ConstantPreservingAut₃ E F) (sE : E → E)
    (hc : ∀ c : E, σ.σ (algebraMap E F c) = algebraMap E F (sE c)) {t : F} (ht : σ.σ t = t)
    (P : HPlace E F) {c : E} (h : P.1.valuation (t - algebraMap E F c) < 1) :
    (HPlace.push σ P).1.valuation (t - algebraMap E F (sE c)) < 1 := by
  have e : t - algebraMap E F (sE c) = σ.σ (t - algebraMap E F c) := by
    rw [map_sub, ht, hc]
  have h2 := (HPlace.push_lt_iff σ P (σ.σ (t - algebraMap E F c)) 1).2
    (by rw [RingEquiv.symm_apply_apply, map_one, map_one]; exact h)
  rw [e]; simpa using h2

theorem isDivOf_apply_push_of_fixed (hU : ∀ V : HPlace E F, ∃ t : F, IsUnif V t) (σ : ConstantPreservingAut₃ E F) {g0 : F}
    {D0 : HDiv E F} (hD0 : IsDivOf E F g0 D0) (hσ : σ.σ g0 = g0) (P : HPlace E F) :
    D0 (HPlace.push σ P) = D0 P := by
  have h1 := isDivOf_push₅ σ hD0
  rw [hσ] at h1
  have e := isDivOf_unique₁₀ hU hD0 h1
  exact (congrArg (fun D => D (HPlace.push σ P)) e).trans (HDiv.push_apply σ D0 P)

end K
end PadicSections
