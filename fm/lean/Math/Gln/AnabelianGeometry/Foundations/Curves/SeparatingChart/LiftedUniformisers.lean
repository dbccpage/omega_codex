import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.ReductionLinear
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ComponentReductionValues

theorem isUnif_frobenius_add_or_isUnif_add {κ L : Type} [Field κ] [Field L] [Algebra κ L] (q : ℕ) [Fact q.Prime] [CharP L q]
    (p : HPlace κ L) {y z f : L} {α β : κ} (e : ℕ) (he : 1 ≤ e) (hy : ArtinSchreierPicard.Val p y α) (hz : ArtinSchreierPicard.Val p z β)
    (hf : IsUnif p f) :
    IsUnif p (y ^ q ^ e + z - algebraMap κ L (α ^ q ^ e + β)) ∨
      IsUnif p (y ^ q ^ e + z + f - algebraMap κ L (α ^ q ^ e + β)) := by
  set X := (y - algebraMap κ L α) ^ q ^ e with hX
  set h := z - algebraMap κ L β with hh
  have e1 : y ^ q ^ e + z - algebraMap κ L (α ^ q ^ e + β) = X + h := by
    rw [hX, hh, sub_pow_char_pow, map_add, map_pow]; ring
  have e2 : y ^ q ^ e + z + f - algebraMap κ L (α ^ q ^ e + β) = (X + h) + f := by rw [← e1]; ring
  have hf0 : 0 < p.1.valuation f := zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ hf)
  have hn : 1 < q ^ e := Nat.one_lt_pow (by omega) (Fact.out : q.Prime).one_lt
  have hXv : p.1.valuation X < p.1.valuation f := by
    rw [hX, map_pow]
    calc _ ≤ p.1.valuation f ^ q ^ e := pow_le_pow_left₀ zero_le (hf.2 _ hy) _
      _ < p.1.valuation f := pow_lt_self_of_lt_one₀ hf0 hf.1 hn
  have hhv : p.1.valuation h ≤ p.1.valuation f := hf.2 _ hz
  have hU : ∀ g, p.1.valuation g = p.1.valuation f → IsUnif p g := fun g hg =>
    ⟨by rw [hg]; exact hf.1, fun a ha => by rw [hg]; exact hf.2 a ha⟩
  by_cases hc : p.1.valuation h = p.1.valuation f
  · left
    rw [e1]
    apply hU
    rw [Valuation.map_add_eq_of_lt_right _ (hc ▸ hXv), hc]
  · right
    rw [e2]
    apply hU
    have hlt : p.1.valuation (X + h) < p.1.valuation f :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hXv (lt_of_le_of_ne hhv hc))
    exact Valuation.map_add_eq_of_lt_right _ hlt

section K
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem parameter_mem_gaussValuation (N : GaussModel b F) (i : Fin N.n) : N.t ∈ N.V i :=
  ((N.V i).valuation_le_one_iff _).1 (by simpa using ((Gs_t_V N i).2 0 b.O.zero_mem).le)

theorem red_parameter_ne_algebraMap (N : GaussModel b F) (i : Fin N.n) (c : κ) : N.red i N.t ≠ algebraMap κ (N.Fb i) c := by
  intro hc
  obtain ⟨c', rfl⟩ := b.ok.2.1 c
  have hO : algebraMap Ω F c' ∈ N.V i := ((Gs_t_V N i).1 c').2 c'.2
  have hm : N.t - algebraMap Ω F c' ∈ N.V i := sub_mem (parameter_mem_gaussValuation N i) hO
  have h0' : N.red i (N.t - algebraMap Ω F c') = 0 := by
    rw [gaussModel_red_sub₃ N i (parameter_mem_gaussValuation N i) hO, red_c, hc, sub_self]
  have := gaussValuation_lt_one_of_red_eq_zero N i hm h0'
  rw [(Gs_t_V N i).2 c' c'.2] at this
  exact lt_irrefl _ this

theorem exists_lifted_simple_zeros (N : GaussModel b F) (A : Finset N.SpecialFibrePlace) (hAc : ∀ x ∈ A, N.red x.1 N.t ∈ x.2.1) (m : ℕ)
    (hAB : ∀ x : N.SpecialFibrePlace, ¬ N.Gd x → N.red x.1 N.t ∈ x.2.1 → x ∈ A)
    (hm3 : ∀ g : ∀ i, N.Fb i, (∀ w : N.SpecialFibrePlace, N.red w.1 N.t ∈ w.2.1 → g w.1 ∈ w.2.1 ∧
      (¬ N.Gd w → ∀ s, IsUnif w.2 s → w.2.1.valuation (g w.1) ≤ w.2.1.valuation s ^ m)) →
      ∃ a ∈ IntegralOverChart b N.t, ∀ i, N.red i a = g i) :
    ∃ (p : ∀ i, HPlace κ (N.Fb i)) (f : ∀ i, N.Fb i) (L : Fin N.n → F), (∀ i, N.red i N.t ∈ (p i).1) ∧
      (∀ i, IsUnif (p i) (f i)) ∧ (∀ i, L i ∈ IntegralOverChart b N.t) ∧ (∀ i j, N.red j (L i) = Pi.single (M := fun j => N.Fb j) i (f i) j) ∧
      ∀ x ∈ A, ∀ i, ArtinSchreierPicard.Val x.2 (N.red x.1 (L i)) 0 := by
  have hunif : ∀ i (x : HPlace κ (N.Fb i)), ∃ π, IsUnif x π := fun i =>
    haveI : IsAlgClosed κ := b.ok.1.2.1
    (PadicSections.V.CBaseT_base κ (N.Fb i) (N.rd i).1).2.1
  set T : ∀ i, Finset (HPlace κ (N.Fb i)) := fun i => Finset.preimage A (@Sigma.mk (Fin N.n) (fun i => HPlace κ (N.Fb i)) i)
    (Set.injOn_of_injective sigma_mk_injective) with hT
  have hTm : ∀ i W, W ∈ T i ↔ (⟨i, W⟩ : N.SpecialFibrePlace) ∈ A := fun i W => Finset.mem_preimage
  have hpart : ∀ i, ∃ (p : HPlace κ (N.Fb i)) (f : N.Fb i), N.red i N.t ∈ p.1 ∧ p ∉ T i ∧
      (∀ x : HPlace κ (N.Fb i), N.red i N.t ∈ x.1 → f ∈ x.1) ∧
      (∀ x ∈ T i, ∀ π, IsUnif x π → x.1.valuation f ≤ x.1.valuation π ^ (m + 1)) ∧ IsUnif p f :=
    fun i => exists_place_isUnif_vanishing_on_finset N i _ (red_parameter_ne_algebraMap N i) (T i) (fun x hx => hAc _ ((hTm i x).1 hx)) (m + 1)
  choose p f hpu hpT hfreg hfT hfp using hpart
  have hlift : ∀ i, ∃ L ∈ IntegralOverChart b N.t, ∀ j, N.red j L = Pi.single (M := fun j => N.Fb j) i (f i) j := by
    intro i
    apply hm3
    rintro ⟨j, W⟩ hjW
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      refine ⟨hfreg j W hjW, fun hng π hπ => ?_⟩
      calc _ ≤ W.1.valuation π ^ (m + 1) := hfT j W ((hTm j W).2 (hAB _ hng hjW)) π hπ
        _ ≤ W.1.valuation π ^ m := pow_le_pow_right_of_le_one' (le_of_lt hπ.1) (Nat.le_succ m)
    · simp only [Pi.single_eq_of_ne hji]
      exact ⟨zero_mem _, fun _ _ _ => by simp⟩
  choose L hLI hLr using hlift
  refine ⟨p, f, L, hpu, hfp, hLI, hLr, ?_⟩
  rintro ⟨j, W⟩ hx i
  rw [hLr i j]
  by_cases hji : j = i
  · subst hji
    simp only [Pi.single_eq_same]
    obtain ⟨π, hπ⟩ := hunif j W
    apply place_val_zero_of_valuation_lt_one
    calc _ ≤ W.1.valuation π ^ (m + 1) := hfT j W ((hTm j W).2 hx) π hπ
      _ < 1 := pow_lt_one₀ zero_le hπ.1 (by omega)
  · simp only [Pi.single_eq_of_ne hji]
    exact place_val_zero_of_valuation_lt_one W (by simp)
end K

end ComponentReductionValues
end PadicSections.G.LocalCurveModels
