import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

universe u

namespace PadicSections
namespace K

open B V

theorem valuation_uniformizer_zpow_le_iff {k F : Type u} [Field k] [Field F] [Algebra k F] (V : HPlace k F) {t : F}
    (ht : IsUnif V t) (a b : ℤ) : V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

theorem valuation_uniformizer_zpow_inj {k F : Type u} [Field k] [Field F] [Algebra k F] (V : HPlace k F) {t : F}
    (ht : IsUnif V t) (a b : ℤ) : V.1.valuation t ^ a = V.1.valuation t ^ b ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm ((valuation_uniformizer_zpow_le_iff V ht _ _).1 h.ge) ((valuation_uniformizer_zpow_le_iff V ht _ _).1 h.le)
  · rintro rfl; rfl

theorem exists_simple_pole_regular_on_finset (hB : CurveBasicProperties.{u}) (hR : RiemannRochAlgClosed.{u}) (k F : Type u) [Field k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F) (P : HPlace k F)
    (S : Finset (HPlace k F)) : ∃ (l : F) (Dl : HDiv k F), l ≠ 0 ∧ IsDivOf k F l Dl ∧
      Dl P = -1 ∧ ∀ V ∈ S, V ≠ P → 0 ≤ Dl V := by
  classical
  obtain ⟨⟨g, hg⟩, hU, hDiv, -, hInf, hDeg1, -⟩ := hB k F hF
  obtain ⟨K, hK⟩ := hR k F hF g hg
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset (insert P S)
  have hQP : Q ≠ P := fun h => hQ (h ▸ Finset.mem_insert_self _ _)
  set m : ℤ := ((HDiv.deg K + 2).toNat : ℤ) with hm
  set A : HDiv k F := Finsupp.single Q m with hA
  have hdegA : HDiv.deg A = m := by rw [hA, CPMove_deg_single, hDeg1]; simp
  have hm2 : HDiv.deg K + 2 ≤ m := by rw [hm]; omega
  have hvan : ∀ B : HDiv k F, HDiv.deg B < 0 → Module.finrank k (LSp B) = 0 := by
    intro B hB'
    have : LSp B = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
      CPMove_vanish hg hK hB' ((CPMove_mem _ _).1 hf)
    rw [this, finrank_bot]
  have hdegAP : HDiv.deg (A + Finsupp.single P 1) = m + 1 := by
    rw [CPMove_deg_add, hdegA, CPMove_deg_single, hDeg1]; simp
  have hdK1 : HDiv.deg (K - (A + Finsupp.single P 1)) < 0 := by
    rw [CPMove_deg_sub, hdegAP]; omega
  have hdK2 : HDiv.deg (K - A) < 0 := by rw [CPMove_deg_sub, hdegA]; omega
  have e1 := hK (A + Finsupp.single P 1)
  have e2 := hK A
  rw [hvan _ hdK1, hdegAP] at e1
  rw [hvan _ hdK2, hdegA] at e2
  have hsP : ∀ V : HPlace k F, V ≠ P → (Finsupp.single P (1 : ℤ)) V = 0 := fun V h =>
    Finsupp.single_eq_of_ne (by exact h)
  have hsQ : ∀ V : HPlace k F, V ≠ Q → A V = 0 := fun V h => by
    rw [hA]; exact Finsupp.single_eq_of_ne (by exact h)
  have hnle : ¬ LSp (A + Finsupp.single P 1) ≤ LSp A := by
    intro hle
    have := (hg.1 A).1
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨l, hl1, hl2⟩ := SetLike.not_le_iff_exists.1 hnle
  have hlA : InL (A + Finsupp.single P 1) l := (CPMove_mem _ _).1 hl1
  have hlA' : ¬ InL A l := fun h => hl2 ((CPMove_mem _ _).2 h)
  have hl0 : l ≠ 0 := by
    rintro rfl; exact hl2 (Submodule.zero_mem _)
  obtain ⟨Dl, hDl⟩ := hDiv l hl0
  have hAP : A P = 0 := hsQ P (Ne.symm hQP)
  have hge : ∀ V : HPlace k F, V ≠ Q → V ≠ P → 0 ≤ Dl V := by
    intro V hVQ hVP
    obtain ⟨t, ht⟩ := hU V
    have h1 := hlA V t ht
    rw [hDl V t ht, Finsupp.add_apply, hsQ V hVQ, hsP V hVP] at h1
    simpa using (valuation_uniformizer_zpow_le_iff V ht _ _).1 h1
  refine ⟨l, Dl, hl0, hDl, ?_, fun V hV hVP => hge V
    (fun h => hQ (h ▸ Finset.mem_insert_of_mem hV)) hVP⟩
  obtain ⟨t, ht⟩ := hU P
  have h1 := hlA P t ht
  rw [hDl P t ht, Finsupp.add_apply, hAP, Finsupp.single_eq_same] at h1
  have h2 : -1 ≤ Dl P := by simpa using (valuation_uniformizer_zpow_le_iff P ht _ _).1 h1
  by_contra h3
  apply hlA'
  intro V t' ht'
  by_cases hVP : V = P
  · subst hVP
    rw [hDl V t' ht', hAP]
    exact (valuation_uniformizer_zpow_le_iff V ht' _ _).2 (by simp; omega)
  · have := hlA V t' ht'
    rwa [Finsupp.add_apply, hsP V hVP, add_zero] at this

end K
end PadicSections
