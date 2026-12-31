import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.PoleOfParameter
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace SeparatingFunction
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem exists_separating_function (hM3 : M3) (hG : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) (i0 : Fin M.n) (W : HPlace κ (M.Fb i0))
    (hWa : M.red i0 M.t ∈ W.1) (hWg : M.Gd ⟨i0, W⟩) (Zr : Finset (HPlace κ (M.Fb i0)))
    (hZr : ∀ W' ∈ Zr, M.red i0 M.t ∈ W'.1) (hWZ : W ∉ Zr) :
    ∃ ep ∈ IntegralOverChart b M.t, (∀ i, i ≠ i0 → M.red i ep = 0) ∧ W.1.valuation (M.red i0 ep) = 1 ∧
      ∀ W' ∈ Zr, W'.1.valuation (M.red i0 ep) < 1 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨hfin, m, hm⟩ := hM3 l Ω κ F b M
  have hB : {W' : HPlace κ (M.Fb i0) | ¬ M.Gd ⟨i0, W'⟩}.Finite :=
    Set.Finite.preimage (f := fun W' => (⟨i0, W'⟩ : M.SpecialFibrePlace)) (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2) hfin
  let Z : Finset (HPlace κ (M.Fb i0)) := Zr ∪ hB.toFinset
  obtain ⟨Wi, hWi⟩ := PoleOfReducedParameter.pole_of_parameter (M := M) i0
  have hWZ' : W ∉ Z := by
    simp only [Z, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not]
    exact ⟨hWZ, hWg⟩
  have hWiZ : Wi ∉ Z := by
    simp only [Z, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not]
    exact ⟨fun h => hWi (hZr Wi h), hG ⟨i0, Wi⟩ hWi⟩
  have hWW : W ≠ Wi := fun h => hWi (h ▸ hWa)
  obtain ⟨g, hg1, hg2, hg3⟩ := VanishingFunctionOnCurve.exists_function_vanishing_unit_at (M.rd i0).1 W Wi Z (m + 1) hWZ' hWiZ hWW
  let gg : ∀ i, M.Fb i := Pi.single i0 g
  have hyp : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∈ w.2.1 → gg w.1 ∈ w.2.1 ∧
      (¬ M.Gd w → ∀ s, IsUnif w.2 s → w.2.1.valuation (gg w.1) ≤ w.2.1.valuation s ^ m) := by
    rintro ⟨i, W'⟩ ht
    by_cases h : i = i0
    · subst h
      simp only [gg, Pi.single_eq_same]
      refine ⟨hg1 W' fun h' => hWi (h' ▸ ht), fun hb s hs => ?_⟩
      have hin : W' ∈ Z := by
        simp only [Z, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact Or.inr hb
      have h1 := hg2 W' hin s hs
      have h2 : W'.1.valuation s ^ ((m + 1 : ℕ) : ℤ) ≤ W'.1.valuation s ^ ((m : ℕ) : ℤ) :=
        (valuation_zpow_le_zpow_iff_of_isUnif₂ hs _ _).2 (by omega)
      rw [zpow_natCast] at h2
      exact h1.trans h2
    · simp only [gg, Pi.single_eq_of_ne h]
      exact ⟨W'.1.zero_mem, fun _ s _ => by simp⟩
  obtain ⟨ep, hep, hred⟩ := hm M.t (Or.inl rfl) gg hyp
  refine ⟨ep, hep, fun i hi => by rw [hred]; exact Pi.single_eq_of_ne hi _, ?_, fun W' hW' => ?_⟩
  · rw [hred]; simp only [gg, Pi.single_eq_same]; exact hg3
  · rw [hred]
    simp only [gg, Pi.single_eq_same]
    obtain ⟨s, hs⟩ := (PadicSections.V.CBaseT_base κ (M.Fb i0) (M.rd i0).1).2.1 W'
    have hin : W' ∈ Z := Finset.mem_union_left _ hW'
    have h1 := hg2 W' hin s hs
    have h2 : W'.1.valuation s ^ ((m + 1 : ℕ) : ℤ) ≤ W'.1.valuation s ^ (1 : ℤ) := (valuation_zpow_le_zpow_iff_of_isUnif₂ hs _ _).2 (by omega)
    rw [zpow_one] at h2
    exact lt_of_le_of_lt (h1.trans h2) hs.1
end SeparatingFunction
end PadicSections.G.LocalCurveModels
