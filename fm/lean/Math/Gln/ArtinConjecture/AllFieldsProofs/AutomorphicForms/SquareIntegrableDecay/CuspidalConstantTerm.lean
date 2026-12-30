import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.ConstantTermStatements
set_option autoImplicit false
open NumberField MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.CuspidalConstantTermExponents

theorem exists_refl {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (h : 2 ≤ l.β.r) : ∃ a, ArtinAllFieldsProofs.P3_11.Refl l a := by
  classical
  obtain ⟨j₁, hj₁⟩ := l.β.surj ⟨1, by omega⟩
  have hex : ∃ a : ℕ, ∃ ha : a < n, (l.β.blk ⟨a, ha⟩ : ℕ) ≠ 0 :=
    ⟨j₁, j₁.2, by simp [hj₁]⟩
  obtain ⟨ha, hne⟩ := Nat.find_spec hex
  obtain ⟨j₀, hj₀⟩ := l.β.surj ⟨0, by omega⟩
  have key : ∀ j : Fin n, (j : ℕ) < Nat.find hex ↔ (l.β.blk j : ℕ) = 0 := fun j =>
    ⟨fun hj => by
      by_contra hc
      exact Nat.find_min hex hj ⟨j.2, hc⟩,
    fun hj => by
      by_contra hc
      have hm : l.β.blk ⟨Nat.find hex, ha⟩ ≤ l.β.blk j := l.β.mono (Fin.mk_le_of_le_val (not_lt.1 hc))
      have := Fin.le_def.1 hm
      omega⟩
  refine ⟨Nat.find hex, ?_, ha, fun j j' he => by rw [key, key, he]⟩
  have := (key j₀).2 (by simp [hj₀])
  omega

end ArtinAllFieldsLemmas.CuspidalConstantTermExponents

namespace ArtinAllFieldsProofs.P3_11
open TwistedTraceFormula.S in
theorem cuspidalConstantTermOfDecay_holds : ArtinAllFieldsProofs.P3_11.CuspidalConstantTermOfDecay := by
  unfold ArtinAllFieldsProofs.P3_11.CuspidalConstantTermOfDecay
  intro hL hT hQ hR hZ hC hD hN K _ n J V F lam c β d hn hJ hV hF hum hKT hE hH hβ hne hfine hDec
  let l := lOf β
  simp only [CTz, not_forall] at hne
  obtain ⟨ν, E, q, g, hg⟩ := hne
  have H : MinimalConstantTermHyp J F lam l ν E := ⟨hn, hJ, hF, hum, hE, q, hfine⟩
  obtain ⟨hcb, hloc⟩ := hL K n J F lam l ν E H
  have t1 : LocalHarmonicAnalysis.FlathNumberField.tG (1 : GL (Fin n) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K)) = 1 := by
    simpa using LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self (1 : AutomorphicRepresentationsGL.GA K (Fin n))
  have hf0 : constantTermOnLevi l ν E F g.1 ≠ 0 := Function.ne_iff.2 ⟨1, by
    simp only [constantTermOnLevi, map_one, t1, one_mul, Pi.zero_apply]
    exact hg⟩
  obtain ⟨ρ, R, hpr, hinf, hseed⟩ := hT K n l _ (hcb g.1) hf0
  obtain ⟨hcont, heqv⟩ := hQ K n J F lam l ρ R ν E H hcb hloc
  have htk := hR K n J V F lam c d l ρ R ν E H hV hKT hH hcb hloc
  obtain ⟨z, Φ, hInd, htk', hdec⟩ := hZ K n J V lam c d l ρ R (Phi0 l R ν E F) hn hcont ⟨g.1, hpr⟩ heqv htk
    fun a ha => hD K n J F lam l ρ R ν E H hcb hloc hDec a ha
  obtain ⟨x, hx⟩ := hC K n l ρ z R Φ d hn hInd htk'.2
  obtain ⟨a, ha⟩ := ArtinAllFieldsLemmas.CuspidalConstantTermExponents.exists_refl l hβ
  exact ⟨l, ρ, z, R, Φ, rfl, hInd, htk'.1, hinf, htk'.2, hseed d x hx, hN K n l ρ z R Φ a hInd ha (hdec a ha)⟩

end ArtinAllFieldsProofs.P3_11
