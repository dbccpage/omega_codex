import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.IsobaricConstituent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticCharacterExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem ev_fin {k : Type} [Field k] [NumberField k] {P : Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ B : Finset (Pl k), ∀ v ∉ B, P v := by
  have h' : {v | ¬ P v}.Finite := h
  refine ⟨h'.toFinset, fun v hv => ?_⟩
  by_contra hn
  exact hv (h'.mem_toFinset.2 hn)

theorem main : WhittakerExponentBound.St_cS → GammaMultiplicativity.St_triv → RankinSelbergIntegrals.St_G3 → WhittakerExponentBound.St_cL → GodementJacquet.CuspidalSumHasNoShift → GodementJacquet.St_sq → IsobaricUniqueness.St_law → TwistedFormSatakeParameters → QuadraticCMCharacterForm := by
  intro hcS htr hG3 hcL hno hsq hlaw htw h0 hA hL F K _ _ _ _ _ _ _ _ _ h2
  obtain ⟨B, hB⟩ := ev_fin ((hlaw F K h2).2)
  obtain ⟨M, N, V, T, V', T', fd, fd', -, -, -, -, -, hBk, -, hOv, hN, hd, hd', hSm, hSm'⟩ := hcS F K 2 B ∅ Nat.prime_two
  have hN2 : 2 ≤ N := by
    have h6 : (6 : ℤ) ∣ (N : ℤ) := (dvd_mul_right 6 _).trans hd
    have h6' : 6 ∣ N := by exact_mod_cast h6
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h6'
    omega
  let κ : Pl F → ℂ := fun v => if Split K v then 1 else -1
  have hκ : ∀ v, κ v = 1 ∨ κ v = -1 := fun v => by
    by_cases hs : Split K v
    · exact Or.inl (if_pos hs)
    · exact Or.inr (if_neg hs)
  have hQ : QuadLaw K κ (V ∪ T) := fun v hv => by
    by_cases hs : Split K v
    · exact Or.inl ⟨if_pos hs, hs⟩
    · exact Or.inr ⟨if_neg hs, (hB v (fun h => hv (hBk h))).resolve_left hs⟩
  have hind : ∀ v ∉ V ∪ T, ind K (SatakeSystemBackground.one : Sys K) v = {1, κ v} := fun v hv => by
    rcases hQ v hv with ⟨h1, h⟩ | ⟨h1, h⟩
    · rw [h1, ind_split v h]
    · rw [h1, ind_inert v h]
  obtain ⟨o, -, ho, -⟩ := htr K
  obtain ⟨Y, hY⟩ := hA F K N (V ∪ T) (V' ∪ T') (fun _ hre _ => hre F (Or.inl inferInstance)) (by rw [h2]; exact Nat.prime_two) hN hd hd' hSm hSm' o SatakeSystemBackground.one (fun w _ => ho w)
  have hY' : ∀ v ∉ V ∪ T, Y.HasIsobaricSatakeParameters v {1, κ v} := fun v hv => by
    rw [← hind v hv]; exact hY v hv
  obtain ⟨η, h1, h3⟩ := fin htr hG3 hcL hno hsq htw F K (V ∪ T) (V' ∪ T') hOv κ hκ hind Y.r Y.f Y.x hY'
  exact ⟨N, V ∪ T, V' ∪ T', η, κ, ⟨hN2, hSm⟩, ⟨hN2, hSm'⟩, hOv, h1, h3, hQ, hind⟩

end GeneralLinearForms.Proofs₂.QuadraticCharacterExistence
