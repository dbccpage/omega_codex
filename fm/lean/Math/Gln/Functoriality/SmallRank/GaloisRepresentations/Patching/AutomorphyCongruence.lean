import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting

theorem automorphicForms_complex_to_adic : T.AutomorphicFormsComplexToAdic := fun a l _ K _ ι 𝒰 r T₀ E h hL hT =>
  ⟨DefiniteUnitaryAutomorphy.fac 𝒰.D T₀, DefiniteUnitaryAutomorphy.aut ι 𝒰 r T₀ E h hL hT, Subtype.val, fun _ => rfl, fun Q b χ hA =>
    ⟨fun x _ => x.2, fun x => by
      change DefiniteUnitaryAutomorphy.O ι _ ⊓ _ ≠ ⊥ ↔ _
      rw [DefiniteUnitaryAutomorphy.S_eq ι 𝒰.D T₀ hA _ fun _ => DefiniteUnitaryAutomorphy.one_map E]
      exact DefiniteUnitaryAutomorphy.O_ne ι, fun y hy => ⟨⟨y, DefiniteUnitaryAutomorphy.occursAtTameParahoricLevel_of_occursAtLevel ι hT hA hy⟩, rfl⟩⟩⟩

theorem mono : IwahoriLevelMonotone := fun a K _ 𝒰 Q Q' x hQ h => by
  have hl : 𝒰.D.lev Q' (iwahoriLevelType K a) ≤ 𝒰.D.lev Q (iwahoriLevelType K a) :=
    inf_le_inf_left _ (le_iInf₂ fun w hw => iInf₂_le w (hQ hw))
  have hle : ParahoricCharacterForms 𝒰.D 𝒰.Δ Q (iwahoriLevelType K a) 1 ≤ ParahoricCharacterForms 𝒰.D 𝒰.Δ Q' (iwahoriLevelType K a) 1 := fun f hf =>
    ⟨hf.1, fun u hu x => by simpa [chB] using hf.2 u (hl hu) x⟩
  exact fun e => h (le_bot_iff.1 (e ▸ inf_le_inf_left _ hle))

theorem cong : CharacterChangeCongruence := by
  intro a l _ K _ ι 𝒰 r Q b χ χ' x hcm hL h hA hA' hl hn hO
  have dv : _root_.PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨T₀, -, -, hC, -⟩ := _root_.PolarisedDeformation.th2.exists_representatives_cover_ell (l := l) (K := K) inferInstance dv ∅ (by simp) (by simp)
  have hT : ∀ P : Ideal Zb, P.IsMaximal → _root_.PolarisedDeformation.GreenbergWilesCohomology.Out (_root_.PolarisedDeformation.kp K) T₀ P → (l : Zb) ∉ P :=
    fun P hP ho => ((hC P hP).1 ho).2
  have back : ∀ {ψ : ∀ w : TameTaylorWilesSystems.Pl K, Fin a → Fv w → ℂ}, Adm (_root_.PolarisedDeformation.kp K) ∅ Q b ψ →
      Adm (_root_.PolarisedDeformation.kp K) T₀ Q b fun w j y => ι.symm (ψ w j y) := fun hB =>
    ⟨fun w hw => ⟨fun P hP => ⟨(hC P hP.1).2 ⟨Set.notMem_empty _, hl w hw P hP⟩, ((hB.1 w hw).1 P hP).2⟩,
      (hB.1 w hw).2.1, (hB.1 w hw).2.2.1, fun j => DefiniteUnitaryAutomorphy.tame_ι ι.symm ((hB.1 w hw).2.2.2 j)⟩, hB.2⟩
  obtain ⟨D₀, 𝒜, e, he, hh⟩ := automorphicForms_complex_to_adic a l K ι 𝒰 r T₀ ⊥ h hL hT
  have k1 := hh Q b _ (back hA)
  have k2 := hh Q b _ (back hA')
  simp only [RingEquiv.apply_symm_apply] at k1 k2
  obtain ⟨z, rfl⟩ := k1.2.2 x (by simpa using hO)
  obtain ⟨z', hz, hc⟩ := TameTaylorWilesSystems.heckeCongruence l a ⊥ _ K T₀ 𝒰.Γ 𝒰.U 𝒰.Δ D₀ Unit _ _ 𝒜 𝒜 Q b _ _ hcm
    inferInstance hT (by simp) (back hA) (back hA') hn z ((k1.2.1 z).2 hO)
  refine ⟨e z', (k2.2.1 z').1 hz, ?_⟩
  rw [← he, ← he]
  exact hc

end RankTwoModularityLifting
