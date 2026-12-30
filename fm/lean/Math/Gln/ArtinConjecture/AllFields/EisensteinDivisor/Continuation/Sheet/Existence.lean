import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.InitialPoint
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} (P : Th.ComplexesTheorems) (σ : Spot Th S j)
include P

theorem seed (𝔰 : Ideal σ.B) [𝔰.IsPrime] (h : S.IsSeedPt (𝔰.comap σ.δ)) (chain : S.IsChain (S.ratios (𝔰.comap σ.δ))) :
    ∃ e : σ.Seed, (maximalIdeal e.X).comap e.φ = 𝔰 := by
  obtain ⟨X, _, _, φ, sheet, rfl⟩ := exists_sheet P σ.large h
  have := (sheet_dense P σ.large sheet).1
  obtain ⟨D, _, _, _, ρ, _, onto, ker⟩ := AdicCompletionLimits.exists_quot (J := (σ.I ⊔ σ.subsequentParameterIdeal).map φ) (by
    simp only [Spot.I, Spot.subsequentParameterIdeal, Ideal.map_sup, Ideal.map_iSup, sup_le_iff, iSup_le_iff, ← map_pt, sheet.on.near.map_globalCharacterIdeal_le_of_near, implies_true, and_self])
  have e := eis_ideal P sheet.on.near chain
  rw [sheet.on.eq_bot, sup_bot_eq, ← ker] at e
  obtain ⟨ψ, c⟩ := AdicCompletionLimits.exists_factor σ.onto (g := ρ.comp φ) fun b m => e.le (Ideal.mem_map_of_mem φ (Ideal.ker_le_comap _ m))
  exact ⟨{ X, D, φ, ρ, ψ, sheet, chain, onto, ker, comm := RingHom.congr_fun c }, rfl⟩

end ArtinAllFields.EisensteinContinuation₃.Sh
