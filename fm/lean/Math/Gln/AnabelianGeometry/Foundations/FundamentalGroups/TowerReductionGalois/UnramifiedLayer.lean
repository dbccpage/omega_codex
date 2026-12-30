import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.LayerRestrictedRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionSteps
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem goodRed_red_eq_res {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (a : F) (h : a ∈ G.A) : G.red a = G.res ⟨a, h⟩ := by
  unfold GoodRed.red
  exact dif_pos h

theorem galois_unramified_layer_residueAction (hU : TrivialInertiaIffUnramified)
    {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    {l : ℕ} (hb : IsBaseChangeFunctionField k L A F) (hl : l.Prime) (hl0 : (l : k) ≠ 0)
    {S : Set (HPlace k L)} {z : HPlace k L}
    {O : ValuationSubring A} [Algebra (IsLocalRing.ResidueField O) L]
    (hO : O.comap (algebraMap L A) = z.1)
    (R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S))
    (hGL : ∀ a : L, ∃ h : algebraMap L F a ∈ R.Gr.A, R.Gr.res ⟨_, h⟩ = a)
    (B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)))
    (hBc : B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = R.Gr.A)
    (r : B →+* twT k L A l (insert z S))
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) < 1)
    (hrL : ∀ a : L, ∃ h : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a) ∈ B,
      r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a)
    (hB : ∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (x : twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      σ x ∈ B ↔ x ∈ B)
    (ρ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) →* towerGaloisGroup₂ k L A l (insert z S))
    (hρ : ∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b c : B), (c : twT A F AA l (ConstantAndGenericPlaces k L A F S)) = σ b →
      ρ σ (r b) = r c)
    (E0 : IntermediateField F AA) [FiniteDimensional F E0] [IsGalois F E0]
    (hdeg : ∃ a : ℕ, Module.finrank F E0 = l ^ a) (hunr : twUnramOff A F AA (ConstantAndGenericPlaces k L A F S) E0)
    (hle : E0 ≤ twT A F AA l (ConstantAndGenericPlaces k L A F S)) :
    (∀ σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ b : B, ((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA) ∈ E0 →
        ρ σ (r b) = r b) →
      ∀ x : twT A F AA l (ConstantAndGenericPlaces k L A F S), (x : AA) ∈ E0 → σ x = x) ∧
    ∀ τ : towerGaloisGroup₂ k L A l (insert z S), ∃ σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S),
      ∀ b : B, ((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA) ∈ E0 → ρ σ (r b) = τ (r b) := by
  obtain ⟨hset, -, -⟩ := rank_one_over_place k L A hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 O z hO
  have hA : IsAlgClosed A := hb.2.2.1
  have hlA : (l : A) ≠ 0 := by
    intro h; apply hl0
    have : algebraMap k A (l : k) = 0 := by rw [map_natCast]; exact h
    exact (algebraMap k A).injective (by rw [this, map_zero])
  have hlR : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h; apply hl0
    have h2 : algebraMap (IsLocalRing.ResidueField O) L (l : IsLocalRing.ResidueField O) = 0 := by
      rw [h, map_zero]
    rw [map_natCast] at h2
    exact (algebraMap k L).injective (by rw [map_natCast, h2, map_zero])
  letI : Algebra A AA := ((algebraMap F AA).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F AA := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcu : IsUnramifiedOffPlaces (ConstantAndGenericPlaces k L A F S) E0 :=
    (hU A F AA l hA R.Gr.fun_F hl hlA (ConstantAndGenericPlaces k L A F S) E0 inferInstance inferInstance hdeg).1 hunr
  obtain ⟨Fb', _, _, _, _, R', hA1, -, -, huniq, hred, -, hgalb, -, -, φ, hφ⟩ :=
    unramifiedTowerHasGoodReduction_holds A O F L (ConstantAndGenericPlaces k L A F S) l hset hl hlR R E0 hdeg hcu
  letI : Algebra E0 (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := (IntermediateField.inclusion hle).toAlgebra
  haveI : IsScalarTower F E0 (twT A F AA l (ConstantAndGenericPlaces k L A F S)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Normal F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := (isGalois_proLTower A F AA l _).to_normal
  have hA' : R'.Gr.A = B.comap (algebraMap E0 (twT A F AA l (ConstantAndGenericPlaces k L A F S))) := by
    refine (huniq _ ?_).symm
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hBc
  have hjL : ∀ c : L, ∃ h : algebraMap F E0 (algebraMap L F c) ∈ R'.Gr.A,
      R'.Gr.res ⟨_, h⟩ = algebraMap L Fb' c := by
    intro c
    obtain ⟨h, e⟩ := hGL c
    have h' : algebraMap F E0 (algebraMap L F c) ∈ R'.Gr.A := by
      have : algebraMap L F c ∈ R'.Gr.A.comap (algebraMap F E0) := by rw [hA1]; exact h
      exact this
    refine ⟨h', ?_⟩
    rw [← goodRed_red_eq_res, hred _ h, goodRed_red_eq_res _ _ h, e]
  obtain ⟨hi, hs⟩ := layer_residueAction_of_eq_comap B r hrk hB ρ hρ (algebraMap L F) hrL R'.Gr.A hA'
    R'.Gr.res R'.Gr.res_surj R'.Gr.res_eq_zero R'.Gr.red (goodRed_red_eq_res R'.Gr) hjL φ
    (fun σ a _ => hφ σ a ‹_›)
  refine ⟨fun σ h x hx => ?_, fun τ => ?_⟩
  · have := hi σ (fun b ⟨e, he⟩ => h b (by rw [← he]; exact e.2)) ⟨x, hx⟩
    exact this
  · obtain ⟨σ, hσ⟩ := hs τ
    exact ⟨σ, fun b hb => hσ b ⟨⟨_, hb⟩, rfl⟩⟩

end G
end PadicSections
