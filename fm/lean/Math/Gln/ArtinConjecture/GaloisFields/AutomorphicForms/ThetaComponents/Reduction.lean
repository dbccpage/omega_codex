import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.PeriodImpliesMember
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralFamilyMembership
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem theta_components_reduction_holds : ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness.J := by
  intro h2 h3 h4 h1 hIn hTr hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ1, e1⟩ := h1 hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ2, e2⟩ := h2 hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ3, e3⟩ := h3 hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  obtain ⟨κ4, e4⟩ := h4 hIn hTr hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨max (max κ1 κ2) (max κ3 κ4), fun κ hκ Tw hN S t ht i J φ a hE j => ?_⟩
  have hc := hE.2.1 j
  have c1 := e1 κ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ) Tw hN S t ht i J φ a hE j hc
  have c2 := e2 κ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ) Tw hN S t ht i J φ a hE j hc
  have c3 := e3 κ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ) Tw hN S t ht i J φ a hE j hc
  have c4 := e4 κ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ) Tw hN S t ht i J φ a hE j hc
  have hsph : ArtinGalois.Aut.Sph (φ j) := by
    refine Filter.eventually_cofinite.2 ((Tw.S.finite_toSet).subset fun v hv => ?_)
    by_contra h
    exact hv ⟨_, hE.2.2.1 j v h⟩
  have hreg : UnitaryTraceFormula.RegAlg (form (2 * n + 1) (Nat.succ_pos _) (φ j) hc) := by
    intro τ
    refine ⟨(Tw.l τ).map fun m : ℤ => (m : ℂ), c2 τ, Multiset.Nodup.map Int.cast_injective (Tw.nodup τ), fun z hz => ?_⟩
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨m - n, ?_⟩
    simp only [form]
    push_cast
    ring
  have hmem : Tw.Member i.1 (fun w => a j w.1) (form (2 * n + 1) (Nat.succ_pos _) (φ j) hc) :=
    ⟨⟨hN.symm, Tw.odd, hsph, hreg, c1⟩, c2, fun w => hE.2.2.1 j w.1 w.2, c4.1, c4.2.1⟩
  obtain ⟨t₀, ht₀, hi⟩ := i.2.2
  obtain ⟨f₀, hm₀⟩ := ht₀
  rw [hi]
  exact ⟨⟨_, hmem⟩, f₀, form (2 * n + 1) (Nat.succ_pos _) (φ j) hc, hm₀.1.1, hN.symm, hm₀, hmem,
    c3 t₀ ⟨f₀, hm₀⟩ hi f₀ hm₀, c4.2.2 t₀ ⟨f₀, hm₀⟩ hi f₀ hm₀.1.1 hN.symm hm₀⟩
end ArtinGaloisProofs.SpectralFamilyMembership
