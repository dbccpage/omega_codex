import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField Matrix
noncomputable section
namespace GT
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
namespace Std
theorem core {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : G2 𝕜 →* H) (V : Submodule ℂ (H → ℂ)) {W : Set (H → ℂ)}
    {M P : Submodule ℂ (G2 𝕜 → ℂ)} (hM : IsIrreducibleAdmissibleLieKModule M) (hP : IsGK P) (ℓ : (H → ℂ) →ₗ⋆[ℂ] ℂ) {ψ : H → ℂ}
    (hψ : ψ ∈ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap j M V T ∧ (∀ f ∈ M, T f ∈ W) ∧ φ ∈ M.map T})
    (h0 : ℓ ψ ≠ 0) (hm : Maps (MonoidHom.id _) P M) : ∃ T, IsGKModuleMap j P V T ∧ ∃ f ∈ P, ℓ (T f) ≠ 0 := by
  have h1 : ∃ T₀, IsGKModuleMap j M V T₀ ∧ ∃ f₀ ∈ M, ℓ (T₀ f₀) ≠ 0 := by
    by_contra hc
    refine h0 (LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hψ))
    rintro _ ⟨T, a, -, y, hy, rfl⟩
    exact by_contra fun z => hc ⟨T, a, y, hy, z⟩
  obtain ⟨T₀, hT, f₀, hf₀, hl⟩ := h1
  obtain ⟨S, hS, f₁, hf₁, hne⟩ := hm
  have hd : ∀ f ∈ P, ∀ X, lieDerivativeAlong (MonoidHom.id _) X (S f) = S (lieDerivativeAlong (MonoidHom.id _) X f) :=
    fun f hf X => funext fun g => ((hS f hf).2.2 X g).deriv
  have hQ : IsGK (P.map S) := by
    rintro _ ⟨f, hf, rfl⟩
    have h := hM.1 (S f) (hS f hf).1
    exact ⟨h.1, h.2.1, fun k hk => ⟨rt k f, (hP f hf).2.2.1 k hk, (hS f hf).2.1 k hk⟩,
      fun X => ⟨_, (hP f hf).2.2.2 X, (hd f hf X).symm⟩⟩
  have hQM : P.map S ≤ M := Submodule.map_le_iff_le_comap.2 fun f hf => (hS f hf).1
  rcases hM.2.2.1 _ hQM hQ with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_map_of_mem hf₁)) hne
  obtain ⟨f₂, hf₂, rfl⟩ := h.symm ▸ hf₀
  refine ⟨T₀ ∘ₗ S, fun f hf => ⟨(hT _ (hS f hf).1).1, fun k hk => ?_, fun X g => ?_⟩, f₂, hf₂, hl⟩
  · rw [LinearMap.comp_apply, (hS f hf).2.1 k hk]
    exact (hT _ (hS f hf).1).2.1 k hk
  · have h2 := (hT _ (hS f hf).1).2.2 X g
    rw [hd f hf X] at h2
    exact h2
end Std
theorem stdR : StdR := by
  intro K _ _ π ℓ w ⟨ψ, hψ, h0⟩
  obtain ⟨M, m0, m1, m2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flR π w
  obtain ⟨φ0, ⟨β, a, ε, hc, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twR LocalHarmonicAnalysis.langlandsUnitaryReal₂ m0
  have gk : IsGK (AutomorphicRepresentationsGL.realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
  obtain ⟨T, hT, f, hf, hl⟩ := Std.core (jR w) π.1 m1 gk ℓ (m2 hψ) h0 hm
  exact ⟨β, a, ε, T, hc, ⟨β, a, ε, hc, ha, rfl, T, hT, f, hf, fun e => hl (by rw [e, map_zero])⟩, gk, hT, f, hf, hl⟩
theorem stdC_holds : StdC := by
  intro K _ _ π ℓ w ⟨ψ, hψ, h0⟩
  obtain ⟨M, m0, m1, m2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors.flC π w
  obtain ⟨φ0, ⟨a, ha, -, hm⟩, -⟩ := LocalHarmonicAnalysis.Lr.G.twC LocalHarmonicAnalysis.langlandsUnitaryComplex₂ m0
  have gk : IsGK (stdC a) := isGK_span_prin
  obtain ⟨T, hT, f, hf, hl⟩ := Std.core (jC w) π.1 m1 gk ℓ (m2 hψ) h0 hm
  exact ⟨a, T, ⟨a, ha, rfl, T, hT, f, hf, fun e => hl (by rw [e, map_zero])⟩, gk, hT, f, hf, hl⟩
end GT
