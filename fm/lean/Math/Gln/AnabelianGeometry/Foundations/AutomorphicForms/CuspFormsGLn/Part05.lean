import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
theorem ringHom_map_finsum {Om Om' : Type} [Field Om] [Field Om'] (e : Om →+* Om') {α : Sort _} (f : α → Om) : e (∑ᶠ i, f i) = ∑ᶠ i, e (f i) :=
  e.toAddMonoidHom.map_finsum_of_injective e.injective f
theorem completeHomogeneous_map {Om Om' : Type} [Field Om] [Field Om'] (e : Om →+* Om') (A : Multiset Om) (n : ℕ) :
    FunctionFieldLFunctionRoots.hC (A.map e) n = e (FunctionFieldLFunctionRoots.hC A n) := by
  unfold FunctionFieldLFunctionRoots.hC
  rw [← PowerSeries.coeff_map, map_multiset_prod (PowerSeries.map e), Multiset.map_map, Multiset.map_map]
  congr 3
  funext a
  ext m
  simp
theorem coefficient_embedding_holds : WhittakerChangeOfValues := by
  intro ka K Om _ _ _ _ _ _ om ψ k _ Om' _ e N φ W
  refine ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, fun g hg γ => congrArg e (h1 g hg γ), fun g h hg hh => congrArg e (h2 g h hg hh), fun j a b g hg => ?_⟩,
    fun ⟨h0, h1, h2, ⟨M, hM, h4⟩, h3⟩ => ⟨h0, fun g hg γ => congrArg e (h1 g hg γ), fun g h hg hh => congrArg e (h2 g h hg hh),
      ⟨M, hM, fun g z a b c => congrArg e (h4 g z a b c)⟩, fun j a b g hg => ?_⟩,
    fun ⟨h0, h1, h2⟩ => ⟨fun n g hn hg => ?_, fun g hg => ?_, fun g hg => ⟨?_, ?_⟩⟩, fun d => ?_,
    fun sq V A ⟨h0, h1⟩ => ⟨by simpa using h0, fun n t ht g hg => ?_⟩⟩
  · obtain ⟨D₀, h⟩ := h3 j a b g hg
    refine ⟨D₀, fun D hD R hR nu hn => ?_⟩
    have := congrArg e (h D hD R hR nu hn)
    rwa [map_sum, map_zero] at this
  · obtain ⟨D₀, h⟩ := h3 j a b g hg
    refine ⟨D₀, fun D hD R hR nu hn => ?_⟩
    have := congrArg e (h D hD R hR nu hn)
    rwa [map_sum, map_zero] at this
  · have := congrArg e (h0 n g hn hg)
    rwa [map_mul] at this
  · simp [h1 g hg]
  · refine (h2 g hg).1.subset fun c hc => ⟨hc.1, fun h => hc.2 ?_⟩
    rw [Function.comp_apply, h, map_zero]
  · have := congrArg e (h2 g hg).2
    simp only [ringHom_map_finsum] at this
    exact this
  · unfold DegreeClassIntegral
    simp only [ringHom_map_finsum, map_div₀, map_natCast, Function.comp_apply]
  · have := congrArg e (h1 n t ht g hg)
    simp only [ringHom_map_finsum, map_mul, map_pow] at this
    rw [completeHomogeneous_map]
    exact this
end PadicSections.G.FunctionFieldLanglands.B2
