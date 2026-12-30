import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.KernelSubfield

noncomputable section

open Classical

namespace PadicSections.G.DerivationActionKernelProof

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.DerivationOnSubset PadicSections.G.DerivationIterateRules PadicSections.G.IteratedDerivationKernel PadicSections.G.DerivationSpanInduction PadicSections.G.DerivationIndependenceLift
  PadicSections.G.CommonDerivationKernel

theorem derivationActionAndKernel_holds : DerivationActionAndKernel := by
  intro p k Ω _ _ _ hp hUm C hC L F₁ hSL hF r x δ hxL hD hx hL' hδL hker hcomm hnil hreg
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hF
  have hcF : CharP C.F p := by
    have := hUm.1
    exact charP_of_injective_algebraMap (algebraMap k C.F).injective p
  have hLF : ∀ c ∈ L, algebraMap k C.F c ∈ F₁ := fun c hc => hF1 (Subfield.mem_map.2 ⟨c, hc, rfl⟩)
  have hLL : Lpw p 1 L ≤ L := by
    unfold Lpw
    rw [Subfield.closure_le]
    rintro y ⟨c, hc, rfl⟩
    exact L.pow_mem hc _
  have hk0 : ∀ c : k, algebraMap k C.F c ∈ algebraMap Ω C.F '' (k0 k k Ω : Set Ω) := fun c =>
    ⟨algebraMap k Ω c, AlgHom.mem_fieldRange.2 ⟨c, rfl⟩, (IsScalarTower.algebraMap_apply k Ω C.F c).symm⟩
  have hspanV : ∀ Vs : Subring C.F, (∀ c : k, algebraMap k C.F c ∈ Vs) →
      (∀ i, ∀ f ∈ F₁, f ∈ Vs → δ i f ∈ Vs) → ∀ f ∈ F₁, f ∈ Vs →
      f ∈ Submodule.span k {g | g ∈ F₁ ∧ g ∈ Vs ∧ ∀ i, δ i g = 0} :=
    fun Vs h1 h2 f hf hv =>
      span_univ (⟨hD, fun i => hLF _ (hxL i), h1, h2,
        fun i j => by rw [hx i j]; by_cases h : i = j <;> simp [h], hcomm, hnil⟩ : Hyp F₁ Vs δ x p) hp hf hv
  refine ⟨commonDerivationKernel₂ F₁ δ hD, fun f hf => hf.1, ?_, ?_, ?_, ?_⟩
  · rintro _ hm
    obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hm
    exact ⟨hLF c (hLL hc), fun i => hL' i c hc⟩
  · apply le_antisymm
    · rw [← hF2]
      exact Subfield.closure_mono (Set.union_subset_union_right _ fun f hf => hf.1)
    · rw [← hF2, Subfield.closure_le]
      rintro f (hf | hf)
      · exact Subfield.subset_closure (Or.inl hf)
      · have hs := hspanV ⊤ (fun _ => trivial) (fun _ _ _ _ => trivial) f hf trivial
        refine Submodule.span_induction (p := fun y _ => y ∈ Subfield.closure
          ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (commonDerivationKernel₂ F₁ δ hD : Set C.F))) ?_ ?_ ?_ ?_ hs
        · rintro g ⟨hg1, _, hg3⟩
          exact Subfield.subset_closure (Or.inr ⟨hg1, hg3⟩)
        · exact Subfield.zero_mem _
        · intro a b _ _ ha hb
          exact Subfield.add_mem _ ha hb
        · intro c a _ ha
          rw [Algebra.smul_def]
          exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inl (hk0 c))) ha
  · intro n y hy hind
    apply hF3 n y (fun j => (hy j).1)
    exact indep_up L (Lpw p 1 L) δ F₁ hD hLF hδL hker n y (fun j => (hy j).1)
      (fun i j => (hy j).2 i) hind
  · intro V hV h hh hhV
    obtain ⟨n, c, f, hf, rfl⟩ := hF4 V hV h hh hhV
    have hVs := hspanV V.1.toSubring
      (fun c => by rw [IsScalarTower.algebraMap_apply k Ω C.F]; exact V.2.1 _)
      (fun i f hf hv => hreg i V f hf hv)
    have hmem : ∑ i, c i • f i ∈ Submodule.span k
        {g | g ∈ F₁ ∧ g ∈ V.1.toSubring ∧ ∀ i, δ i g = 0} :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hVs _ (hf i).1 (hf i).2)
    obtain ⟨m, a, g, hg⟩ := Submodule.mem_span_set'.1 hmem
    exact ⟨m, a, fun j => g j, fun j => ⟨⟨(g j).2.1, (g j).2.2.2⟩, (g j).2.2.1⟩, hg.symm⟩

end PadicSections.G.DerivationActionKernelProof
