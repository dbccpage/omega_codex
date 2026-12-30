import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.CentralCharacter

open Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityFiniteDimension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem main : AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → AdelicAnalysis.St_avg → BumpOperatorPreservesCuspidalSpace → BumpOperatorLinear → BumpOperatorsCommute → St_adE → St_adF := by
  intro hchar hcusp havg hA hN hC hE k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M β q hμ hβ 𝒴 h𝒴
  by_cases hbot : ∀ v ∈ 𝒴, v = 0
  · have : 𝒴 ≤ ⊥ := fun v hv => (Submodule.mem_bot ℂ).2 (hbot v hv)
    exact Submodule.finiteDimensional_of_le this
  push Not at hbot
  obtain ⟨v0, hv0, hne⟩ := hbot
  have descentField1 : ∀ w ∈ 𝒴, ∀ z : (Ad k)ˣ, ∃ c : ℂ, ∀ g, w (blockScalarDiagonal f.n z * g) = c * w g := by
    intro w hw z
    rcases (h𝒴 w hw).1 with rfl | ⟨h, -⟩
    · exact ⟨0, fun g => by simp⟩
    · exact h.cen z
  obtain ⟨h0, -⟩ := ((h𝒴 v0 hv0).1.resolve_left hne)
  obtain ⟨η, hη, hηv, -⟩ := (hchar k).1 ⟨f.n, f.pos, v0, h0⟩
  obtain ⟨u, hu⟩ := (hchar k).2 η hη
  have hz : ∀ w ∈ 𝒴, ∀ x g, w (blockScalarDiagonal f.n (zr k x) * g) = exp (-(u * x) * I) * w g := by
    intro w hw x
    obtain ⟨b, hb⟩ := descentField1 w hw (zr k x)
    obtain ⟨c, hc⟩ := descentField1 (v0 + w) (𝒴.add_mem hv0 hw) (zr k x)
    exact one_char (fun g => blockScalarDiagonal f.n (zr k x) * g) v0 w _ b c (fun g => by rw [← hu]; exact hηv _ g) hb (fun g => hc g) hne
  set 𝒲 : Submodule ℂ (AdelicBoundedContinuous k f.n) := CentralCharacterSubspace havg M u
  have hin : ∀ v ∈ 𝒴, ∃ φ : 𝒲, LL 𝒲 φ = v := by
    intro v hv
    rcases (h𝒴 v hv).1 with rfl | ⟨h, -⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨C, hC⟩ := h.bdd
      refine ⟨⟨BoundedContinuousFunction.ofNormedAddCommGroup v h.cont C hC, ?_⟩, rfl⟩
      exact ⟨(hcusp k f.n v).1 h, (h𝒴 v hv).2.1, hz v hv⟩
  let K : ι → (G k f.n → ℂ) → (G k f.n → ℂ) := fun i => cJ μ A i (fun x => (β i x.val : ℂ))
  have hop : ∀ i, ∃ a : Module.End ℂ 𝒲, ∀ φ : 𝒲, ((a φ).1 : G k f.n → ℂ) = K i φ.1 := fun i =>
    exists_end_coe_eq_of_linear 𝒲 (K i) (fun φ hφ => hA k 𝕜 μ ι A f.n M u i (β i) hμ f.pos (hβ i).1 φ hφ) (hN k 𝕜 μ ι A f.n i (β i) hμ (hβ i).1)
  choose a ha using hop
  have hcomm : ∀ i j, Commute (a i) (a j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · refine LinearMap.ext fun φ => LL_injective 𝒲 ?_
      show ((a i (a j φ)).1 : G k f.n → ℂ) = ((a j (a i φ)).1 : G k f.n → ℂ)
      rw [ha, ha, ha, ha]
      exact hC k 𝕜 μ ι A f.n M u i j (β i) (β j) hμ hij (hβ i).1 (hβ j).1 φ.1
  set T : Module.End ℂ 𝒲 := ((Finset.univ : Finset ι).toList.map a).prod with hTd
  have hT : ∀ (c : ι → ℂ) v, (∀ i, a i v = c i • v) → T v = (∏ i, c i) • v := fun c v h => by
    rw [hTd, eig_list a c v h, Finset.prod_map_toList]
  have hTc : ∀ φ : 𝒲, LL 𝒲 (T φ) = archKernelOperatorProd μ A β φ.1 := fun φ => LL_list_prod_eq_foldr 𝒲 K a ha _ φ
  have hf : ∀ c : ℂ, c ≠ 0 → FiniteDimensional ℂ (Module.End.eigenspace T c) := by
    intro c hc
    have := hE k 𝕜 μ ι A f.n M u β hμ f.pos (fun i => (hβ i).1) c hc
    let j : Module.End.eigenspace T c →ₗ[ℂ] Submodule.span ℂ {φ : AdelicBoundedContinuous k f.n | IsCuspidalWithRealCentralCharacter M u φ ∧ archKernelOperatorProd μ A β φ = c • (φ : G k f.n → ℂ)} :=
      (𝒲.subtype.domRestrict _).codRestrict _ (fun φ => Submodule.subset_span ⟨φ.1.2, by
        have := Module.End.mem_eigenspace_iff.1 φ.2
        show archKernelOperatorProd μ A β φ.1.1 = _
        rw [← hTc, this]; rfl⟩)
    exact FiniteDimensional.of_injective j (fun x y h => Subtype.ext (Subtype.ext (by
      have h' : (j x).1 = (j y).1 := congrArg Subtype.val h
      exact h')))
  have hZ := alg a hcomm T hT hf _ q le_rfl (fun i => (hβ i).2)
  have : 𝒴 ≤ (CommonKernel₃ a q).map (LL 𝒲) := by
    intro v hv
    obtain ⟨φ, rfl⟩ := hin v hv
    refine ⟨φ, mem_commonKernel_iff₂.2 fun i => LL_injective 𝒲 ?_, rfl⟩
    funext g
    rw [LL_aeval_eq_sum 𝒲 (K i) (a i) (ha i)]
    exact (h𝒴 _ hv).2.2 i g
  exact Submodule.finiteDimensional_of_le this

end GeneralLinearForms.Proofs₂.AdmissibilityFiniteDimension
