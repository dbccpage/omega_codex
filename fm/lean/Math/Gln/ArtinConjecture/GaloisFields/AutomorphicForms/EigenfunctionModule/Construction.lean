import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EigenfunctionModule
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionModule₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.Mo

theorem inverseRootsAt_ne_zero {k : Type} [Field k] [NumberField k] {r : ℕ} (x : Dat k) (v : RamanujanSelberg.Pl k) (i : Fin r) : inverseRootsAt x v i ≠ 0 := by
  unfold inverseRootsAt; split_ifs with h
  · exact inv_ne_zero (h.choose_spec.1 i)
  · exact one_ne_zero

theorem eq_sum_inverseRootsAt_inv_pow {k : Type} [Field k] [NumberField k] {r : ℕ} (x : Dat k) (v : RamanujanSelberg.Pl k)
    (h : ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, x v m = ∑ i, t i ^ m) (m : ℕ) : x v m = ∑ i : Fin r, (inverseRootsAt x v i)⁻¹ ^ m := by
  simp only [inverseRootsAt, dif_pos h, inv_inv]; exact h.choose_spec.2 m

theorem eigenfunction_module_of_stability_facts (h1 : GoodFunctionsSubspace) (h2 : GoodUnderRightTranslation) (h3 : GoodUnderDerivatives) (h4 : DerivativesLinearOnGood) (h5 : GoodUnderConvolution) (h6 : EigenfunctionUnderConvolution)
    (h7 : EigenfunctionUnderDerivatives) (h8 : DerivativesAndRightTranslation) (h9 : SmoothOfGoodTransport) (h10 : RationalInvarianceTransport) (h11 : EigenfunctionTransportInverseRoots) : ModOf := by
  intro k _ _ _ r Z hr Sg x f e hE hG hX hf0
  have hL := h1 k r Z hr
  let Gd : Submodule ℂ (RamanujanSelberg.G k r → ℂ) :=
    { carrier := {φ | IsSmoothAutomorphicModerateGrowth φ}
      add_mem' := fun ha hb => hL.2.1 _ _ ha hb
      zero_mem' := hL.1
      smul_mem' := fun c _ h => hL.2.2 c _ h }
  let P : Submodule ℂ (RamanujanSelberg.G k r → ℂ) → Prop := fun V' => f ∈ V' ∧ ∀ φ ∈ V', (∀ g, (fun a => φ (a * g)) ∈ V') ∧
    (∀ l, der l φ ∈ V') ∧ ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V'
  let V := sInf {V' | P V'}
  have hPV : P V := by
    refine ⟨Submodule.mem_sInf.2 fun p hp => hp.1, fun φ hφ => ⟨fun g => ?_, fun l => ?_, fun β hβ he => ?_⟩⟩
    · exact Submodule.mem_sInf.2 fun p hp => (hp.2 φ (Submodule.mem_sInf.1 hφ p hp)).1 g
    · exact Submodule.mem_sInf.2 fun p hp => (hp.2 φ (Submodule.mem_sInf.1 hφ p hp)).2.1 l
    · exact Submodule.mem_sInf.2 fun p hp => (hp.2 φ (Submodule.mem_sInf.1 hφ p hp)).2.2 β hβ he
  have hPG : P Gd := ⟨hG, fun φ hφ => ⟨fun g => h2 k r Z hr φ g hφ, fun l => h3 k r Z hr φ l hφ,
    fun β hβ he => h5 k r Z hr Sg x φ β hφ he hβ⟩⟩
  have hVG : V ≤ Gd := sInf_le hPG
  let W := Submodule.span ℂ {ψ | ∃ φ ∈ V, IsHeckeEigenfunctionAt Sg x φ ∧ ∃ g, ψ = fun a => φ (a * g)}
  have hWV : W ≤ V := by
    refine Submodule.span_le.2 ?_
    rintro ψ ⟨φ, hφ, -, g, rfl⟩
    exact hPV.2 φ hφ |>.1 g
  have hPW : P W := by
    refine ⟨Submodule.subset_span ⟨f, hPV.1, hX, 1, by funext a; simp⟩, fun φ hφ => ⟨fun g => ?_, fun l => ?_, fun β hβ he => ?_⟩⟩
    · induction hφ using Submodule.span_induction with
      | mem ψ hψ =>
        obtain ⟨φ', hφ', he', g', rfl⟩ := hψ
        exact Submodule.subset_span ⟨φ', hφ', he', g * g', by funext a; simp [mul_assoc]⟩
      | zero => exact (show (fun a => (0 : RamanujanSelberg.G k r → ℂ) (a * g)) = 0 from rfl) ▸ W.zero_mem
      | add a b _ _ ha hb => exact (show (fun y => (a + b) (y * g)) = (fun y => a (y * g)) + (fun y => b (y * g)) from rfl) ▸ W.add_mem ha hb
      | smul c a _ ha => exact (show (fun y => (c • a) (y * g)) = c • (fun y => a (y * g)) from rfl) ▸ W.smul_mem c ha
    · induction hφ using Submodule.span_induction with
      | mem ψ hψ =>
        obtain ⟨φ', hφ', he', g', rfl⟩ := hψ
        obtain ⟨b, c, -, hd, hb⟩ := h8 k r Z hr g'
        rw [hd φ' l]
        have h1' : (fun a' => φ' (a' * b)) ∈ V := (hPV.2 φ' hφ').1 b
        have h2' : IsHeckeEigenfunctionAt Sg x (fun a' => φ' (a' * b)) := hb Sg x φ' he'
        exact Submodule.subset_span ⟨_, (hPV.2 _ h1').2.1 l, h7 k r Z hr Sg x _ l (hVG h1') h2', c, rfl⟩
      | zero =>
        have := (h4 k r Z hr l 0 0 0 hL.1 hL.1).2
        rw [zero_smul, zero_smul] at this
        rw [this]; exact W.zero_mem
      | add a b ha hb iha ihb =>
        rw [(h4 k r Z hr l a b 1 (hVG (hWV ha)) (hVG (hWV hb))).1]; exact W.add_mem iha ihb
      | smul c a ha iha =>
        rw [(h4 k r Z hr l a a c (hVG (hWV ha)) (hVG (hWV ha))).2]; exact W.smul_mem c iha
    · have hφV := hWV hφ
      exact Submodule.subset_span ⟨_, (hPV.2 φ hφV).2.2 β hβ he, h6 k r Z hr Sg x φ β (hVG hφV) he hβ, 1,
        by funext a; simp⟩
  have hVW : V ≤ W := sInf_le hPW
  have hXv : ∀ v ∉ Sg, ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, x v m = ∑ i, t i ^ m := fun v hv => (hX.2 v hv).1
  refine ⟨inverseRootsAt x, V, inverseRootsAt_ne_zero x, fun v hv m => eq_sum_inverseRootsAt_inv_pow x v (hXv v hv) m, hPV.1, ?_, fun φ hφ => ⟨hVG hφ, (hPV.2 φ hφ).2.1,
    (hPV.2 φ hφ).2.2⟩, fun V' hV' hf hc => le_antisymm hV' (sInf_le ⟨hf, hc⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine (Submodule.ne_bot_iff _).2 ⟨_, Submodule.mem_map_of_mem hPV.1, fun h0 => hf0 ?_⟩
    funext a
    have := congrFun h0 (e a)
    simpa [LinearMap.funLeft_apply] using this
  · rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨?_, ?_, fun g => ?_⟩
    · exact h9 k r Z hr e φ hE (hVG hφ)
    · intro γ a
      exact h10 k r Z hr e φ hE (hVG hφ).2.1 γ a
    · refine ⟨fun a => φ (a * e.symm g), (hPV.2 φ hφ).1 _, ?_⟩
      funext a
      simp [LinearMap.funLeft_apply, SymplecticTransfer.rt, map_mul]
  · refine (Submodule.map_mono hVW).trans ?_
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨ψ, ⟨φ, hφ, he, g, rfl⟩, rfl⟩
    refine ⟨_, Submodule.mem_map_of_mem hφ, h11 k r Z hr e Sg x φ hE he, e g, ?_⟩
    funext a
    simp [LinearMap.funLeft_apply, SymplecticTransfer.rt, map_mul]

end ArtinGaloisProofs.EigenfunctionModule₂
