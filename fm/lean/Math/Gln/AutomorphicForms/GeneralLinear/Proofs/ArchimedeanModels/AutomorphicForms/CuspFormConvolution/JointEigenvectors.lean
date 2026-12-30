import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.AutomorphicForms.CuspFormConvolution.InnerProduct

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem main : ConverseTheoremPreliminaries.St_hs → ConverseTheoremPreliminaries.JointEigenvectorsSpan → ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.ClassInnerProductProperties → KernelOperatorPreservesInvariantSpace → BumpOperatorLinear → BumpOperatorsCommute → BumpProductSymmetricOperator → GodementBoundForBumps → NormalisedApproximateUnits → BumpOperatorsJointEigenvector := by
  intro hhs hje hslz hipT hU hN hC _ hG hapx k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hcs hne
  have : IsFiniteMeasure (mu0 k f.n) := (hslz k f.n f.pos).1
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨β, hβ, hb1, hb2⟩ := hapx k 𝕜 μ ι A f M 𝒰 hμ hcs v hv (‖v‖ / 3) (by positivity)
  choose B hB using fun i => exB (μ := μ) (A := A) hU hN hμ hcs i (β i) (hβ i)
  have hcm : ∀ i j, Commute (B i) (B j) := fun i j => by
    by_cases h : i = j
    · subst h; exact Commute.refl _
    · refine LinearMap.ext fun φ => Subtype.ext (DFunLike.coe_injective ?_)
      simp only [Module.End.mul_apply, hB]
      exact hC k 𝕜 μ ι A f.n M 0 i j (β i) (β j) hμ h (hβ i) (hβ j) φ.1
  have hP : ∀ (l : List ι) (φ : 𝒰), ⇑(((l.map B).prod) φ).1 =
      l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) φ.1 := fun l => by
    induction l with
    | nil => intro φ; simp
    | cons i l ih => intro φ; rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hB, ih]; rfl
  set P : Module.End ℂ 𝒰 := ((Finset.univ : Finset ι).toList.map B).prod with hPd
  have hP' : ∀ φ : 𝒰, ⇑(P φ).1 = archKernelOperatorProd μ A β φ.1 := fun φ => hP _ φ
  obtain ⟨C, hC0⟩ := hG k 𝕜 μ ι A f M 𝒰 hμ hcs β hβ
  have hsB : ∀ i (φ ψ : 𝒰), bf 𝒰 (B i φ) ψ = bf 𝒰 φ (B i ψ) := fun i φ ψ => integral_convolution_mul_conj_symm hU hμ hcs i (β i) (hβ i) (B i) (hB i) φ ψ
  have H := hhs (G k f.n) (mu0 k f.n) 𝒰 P C hcs.1
    (fun φ => by
      have h1 : ∀ g, ‖(P φ).1 g‖ ≤ C * ∫ y, ‖φ.1 y‖ ∂mu0 k f.n := fun g => by rw [hP']; exact hC0 φ.1 φ.2 g
      exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (h1 1))).2 h1)
    (GeneralLinearForms.Proofs₂.AdmissibilityEigenspaces.sym_prod (fun φ ψ : 𝒰 => ∫ x, φ.1 x * conj (ψ.1 x) ∂mu0 k f.n) B hsB hcm _)
  have hTT : P (P ⟨v, hv⟩) ≠ 0 := fun h0 => by
    have h1 : ‖(P ⟨v, hv⟩).1 - v‖ ≤ ‖v‖ / 3 := (BoundedContinuousFunction.norm_le (by positivity)).2 fun g => by
      rw [BoundedContinuousFunction.sub_apply, hP']; exact hb2 g
    have h2 : ‖(P (P ⟨v, hv⟩ - ⟨v, hv⟩)).1‖ ≤ ‖(P ⟨v, hv⟩).1 - v‖ := (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun g => by
      rw [hP']; exact hb1 _ g
    rw [map_sub, h0, zero_sub] at h2
    have h3 : ‖(-(P ⟨v, hv⟩) : 𝒰).1‖ = ‖(P ⟨v, hv⟩).1‖ := norm_neg _
    rw [h3] at h2
    have h4 : ‖v‖ ≤ ‖(P ⟨v, hv⟩).1 - v‖ + ‖(P ⟨v, hv⟩).1‖ := by
      have := norm_sub_le ((P ⟨v, hv⟩).1) ((P ⟨v, hv⟩).1 - v)
      rw [sub_sub_cancel] at this
      linarith
    linarith
  obtain ⟨c, hc0, ⟨φ, hφ0, hφ⟩, d, hd, hw⟩ := pure hje (bf 𝒰)
    (fun x hx => by
      rcases (hcs.2 x.1 x.2).1 with h | h
      · exact Subtype.ext h
      · exact absurd hx (hipT k f x.1 x.1 h h).2.2)
    (Finset.univ : Finset ι).toList (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) B hcm hsB P hPd H.1 H.2 ⟨v, hv⟩ hTT
  refine ⟨β, c, fun i => ⟨hβ i, hc0 i⟩, ⟨φ.1, φ.2, fun h => hφ0 (Subtype.ext h), fun i => ?_⟩, ?_⟩
  · rw [← hB, hφ i]; rfl
  · have := H.1 d hd
    refine Submodule.finiteDimensional_of_le (S₂ := (Module.End.eigenspace P d).map 𝒰.subtype) (Submodule.span_le.2 fun w hw' => ?_)
    refine ⟨⟨w, hw'.1⟩, hw _ fun i => Subtype.ext (DFunLike.coe_injective ?_), rfl⟩
    rw [hB]; exact hw'.2 i

end GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors
