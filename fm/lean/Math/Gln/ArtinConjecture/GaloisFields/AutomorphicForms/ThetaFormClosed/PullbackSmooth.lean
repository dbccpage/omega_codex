import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormClosed.PullbackSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizTheta
open ArtinGalois.Z ArtinGaloisProofs.ThetaSmoothness

section ker
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 le_top

theorem comp_smooth (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) [Nonempty X.ι] (α : Frac X.ι) (hα : Good α) (A : X.H × X.H → X.ι → X.ι → X.ι → ℂ)
    (hA : ContDiffOn ℝ ∞ A (X.cone ×ˢ X.cone)) (hdom : ∀ q ∈ X.cone ×ˢ X.cone, fF X q ∈ Dom X.ι) :
    ContDiffOn ℝ ∞ (fun p => theta α (fF X p) (A p)) (X.cone ×ˢ X.cone) := by
  have h := (hD X.ι α hα).1
  exact h.comp (g := fun z : (X.ι → X.ι → ℂ) × (X.ι → X.ι → X.ι → ℂ) => theta α z.1 z.2)
    (f := fun p => (fF X p, A p)) ((contDiffOn_fF X).prodMk hA) fun p hp => ⟨hdom p hp, mem_univ _⟩

theorem pull_smooth (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (h1a : T1a) (hPS : PullbackHasSum)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (hα : ∀ b b', Good (als X P φ a a' b b')) :
    ContDiffOn ℝ ∞ (pull X h1a P φ a a' hα) (X.cone ×ˢ X.cone) := by
  have hdom : ∀ q ∈ X.cone ×ˢ X.cone, fF X q ∈ Dom X.ι := fun q hq =>
    (((hPS K N X).2 P φ a a' 0 0 hP hφ).2 q.1 hq.1 q.2 hq.2).1
  haveI := iota_ne X
  refine contDiffOn_of_contDiffOn_apply_finBasis fun f => ?_
  set A : X.H × X.H → X.ι → X.ι → X.ι → ℂ := fun p j =>
    X.formDerivative p.1 p.2 (Module.finBasis ℝ (X.H × X.H) (f (Fintype.equivFin X.ι j))) with hAdef
  have hA : ContDiffOn ℝ ∞ A (X.cone ×ˢ X.cone) := contDiffOn_pi.2 fun j => dform_smooth X _
  refine ContDiffOn.congr (f := fun p => fun b b' => sg X * theta (als X P φ a a' b b') (fF X p) (A p)) ?_
    fun p hp => pull_apply X h1a P φ a a' hα hp (hdom p hp) _
  exact contDiffOn_pi.2 fun b => contDiffOn_pi.2 fun b' =>
    contDiffOn_const.mul (comp_smooth X hD _ (hα b b') A hA hdom)

end ker
end ArtinGaloisProofs.OmegaLeibnizTheta
