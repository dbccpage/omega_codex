import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormClosed.FormOnPairs
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Filter Topology Set
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizTheta
open ArtinGalois.Z ArtinGaloisProofs.ThetaSmoothness

section ker
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem iota_ne : Nonempty X.ι := by
  obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h0 : Nonempty (Fin N) := ⟨⟨0, X.pos⟩⟩
  by_cases h : τ ∈ X.Φ
  · exact ⟨(⟨τ, h⟩, Classical.arbitrary _, Classical.arbitrary _)⟩
  · have hcc : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp τ) = τ := by ext; simp
    have h' : (starRingEnd ℂ).comp τ ∈ X.Φ := by
      by_contra hc
      have := (X.typ ((starRingEnd ℂ).comp τ)).not.1 hc
      rw [hcc] at this
      exact h (not_not.1 this)
    exact ⟨(⟨_, h'⟩, Classical.arbitrary _, Classical.arbitrary _)⟩

def als (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (a a' : FiniteAdelicGeneralLinear₂ K N) : X.δ → X.δ → Frac X.ι := fun b b' => X.frac P φ a a' (Pi.single b 1) (Pi.single b' 1)

def sg : ℂ := (-1) ^ (X.Φ.card * (N * (N - 1) / 2))

def pull (h1a : T1a) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (hα : ∀ b b', Good (als X P φ a a' b b')) (q : X.H × X.H) :
    (X.H × X.H) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] (X.δ → X.δ → ℂ) :=
  haveI := iota_ne X
  (ThetaAlternatingForm h1a (als X P φ a a') hα (sg X) (Fintype.equivFin X.ι) (fF X q)).compContinuousLinearMap (fderiv ℝ (fF X) q)

theorem pull_apply (h1a : T1a) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a a' : FiniteAdelicGeneralLinear₂ K N) (hα : ∀ b b', Good (als X P φ a a' b b')) {q : X.H × X.H}
    (hq : q ∈ X.cone ×ˢ X.cone) (hd : fF X q ∈ Dom X.ι) (W : Fin (Fintype.card X.ι) → X.H × X.H) :
    pull X h1a P φ a a' hα q W = fun b b' => sg X * theta (als X P φ a a' b b') (fF X q)
      (fun j => X.formDerivative q.1 q.2 (W (Fintype.equivFin X.ι j))) := by
  haveI := iota_ne X
  simp only [pull, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [Th_apply h1a _ hα _ _ hd]
  funext b b'
  congr 2
  funext j
  exact fderiv_fF_eq_dform X hq _

theorem pull_hasSum (h1a : T1a) (hPS : PullbackHasSum) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (hP : X.IsPol P) (φ : Setup.Test (K := K) (N := N)) (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N)
    (hα : ∀ b b', Good (als X P φ a a' b b')) {q : X.H × X.H} (hq : q ∈ X.cone ×ˢ X.cone) (W : X.ι → X.H × X.H) :
    HasSum (fun l : GL (Fin N) K => (φ (a⁻¹ * iK K N l * a').val *
        cexp (-∑ σ : X.Φ, (X.u q.1 q.2 l σ * l.val.map σ.1).trace) *
        (Matrix.of fun i j : X.ι => X.du q.1 q.2 l (W i) j.1 j.2.1 j.2.2).det) • fun b b' => X.Q q.1 q.2 l b b')
      (pull X h1a P φ a a' hα q fun i => W ((Fintype.equivFin X.ι).symm i)) := by
  have hS := fun b b' => ((hPS K N X).2 P φ a a' (Pi.single b 1) (Pi.single b' 1) hP hφ).2 q.1 hq.1 q.2 hq.2
  have hd : fF X q ∈ Dom X.ι := (((hPS K N X).2 P φ a a' 0 0 hP hφ).2 q.1 hq.1 q.2 hq.2).1
  rw [pull_apply X h1a P φ a a' hα hq hd]
  refine Pi.hasSum.2 fun b => Pi.hasSum.2 fun b' => ?_
  have h := (hS b b').2 W
  simp only [Equiv.symm_apply_apply]
  convert h using 1
  · funext l
    simp [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply]
  · rfl

end ker
end ArtinGaloisProofs.OmegaLeibnizTheta
