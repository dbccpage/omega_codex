import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.ClosedFiniteExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Main

namespace AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms

noncomputable section

open Polynomial

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

theorem axLemmaMinpolyRoots_holds : axLemmaMinpolyRoots p := by
  classical
  intro F0 hF0 F hFd y ε hy hz
  have hFc : IsClosed (F : Set ℂ_[p]) := isClosed_finite_intermediateField p F0 hF0 F
  let : NontriviallyNormedField F := subfieldNontriviallyNormedField₃ p F
  have : CompleteSpace F := hFc.completeSpace_coe
  have : IsUltrametricDist F := IsUltrametricDist.subtype _
  have : CharZero F := (algebraMap F ℂ_[p]).charZero
  set f := minpoly F y with hf
  let E : IntermediateField F ℂ_[p] := IntermediateField.adjoin F (f.rootSet ℂ_[p])
  have : IsSplittingField F E f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits (f.map (algebraMap F ℂ_[p])))
  have : FiniteDimensional F E := IsSplittingField.finiteDimensional E f
  have : Normal F E := Normal.of_isSplittingField f
  have hyE : y ∈ E := IntermediateField.subset_adjoin F _ (by
    rw [mem_rootSet']; exact ⟨Polynomial.map_ne_zero (minpoly.ne_zero hy), minpoly.aeval F y⟩)
  let y' : E := ⟨y, hyE⟩
  have hE : ∀ k : F, ‖E.val.toRingHom (algebraMap F E k)‖ = ‖k‖ := fun k => by
    show ‖E.val (algebraMap F E k)‖ = ‖k‖
    rw [E.val.commutes]; rfl
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have hsn : ∀ z : E, spectralNorm F E z = ‖(z : ℂ_[p])‖ := fun z =>
    spectralNorm_eq_norm_map_of_complete p E.val.toRingHom hE z
  have hpF : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← norm_prime_padicComplex₉ p]; rfl
  have h0 : aeval y' f = 0 := by
    have h := aeval_algHom_apply E.val y' f
    have h' : E.val (aeval y' f) = E.val 0 := by
      rw [← h, map_zero]; exact minpoly.aeval F y
    exact Subtype.val_injective h'
  have hσ : ∀ σ : E ≃ₐ[F] E, spectralNorm F E (σ y' - y') ≤ ε := by
    intro σ
    rw [hsn]
    have hroot : aeval ((σ y' : E) : ℂ_[p]) f = 0 := by
      have h1 : aeval (E.val (σ y')) f = E.val (aeval (σ y') f) := aeval_algHom_apply _ _ _
      have h2 : aeval (σ y') f = σ (aeval y' f) := aeval_algHom_apply σ.toAlgHom _ _
      rw [h2, h0, map_zero, map_zero] at h1
      exact h1
    have := hz _ hroot
    simpa using this
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axLemmaFiniteNormal_thm F E p hp.out hpF y' ε hσ
  refine ⟨c, c.2, ?_⟩
  rw [hsn] at hc
  simpa using hc

end

end AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms
