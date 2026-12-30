import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalInvarianceHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalPeriodInvariance
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem whittakerModel_right_translate_mem {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
    {N : ℕ} (σ : LocalCorrespondence.Irr Q.x N) (ψ : AddChar Q.x.K Circle) (a : Q.x.G N) (W : Q.x.G N → ℂ) (hW : W ∈ σ.Wh ψ) :
    Q.tr a W ∈ σ.Wh ψ := by
  obtain ⟨Λ, x, hΛ, rfl⟩ := hW
  refine ⟨Λ, σ.π a x, hΛ, ?_⟩
  funext y
  simp only [QL.tr, map_mul, Module.End.mul_apply]

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem inert_conj (v : (places k).V) (h : ¬ (places k).split v) : conjOf v.1 = v.1 := by
  simpa [places] using h

theorem w_ne_of_ne (g : GlobalChoices k) (v v' : (places k).V) (h : ¬ (places k).split v) (hne : v' ≠ v) :
    v'.1 ≠ (g.Qi v h).w := by
  rw [(g.hi v h).1]; exact fun e => hne (Subtype.ext e)

theorem conj_ne_of_ne (g : GlobalChoices k) (v v' : (places k).V) (h : ¬ (places k).split v) (hne : v' ≠ v) :
    conjOf v'.1 ≠ (g.Qi v h).w := by
  rw [(g.hi v h).1]; intro e
  apply hne; apply Subtype.ext
  rw [← ArtinGaloisProofs.g1true.conjOf_conjOf v'.1, e, inert_conj v h]

end

section
variable {k : Fld} [NumberField k] [IsCMField k]

theorem conjugateWhittakerFunction_update_of_ne (g : GlobalChoices k) {N : ℕ} (v : (places k).V) (h : ¬ (places k).split v)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) (W' : (g.Qi v h).x.G N → ℂ)
    (v' : (places k).V) (hs : (places k).split v') (hne : v' ≠ v) :
    ConjugateWhittakerFunction (g.Qs v' hs).w (Function.update Wf (g.Qi v h).w W') = ConjugateWhittakerFunction (g.Qs v' hs).w Wf := by
  have h1 : conjOf (g.Qs v' hs).w ≠ (g.Qi v h).w := by
    rw [(g.hs v' hs).1]; exact conj_ne_of_ne g v v' h hne
  funext y
  simp only [ConjugateWhittakerFunction, Function.update_of_ne h1]

theorem localPeriod_update_of_ne (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (h : ¬ (places k).split v)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (W' : (g.Qi v h).x.G (2 * n + 1) → ℂ)
    (v' : (places k).V) (hne : v' ≠ v) :
    locPer g v' (Function.update Wf (g.Qi v h).w W') = locPer g v' Wf := by
  unfold locPer
  split_ifs with hs
  · rw [conjugateWhittakerFunction_update_of_ne g v h Wf W' v' hs hne,
      Function.update_of_ne (by rw [(g.hs v' hs).1]; exact w_ne_of_ne g v v' h hne)]
  · rw [Function.update_of_ne (by rw [(g.hi v' hs).1]; exact w_ne_of_ne g v v' h hne)]

theorem localPeriod_update_self (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (h : ¬ (places k).split v)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (W' : (g.Qi v h).x.G (2 * n + 1) → ℂ) :
    locPer g v (Function.update Wf (g.Qi v h).w W') = (g.Qi v h).per W' := by
  unfold locPer
  rw [dif_neg h, Function.update_self]

theorem inModel_update (g : GlobalChoices k) {n : ℕ} {Tw : Tower2 k} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i)
    (E : Finset (places k).V) (v : (places k).V) (h : ¬ (places k).split v) (hv : v ∈ E)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (W' : (g.Qi v h).x.G (2 * n + 1) → ℂ)
    (hW : ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → W' ∈ σ.Wh (g.Qi v h).Dx.ψ)
    (hI : InMod g E τ Wf) : InMod g E τ (Function.update Wf (g.Qi v h).w W') := by
  obtain ⟨hSph, hloc⟩ := hI
  refine ⟨fun w' hw' => ?_, fun v' hv' => ⟨fun hs φ σ₁ σ₂ hm hl hd => ?_, fun hi φ σ hm hl => ?_⟩⟩
  · have hne : w' ≠ (g.Qi v h).w := by rw [(g.hi v h).1]; exact (hw' v hv).1
    simp only [Function.update_of_ne hne]
    exact hSph w' hw'
  · have hne : v' ≠ v := by rintro rfl; exact h hs
    rw [Function.update_of_ne (by rw [(g.hs v' hs).1]; exact w_ne_of_ne g v v' h hne),
      conjugateWhittakerFunction_update_of_ne g v h Wf W' v' hs hne]
    exact (hloc v' hv').1 hs φ σ₁ σ₂ hm hl hd
  · by_cases hvv : v' = v
    · subst hvv
      obtain rfl : hi = h := rfl
      rw [Function.update_self]
      exact hW φ σ hm hl
    · rw [Function.update_of_ne (by rw [(g.hi v' hi).1]; exact w_ne_of_ne g v v' h hvv)]
      exact (hloc v' hv').2 hi φ σ hm hl

end
end ArtinGaloisProofs.LocalPeriodInvariance
