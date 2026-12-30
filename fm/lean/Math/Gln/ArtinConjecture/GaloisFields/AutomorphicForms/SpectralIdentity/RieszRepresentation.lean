import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.ProductOfWitnesses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.L9

section loc
variable {k : Fld} [NumberField k] [IsCMField k]

theorem q_nonneg (w : RamanujanSelberg.Pl k) : 0 ≤ RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  positivity

theorem T_nonneg (Tw : Tower2 k) (e : ℕ) : 0 ≤ Tw.T e := by
  unfold Tower.T
  exact Finset.prod_nonneg fun w _ => pow_nonneg (q_nonneg w) _

theorem X_nonneg (Tw : Tower2 k) (e : ℕ) : 0 ≤ Tw.X e := by
  unfold Tower.X
  exact pow_nonneg (T_nonneg Tw e) _

theorem t3 (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (Sg : Finset (places k).V)
    (Wb Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ)
    (hW : CarriesBesselWhittakerWitnesses g Φs Φi τ Sg Wb) (hM : InMod g Sg τ Wf) (v : (places k).V) (hv : v ∈ Sg) :
    locInt g v Φs Φi Wf = localKirillovProductSameMeasure g v Wb Wf := by
  by_cases h : (places k).split v
  · obtain ⟨φ, σ₁, σ₂, hMF, hLoc, hD, hB⟩ := (hW.2 v hv).1 h
    obtain ⟨m1, m2⟩ := (hM.2 v hv).1 h φ σ₁ σ₂ hMF hLoc hD
    unfold locInt localKirillovProductSameMeasure
    rw [dif_pos h, dif_pos h]
    exact (hB.2.2 _ m1 _ m2).symm
  · obtain ⟨φ, σ, hMF, hLoc, hB⟩ := (hW.2 v hv).2 h
    have m1 := (hM.2 v hv).2 h φ σ hMF hLoc
    unfold locInt localKirillovProductSameMeasure
    rw [dif_neg h, dif_neg h]
    exact (hB.2 _ m1).symm

theorem riesz_core (g : GlobalChoices k) {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (E₀ : Finset (places k).V)
    (hv : (g.Z (2 * n + 1)).μ ((g.Z (2 * n + 1)).D ∩ determinantSlab₂) < ⊤) (ψ φb : RamanujanSelberg.G k (2 * n + 1) → ℂ) (l : ℂ)
    (hψ : IsVectorOfMember τ ψ) (hψG : IsKFiniteUnramifiedOff E₀ ψ) (hb : IsVectorOfMember τ φb) (hbG : IsKFiniteUnramifiedOff E₀ φb)
    (hclos : ∀ (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (a : ℂ), IsVectorOfMember τ φ → IsVectorOfMember τ φ' → IsVectorOfMember τ (φ - a • φ'))
    (hpos : ∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0)
    (P : (RamanujanSelberg.G k (2 * n + 1) → ℂ) → Prop)
    (hdec : ∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff E₀ φ → ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ),
      φ = ∑ j, φs j ∧ ∀ j, IsVectorOfMember τ (φs j) ∧ P (φs j))
    (hP : ∀ φ, IsVectorOfMember τ φ → P φ → peterssonProduct g ψ φ = l * peterssonProduct g φb φ) : ψ = l • φb := by
  set x := ψ - l • φb with hx
  have hxS : IsVectorOfMember τ x := hclos ψ φb l hψ hb
  have hxG : IsKFiniteUnramifiedOff E₀ x := goodE_sub E₀ ψ φb l hψG hbG
  obtain ⟨m, φs, hxe, hj⟩ := hdec x hxS hxG
  have h0 : peterssonProduct g x x = 0 := by
    conv_lhs => rw [show (x : RamanujanSelberg.G k (2 * n + 1) → ℂ) = x from rfl]
    have e : peterssonProduct g x x = peterssonProduct g x (∑ j, φs j) := by rw [← hxe]
    rw [e, petersson_sum_right₂ g x φs hv (boundedContinuous_of_mem_memberSpace hxS) (fun j => boundedContinuous_of_mem_memberSpace (hj j).1)]
    apply Finset.sum_eq_zero
    intro j _
    rw [hx, petersson_sub_smul_left g ψ φb (φs j) l hv (boundedContinuous_of_mem_memberSpace hψ) (boundedContinuous_of_mem_memberSpace hb) (boundedContinuous_of_mem_memberSpace (hj j).1), hP _ (hj j).1 (hj j).2, sub_self]
  have := hpos x hxS h0
  rw [hx] at this
  exact sub_eq_zero.1 this
end loc
end ArtinGaloisProofs.MeanTestSpectralIdentity
