import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.PeriodImpliesMember
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.DecompositionUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.Equivalence
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem inv_holds : ArtinGaloisProofs.ThetaSpectralExpansion.Inv := by
  intro k _ _ g N x
  have hc := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).1
  ext i j
  simp only [GlobalChoices.bar, Matrix.GeneralLinearGroup.map_apply]
  exact hc _

theorem sat_smul {k : Type} [Field k] [NumberField k] {N : ℕ} (v : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k N → ℂ) (a : Multiset ℂ)
    (c : ℂ) (h : RamanujanSelberg.Sat v φ a) : RamanujanSelberg.Sat v (fun y => c * φ y) a := by
  refine ⟨h.1, fun x hx y => by simp only [h.2.1 x hx y], fun ϖ hϖ i hi y => ?_⟩
  have e := h.2.2 ϖ hϖ i hi y
  rw [ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_eq] at e ⊢
  rw [← Finset.mul_sum, e]
  ring

theorem theta_cen (hI : ArtinGaloisProofs.ThetaSpectralExpansion.Inv) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}
    (Φ : RamanujanSelberg.G k N → ℂ) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ)
    (hΦ : ∀ s z, g.InAdelicSymmetricSpace s → Φ (g.act s (RamanujanSelberg.blockScalarDiagonal N z)) = ω z * Φ s) (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) :
    g.θ Φ (RamanujanSelberg.blockScalarDiagonal N z * x) = ω z * g.θ Φ x := by
  unfold GlobalChoices.θ
  rw [← tsum_mul_left]
  congr 1
  funext s
  have hs := ArtinGaloisProofs.ThetaSpectralExpansion.act_mem_symmetricSpace₃ hI g s.out.1.1 x s.out.2
  rw [← hΦ _ z hs, ArtinGaloisProofs.ThetaSpectralExpansion.act_act, ArtinGaloisProofs.SpectralFamilyMembership.adelicScalar_comm_satake]

theorem cen_of (hI : ArtinGaloisProofs.ThetaSpectralExpansion.Inv) : ArtinGalois.SliceCentralCharacter.SysCen → Cen := by
  intro hSC hIn hTr hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₁, hκ₁⟩ := hSC k k' L K hS T gc hB g n O hn
  refine ⟨κ₁, fun κ hκ Tw hN S t ht i J φ a hE j hj t₀ ht₀ hi f₀ hf₀ => ?_⟩
  obtain ⟨⟨ω, hωf, hωΦ⟩, -⟩ := hκ₁ κ hκ Tw hN S i
  have ht₀i : t₀ ∈ i.2.1 := by rw [hi]; exact ⟨ht₀, ArtinGaloisProofs.FamilyCount.sameFam_refl hTr ht₀⟩
  refine ⟨ω, hωf t₀ ht₀i f₀ hf₀, ?_⟩
  have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  have hθ : ∀ z y, g.θ (S.Φ i 0) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * y) = ω z * g.θ (S.Φ i 0) y :=
    theta_cen hI g _ ω (fun s z hs => hωΦ 0 s z h0 hs)
  intro z y
  show φ j (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * y) = ω z * φ j y
  have hs : ∀ x, ∑ j', φ j' (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * x) = ∑ j', ω z * φ j' x := by
    intro x
    rw [← Finset.mul_sum, ← hE.1, ← hE.1]
    show g.θ (S.Φ i 0) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * x * t⁻¹) = ω z * g.θ (S.Φ i 0) (x * t⁻¹)
    rw [mul_assoc, hθ]
  have := ArtinGaloisProofs.SpectralFamilyMembership.eig_uniq Tw.S (fun j' x => ω z * φ j' x) (fun j' x => φ j' (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * x)) a
    (fun j' w hw => sat_smul w (φ j') (a j' w) (ω z) (hE.2.2.1 j' w hw))
    (fun j' w hw => ArtinGaloisProofs.SpectralFamilyMembership.sat_transl w (φ j') (a j' w) _ (hE.2.2.1 j' w hw)) hE.2.2.2 hs j
  exact congrFun this y
end ArtinGaloisProofs.ThetaCentralCharacter
