import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.LiftInfinitesimalCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AlmostSquareIntegrable
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.Capelli.AdjointVector
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Gln.Functoriality.SmallRank.RealGroups.Capelli.IntegrationByParts
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FixedVectorLift
open DworkFamily.St

theorem fix_open {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ)
    (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (w : RamanujanSelberg.Pl k) :
    IsOpen {x : GL (Fin N) (w.adicCompletion k) | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g} := by
  by_cases hw : w ∈ Sg
  · exact hA.2.2.1 w hw
  let H : Subgroup (GL (Fin N) (w.adicCompletion k)) :=
    { carrier := {x | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        show F (g * RamanujanSelberg.finitePlaceEmbedding w (a * b)) = F g
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        show F (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹) = F g
        rw [← ha (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] }
  have hle : RamanujanSelberg.KO w N ≤ H := fun x hx g => hA.2.1 w hw x hx g
  exact Subgroup.isOpen_mono hle (RamanujanSelberg.hkL k N w).2.1

theorem fin_vec {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) (hN : 0 < N)
    (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (hF : RamanujanSelberg.IsCuspForm F) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hP : ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness.PairsW F π)
    (w : RamanujanSelberg.Pl k) : ∃ y : (π.loc w).Y, y ≠ 0 ∧
      ∀ x : GL (Fin N) (w.adicCompletion k), (∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g) → (π.loc w).π x y = y := by
  obtain ⟨e, μ, D, hE, hPr, ψ0, hψ0, hne⟩ := hP
  have hCb : RamanujanSelberg.Cb (fun x => F (e.symm x)) := RamanujanSelberg.isoC RamanujanSelberg.isoB k N e _ hE (by simpa using hF)
  obtain ⟨B, hS, hB⟩ := RamanujanSelberg.spec2 k N _ π μ D hN hCb hPr
  have hsym : ∀ (g : RamanujanSelberg.GK k N) x, e.symm (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x) = e.symm g * RamanujanSelberg.finitePlaceEmbedding w x := fun g x => by
    rw [← (RamanujanSelberg.isoB k N e hE).2.1 w x, map_mul, e.symm_apply_apply]
  have hST : {x | SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x) (fun x => F (e.symm x)) = fun x => F (e.symm x)} =
      {x : GL (Fin N) (w.adicCompletion k) | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g} := by
    ext x
    constructor
    · intro h g
      have := congrFun h (e g)
      simp only [SymplecticTransfer.rt] at this
      rwa [hsym, e.symm_apply_apply] at this
    · intro h; funext g
      simp only [SymplecticTransfer.rt]
      rw [hsym]; exact h _
  have hop := fix_open Sg F hA w
  rw [← hST] at hop
  obtain ⟨y, hy0, hy⟩ := RamanujanSelberg.finV k N _ π B w hS ⟨ψ0, hψ0, by rw [hB ψ0 hψ0.1]; exact hne⟩ hop
  refine ⟨y, hy0, fun x hx => ?_⟩
  have hx' : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x) (fun x => F (e.symm x)) = fun x => F (e.symm x) := by
    have : x ∈ {x : GL (Fin N) (w.adicCompletion k) | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g} := hx
    rw [← hST] at this; exact this
  have h2 := hy (Fin 2) ![1, -1] ![x, 1] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, map_one]
    rw [hx']
    simp)
  rw [Fin.sum_univ_two] at h2
  simp at h2
  exact add_neg_eq_zero.1 h2

theorem inf_eq {k : Fld} [NumberField k] {N : ℕ} (F : RamanujanSelberg.G k N → ℂ) (hN : 0 < N) (hF : RamanujanSelberg.IsCuspForm F)
    (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (μ : MeasureTheory.Measure (AutomorphicRepresentationsGL.G1 k (Fin N)))
    (D : Set (AutomorphicRepresentationsGL.G1 k (Fin N))) (hE : RamanujanSelberg.IsAdelicModelComparison e) (hPr : RamanujanSelberg.PairsWithCuspidal (fun x => F (e.symm x)) π μ D)
    (ψ0 : RamanujanSelberg.GK k N → ℂ) (hψ0 : ψ0 ∈ π.fin) (hne : RamanujanSelberg.ipK μ D (fun x => F (e.symm x)) ψ0 ≠ 0)
    (τ : k →+* ℂ) (l : Multiset ℂ) (hl : RamanujanSelberg.HasInfinitesimalCharacter τ F l) : l = π.inf τ := by
  have hCb : RamanujanSelberg.Cb (fun x => F (e.symm x)) := RamanujanSelberg.isoC RamanujanSelberg.isoB k N e _ hE (by simpa using hF)
  obtain ⟨B, hS, hB⟩ := RamanujanSelberg.spec2 k N _ π μ D hN hCb hPr
  have hpair : ∃ ψ ∈ π.fin, B (fun x => F (e.symm x)) ψ ≠ 0 := ⟨ψ0, hψ0, by rw [hB ψ0 hψ0.1]; exact hne⟩
  have hA : RamanujanSelberg.HasInfCharProductModel τ (fun x => F (e.symm x)) l := by
    have := (RamanujanSelberg.infE RamanujanSelberg.isoB k N e (fun x => F (e.symm x)) τ l hE).1
    simp only [ContinuousMulEquiv.symm_apply_apply] at this
    exact this hl
  have hψA : RamanujanSelberg.HasInfCharProductModel τ ψ0 (π.inf τ) := RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT k N π ψ0 hψ0 τ
  have hjall := RamanujanSelberg.jAll k N π
  unfold RamanujanSelberg.HasInfCharProductModel at hA hψA
  split_ifs at hA hψA with h1 h2
  · exact RamanujanSelberg.pairedInfCharTransfer_holds RamanujanSelberg.capCalc RamanujanSelberg.weak RamanujanSelberg.smFam RamanujanSelberg.smT k N _ π B ℝ _ l (π.inf τ) hS hpair (hjall.1 _) hA
      (fun ψ' hψ' => by
        have := RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT k N π ψ' hψ' τ
        unfold RamanujanSelberg.HasInfCharProductModel at this; rw [dif_pos h1] at this; exact this)
  · exact RamanujanSelberg.pairedInfCharTransfer_holds RamanujanSelberg.capCalc RamanujanSelberg.weak RamanujanSelberg.smFam RamanujanSelberg.smT k N _ π B ℂ _ l (π.inf τ) hS hpair ((hjall.2 _).1) hA
      (fun ψ' hψ' => by
        have := RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT k N π ψ' hψ' τ
        unfold RamanujanSelberg.HasInfCharProductModel at this; rw [dif_neg h1, if_pos h2] at this; exact this)
  · exact RamanujanSelberg.pairedInfCharTransfer_holds RamanujanSelberg.capCalc RamanujanSelberg.weak RamanujanSelberg.smFam RamanujanSelberg.smT k N _ π B ℂ _ l (π.inf τ) hS hpair ((hjall.2 _).2) hA
      (fun ψ' hψ' => by
        have := RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT k N π ψ' hψ' τ
        unfold RamanujanSelberg.HasInfCharProductModel at this; rw [dif_neg h1, if_neg h2] at this; exact this)

theorem inf_vec {k : Fld} [NumberField k] {N : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N)
    (hE : RamanujanSelberg.IsAdelicModelComparison e) (ψ : RamanujanSelberg.GK k N → ℂ) (hψ : ψ ∈ π.fin) (τ : k →+* ℂ) :
    RamanujanSelberg.HasInfinitesimalCharacter τ (fun g => ψ (e g)) (π.inf τ) :=
  (RamanujanSelberg.infE RamanujanSelberg.isoB k N e ψ τ _ hE).2 (RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT k N π ψ hψ τ)

theorem card_inf {k : Fld} [NumberField k] {N : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (τ : k →+* ℂ) : (π.inf τ).card = N := by
  obtain ⟨ψ, hψ, -, -⟩ := RamanujanSelberg.upV k N π
  have h := RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT k N π ψ hψ τ
  unfold RamanujanSelberg.HasInfCharProductModel at h
  split_ifs at h
  · exact h.1
  · exact h.1
  · exact h.1

theorem sph_off {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) (hN : 0 < N)
    (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (hF : RamanujanSelberg.IsCuspForm F) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hP : ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness.PairsW F π) :
    ∀ w ∉ Sg, (π.loc w).Sph := by
  intro w hw
  obtain ⟨y, hy0, hy⟩ := fin_vec Sg F hN hA hF π hP w
  refine ⟨y, hy0, fun x hx => hy x fun g => hA.2.1 w hw x ?_ g⟩
  rw [(RamanujanSelberg.hkL k N w).1]; exact hx

theorem sat_vec {k : Fld} [NumberField k] {N : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N)
    (hE : RamanujanSelberg.IsAdelicModelComparison e) (ψ : RamanujanSelberg.GK k N → ℂ) (hψ : ψ ∈ π.fin)
    (hfix : ∀ v, (π.loc v).Sph → ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) ψ = ψ)
    (w : RamanujanSelberg.Pl k) (hw : (π.loc w).Sph) : RamanujanSelberg.Sat w (fun g => ψ (e g)) (RamanujanSelberg.satR π w) := by
  obtain ⟨α, hα⟩ := ((RamanujanSelberg.satakeLocalComponentProperties_holds k N π w).2.2.1).1 hw
  rw [(RamanujanSelberg.satakeLocalComponentProperties_holds k N π w).2.2.2 α hα]
  have hK : ∀ x ∈ RamanujanSelberg.KO w N, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x) ψ = ψ := fun x hx =>
    hfix w hw x (by rw [← (RamanujanSelberg.hkL k N w).1]; exact hx)
  have he : ∀ g x, e (g * RamanujanSelberg.finitePlaceEmbedding w x) = e g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x := fun g x => by
    rw [map_mul, ((RamanujanSelberg.isoB k N e hE).2.1 w x)]
  refine ⟨by simp [AutomorphicRepresentationsGL.ms], fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding w x)) = ψ (e g)
    rw [he]; exact congrFun (hK x hx) (e g)
  · have := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k N π w α hα ψ hψ (fun x hx => hfix w hw x hx) ϖ hϖ i hi (e g)
    unfold RamanujanSelberg.hecke
    simp only [he]
    exact this

theorem satForm {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) (hN : 0 < N)
    (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (hF : RamanujanSelberg.IsCuspForm F) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hP : ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness.PairsW F π) :
    ∃ (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N) (ψ : RamanujanSelberg.GK k N → ℂ) (_hC : RamanujanSelberg.IsCuspForm fun g => ψ (e g)), RamanujanSelberg.IsAdelicModelComparison e ∧
      ψ ∈ π.fin ∧ ψ ≠ 0 ∧ ∀ w ∉ Sg, RamanujanSelberg.Sat w (fun g => ψ (e g)) (RamanujanSelberg.satR π w) := by
  have hsph := sph_off Sg F hN hA hF π hP
  obtain ⟨e, μ, D, hE, hPr, -⟩ := hP
  obtain ⟨ψ, hψ, hψ0, hfix⟩ := RamanujanSelberg.upV k N π
  have hU : π.Unitary := by
    obtain ⟨-, -, -, s, hs, hc, -⟩ := hPr
    exact ⟨s, hs, hc⟩
  have hCb : RamanujanSelberg.Cb ψ := RamanujanSelberg.bdd k N π hN hU ψ hψ hψ0
  have hC : RamanujanSelberg.IsCuspForm fun g => ψ (e g) := RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom k N e ψ hE hCb
  exact ⟨e, ψ, hC, hE, hψ, hψ0, fun w hw => sat_vec π e hE ψ hψ hfix w (hsph w hw)⟩
end ArtinGaloisProofs.FixedVectorLift
