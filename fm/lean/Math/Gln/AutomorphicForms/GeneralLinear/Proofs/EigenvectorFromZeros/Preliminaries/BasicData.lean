import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ModulusProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.EigenvectorBasicData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.TestVectorExistence
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem locallyCentreMirabolic_mono {S S' : Finset (Pl k)} (h : S ⊆ S') : CentreMirabolicLocus (m := m) S' ⊆ CentreMirabolicLocus S := fun _ hg => ⟨hg.1, fun u hu => hg.2 u (h hu)⟩

theorem main : AdelicBasicFactsHold → TranslateSumsKeepGrowth → TranslateSumOnSetLevel → St_decay → EigenvectorFromZeros.TranslateSumWeightVector → WhittakerSumExpansion → EigenvectorFromZeros.St_bas := by
  intro kit clo levS decay ws obj612 k _ _ _ _ J c S T u₀ δ ϖ₀ M a l Θ Θβ aw v u₁ ϖ α μ hJ hVc ha hu1 hvT hϖ hα0 hsμ hKH hmU
  obtain ⟨r, hmg, hsm⟩ := hVc.mg
  have cΘ : Continuous Θ := hmg.1
  have sS : S ⊆ insert u₁ S := Finset.subset_insert _ _
  have sT : insert u₁ T ⊆ insert u₁ S := Finset.insert_subset_insert _ hVc.sub
  have hMd : IsModulus₂ (↑(insert u₁ S) : Set (Pl k)) M := ⟨hVc.md.1, hVc.md.2.1, fun w hw => hVc.md.2.2 w fun e => hw (by exact_mod_cast sS (by exact_mod_cast e))⟩
  obtain ⟨M₃, hM₃, hdeep, hlev⟩ := levS k (J + 1 + 1) (insert u₁ S) M μ hMd fun y hy =>
    ⟨(ClosurePreservation.sup_inf hsμ hy).1, fun w hw => (ClosurePreservation.sup_inf hsμ hy).2.1 w fun e => hw (by exact_mod_cast sT e)⟩
  refine ⟨M₃, by rw [← Finset.coe_insert]; exact hM₃, fun M₂ hM₂' hle X hX => ?_⟩
  subst hX
  have hM₂ : IsModulus₂ (↑(insert u₁ S) : Set (Pl k)) M₂ := by rw [Finset.coe_insert]; exact hM₂'
  have C := clo k (J + 1) (insert u₁ S) (insert u₁ T) μ c Θ sT hsμ cΘ
  have hL : Lev Set.univ M₂ (act μ Θ) := fun y g hy => hlev Θ hVc.lev y g
    ⟨hy.1, hy.2.1, fun w => ⟨(hy.2.2 w).1, fun a b => ((hy.2.2 w).2 a b).trans (hle w)⟩⟩
  have hu0S : u₀ ∈ insert u₁ S := sS hVc.u0.1
  have hu0T : u₀ ∉ insert u₁ T := by
    rw [Finset.mem_insert, not_or]
    exact ⟨fun e => hu1 (e ▸ hVc.u0.1), hVc.u0.2.1⟩
  have htyp : ∀ u x g, InJ u₀ δ u x → act μ Θ (g * uh (finitePlaceEmbedding u₀ x)) = chi u₀ δ ϖ₀ u x * act μ Θ g := fun u x g hx =>
    C.2.2.2.2.2.2.2.1 (uh (finitePlaceEmbedding u₀ x)) (fun w hw => by
      rw [localComponent_adelicBlockEmbed₂, ((kit.cmp k (J + 1)).jF u₀ x).2.2 w (fun e => hu0T (e ▸ hw)), map_one]) _ (fun g => hVc.typ u x g hx) g
  have hBas : (⟨v, ϖ, insert u₁ S, M₂, α, act μ Θ⟩ : EigenvectorFromZeros.Dat k (J + 1)).Bas :=
    ⟨hϖ, sS (hVc.sub hvT), hα0, hM₂, fun u hu => (hle u).trans_lt (hdeep u hu), ⟨r, (C.1 r hmg hsm).1⟩, C.2.1 hVc.inv, C.2.2.1 hVc.cen, hL, hKH⟩
  have hDec := decay k (J + 1) (insert u₁ S) u₀ u₁ δ ϖ₀ M₂ (act μ Θ) (by omega)
    ⟨hM₂, ⟨r, C.1 r hmg hsm⟩, C.2.1 hVc.inv, hL, ⟨hu0S, hVc.u0.2.2.1, hVc.u0.2.2.2⟩, htyp, Finset.mem_insert_self _ _, hmU⟩
  have h1 : IsSupportedOnEmbeddedSubgroup T (Finsupp.single (1 : G k (J + 1 + 1)) (1 : ℂ)) := fun y hy => by
    have := Finsupp.support_single_subset hy
    exact ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simpa using this⟩
  obtain ⟨aw', hWs⟩ := ws k J c S T u₀ δ ϖ₀ M a l Θ Θβ aw _ hVc h1 ha
  have e1 : act (Finsupp.single (1 : G k (J + 1 + 1)) (1 : ℂ)) Θ = Θ := by funext g; rw [act_single, mul_one, one_mul]
  rw [e1] at hWs
  have hV : VanishesForLargeDet (insert u₁ S) Θ := fun g hg => (obj612 k J c S a l Θ Θβ aw' hWs).2 g (locallyCentreMirabolic_mono sS hg)
  refine ⟨hBas, hDec, C.2.2.2.2.2.2.1 hV, ⟨hu0S, fun e => hVc.u0.2.1 (e ▸ hvT), hVc.u0.2.2.1, hVc.u0.2.2.2, htyp⟩,
    fun u hu => C.2.2.2.1 u (fun e => hu (sT e)) _ (hVc.sat u fun e => hu (sS e)).1,
    C.2.2.2.2.2.1 fun p hp hpm g hg => hVc.z00 p hp hpm g (locallyCentreMirabolic_mono sS hg)⟩

end GeneralLinearForms.Proofs₂.EigenvectorBasicData
