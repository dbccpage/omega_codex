import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.DualGlobalRoots
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DualEulerProductMatch
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem matchD_holds (hA4 : ArtinGalois.PW.A4true) (hPl : ArtinGalois.PW.PlAx) : ArtinGalois.AutomorphicHeckeAnalysis.Tf.MatchD := by
  intro hP
  unfold ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hN hr i τ a ε r f g η hDat Φ φ' hΦ hDual u hu
  obtain ⟨hL, hm, hg, hae, φ, ψ, ψ', hφ, hψ, hd, hT⟩ := hDat
  have hM : ArtinGalois.PW.MemShape := hP.2.2.2.2.2.2.2.2.2.1
  have ht := ArtinGaloisProofs.TensorFunctionalEquation.mem_floor Tw i τ
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  have hπ : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  have hops := ArtinGalois.EN.nOpsEx_holds hP.1.llc a ε r hL k k
  obtain ⟨χ, hχ⟩ := (hops.1 φ φ).2.1
  have hs : 1 < (1 / 2 + u).re := by simp; linarith
  have hu' : 1 / 2 < (conj u).re := by simpa using hu
  have hdat := ((hP.2.2.1 k k' L K hS T gc hk).2 π).2.2.2
  rw [partialL_star_eq_conj T Tw n gc i τ π hdat u, ArtinGaloisProofs.TensorFunctionalEquation.partialL_eq_exp_tsum_logEulerProductTerm hM hk T Tw n gc hN i τ π (conj u), ← Complex.exp_conj,
    Complex.conj_tsum]
  have hloc : ∀ w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, ∃ L : ℂ,
      HasSum (fun j => conj (ArtinGaloisProofs.TensorFunctionalEquation.LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + conj u) (w, j))) L ∧
        Complex.exp L = ((φ'.fin w.1).WeilDeligneLFactorInv (Φ w.1) (1 / 2 + u))⁻¹ := by
    intro w
    have ht1 : ∀ α ∈ τ.1 w, ‖α‖ = 1 := by
      have h1 := (hM k Tw n i.1 hk hN τ.1 ht w.1 w.2).1
      have hsat : satAt Tw τ.1 w.1 = τ.1 w := by unfold satAt; rw [dif_pos w.2]
      rwa [hsat] at h1
    exact loc_dual hP hL f g π.out.1 hf hg hπ hae φ χ ψ ψ' η φ' hφ hχ hψ hd hT hDual w.1 (τ.1 w) (hm.2.2.1 w) ht1
      (Φ w.1) (hΦ w.1) (1 / 2 + u) (1 / 2 + conj u) hs (by rw [map_add, map_div₀, map_one, map_ofNat])
  choose Lw hL1 hL2 using hloc
  have hsum := (ArtinGaloisProofs.TensorFunctionalEquation.summable_logEulerProductTerm hP hA4 hPl hk T Tw n gc hN i τ π (conj u) hu')
  have hsum' : Summable (fun q => conj (ArtinGaloisProofs.TensorFunctionalEquation.LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + conj u) q)) :=
    Complex.summable_conj.2 hsum
  have hF : HasSum Lw (∑' q, conj (ArtinGaloisProofs.TensorFunctionalEquation.LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + conj u) q)) :=
    hsum'.hasSum.prod_fiberwise hL1
  have hP' : HasProd (fun w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} => ((φ'.fin w.1).WeilDeligneLFactorInv (Φ w.1) (1 / 2 + u))⁻¹)
      (Complex.exp (∑' q, conj (ArtinGaloisProofs.TensorFunctionalEquation.LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + conj u) q))) := by
    have := hF.cexp
    have e : (Complex.exp ∘ Lw) = fun w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} => ((φ'.fin w.1).WeilDeligneLFactorInv (Φ w.1) (1 / 2 + u))⁻¹ :=
      funext fun w => hL2 w
    rwa [e] at this
  have hgn := (conj_data hP hL π.out.1 g hπ hg hae).1
  have hrank : ψ.n < φ.n := by
    have h1 : ψ.n = π.out.1.n := ((id hψ).1).symm.trans hgn
    have h2 : φ.n = Tw.N := ((id hφ).1).symm.trans hm.1.1
    rw [h1, h2]; exact hr
  have hsupp : Function.mulSupport (fun v : RamanujanSelberg.Pl k => ((φ'.fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) ⊆ {v | v ∉ Tw.S} := by
    intro v hv hvS
    apply hv
    show ((φ'.fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹ = 1
    rw [dualLFactorInv_S hP Tw i.1 τ.1 f hm hL φ χ ψ ψ' η φ' hφ hχ hd hT hDual hrank v hvS (Φ v) (hΦ v), inv_one]
  exact (hasProd_subtype_iff_of_mulSupport_subset hsupp).1 hP'

end ArtinGaloisProofs.DualEulerProductMatch

theorem ArtinGalois.AutomorphicHeckeAnalysis.Tf.xMatchD2_holds : ArtinGalois.AutomorphicHeckeAnalysis.Tf.XMatchD2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Tf.XMatchD2
  intro hA4 hPl _ _ _
  exact ArtinGaloisProofs.DualEulerProductMatch.matchD_holds hA4 hPl
