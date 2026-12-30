import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.ExponentialSum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGaloisProofs.g1true

theorem match_holds (hA4 : ArtinGalois.PW.A4true) (hPl : ArtinGalois.PW.PlAx) : ArtinGalois.AutomorphicHeckeAnalysis.Tf.Match := by
  intro hP
  unfold ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hN hr i τ
  obtain ⟨a, ε, r, f, φf, φπ, ψg, η, hL, hm, hφf, hφπ, hψg, hd, hT, hDat, hnt⟩ :=
    data_ex hP T hk Tw n π hN hr i τ
  refine ⟨a, ε, r, f, conjForm π.out.1, η, hDat, hnt, fun Φ hΦ u hu => ?_⟩
  have hM : ArtinGalois.PW.MemShape := hP.2.2.2.2.2.2.2.2.2.1
  have ht := mem_floor Tw i τ
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  have hπ : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  have hs : 1 < (1 / 2 + u).re := by simp; linarith
  rw [partialL_eq_exp_tsum_logEulerProductTerm hM hk T Tw n gc hN i τ π u]
  have hloc : ∀ w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, ∃ L : ℂ,
      HasSum (fun j => LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + u) (w, j)) L ∧
        Complex.exp L = ((η.fin w.1).WeilDeligneLFactorInv (Φ w.1) (1 / 2 + u))⁻¹ := by
    intro w
    have ht1 : ∀ α ∈ τ.1 w, ‖α‖ = 1 := by
      have h1 := (hM k Tw n i.1 hk hN τ.1 ht w.1 w.2).1
      have hsat : satAt Tw τ.1 w.1 = τ.1 w := by unfold satAt; rw [dif_pos w.2]
      rwa [hsat] at h1
    exact local_sum hP hL f π.out.1 hf hπ φf φπ η hφf hφπ hT w.1 (τ.1 w) (hm.2.2.1 w) ht1 (Φ w.1) (hΦ w.1)
      (1 / 2 + u) hs
  choose Lw hL1 hL2 using hloc
  have hsum := summable_logEulerProductTerm hP hA4 hPl hk T Tw n gc hN i τ π u hu
  have hF : HasSum Lw (∑' q, LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + u) q) := hsum.hasSum.prod_fiberwise hL1
  have hP' : HasProd (fun w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} => ((η.fin w.1).WeilDeligneLFactorInv (Φ w.1) (1 / 2 + u))⁻¹)
      (Complex.exp (∑' q, LogEulerProductTerm Tw τ.1 π.out.1 (1 / 2 + u) q)) := by
    have := hF.cexp
    have e : (Complex.exp ∘ Lw) = fun w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} => ((η.fin w.1).WeilDeligneLFactorInv (Φ w.1) (1 / 2 + u))⁻¹ :=
      funext fun w => hL2 w
    rwa [e] at this
  have hrank : φπ.n < φf.n := by
    have h1 : φπ.n = π.out.1.n := ((id hφπ).1).symm
    have h2 : φf.n = Tw.N := ((id hφf).1).symm.trans hm.1.1
    rw [h1, h2]; exact hr
  have hsupp : Function.mulSupport (fun v : RamanujanSelberg.Pl k => ((η.fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) ⊆ {v | v ∉ Tw.S} := by
    intro v hv hvS
    apply hv
    show ((η.fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹ = 1
    rw [Linv_eq_one_of_mem_S hP Tw i.1 τ.1 f hm hL φf φπ η hφf hT hrank v hvS (Φ v) (hΦ v), inv_one]
  exact (hasProd_subtype_iff_of_mulSupport_subset hsupp).1 hP'

end ArtinGaloisProofs.TensorFunctionalEquation
