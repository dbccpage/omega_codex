import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DegreeOneTransport.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.SatakeParametersOfVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_one
open ArtinGalois.Aut ArtinGalois.Par

theorem formEx (hC : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) {E : Type} [Field E]
    [NumberField E] (g : RamanujanSelberg.Form E) (hg : Sph g.φ) : ∃ φ, OfForm r g φ := by
  obtain ⟨⟨_, θ, hθ, -⟩, -⟩ := (hC a ε r hr E (single g) fun _ => hg)
  exact ⟨θ (0 : Fin 1), hθ (0 : Fin 1)⟩

theorem res_of {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hBI : ArtinGalois.AutomorphicParameterComparison.InductionRestrictionComparison) {m : ℕ} {φ : Fam F} {θ : Fam K} (h : m = φ.n) (h' : m = θ.n)
    {ψ : AutomorphicRepresentation.Fam F m} {ψ' : AutomorphicRepresentation.Fam K m} (hX : IsSameParameterFamily φ (h ▸ ψ)) (hX' : IsSameParameterFamily θ (h' ▸ ψ')) (hr : ψ.Res ψ') :
    Res φ θ := by
  subst h
  exact ((hBI F K).2 φ θ h' ψ ψ' hX hX').2 hr

theorem one (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (L : ArtinGalois.AutomorphicParameterComparison.Lent) (hB : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (hC : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) :
    ArtinGalois.LocalGlobalCompatibilityInputs.One := by
  intro F K _ _ _ _ _ h1 f hf
  have hFL := L.ck.1.2.1
  have hIU : AutomorphicRepresentation.JacquetShalikaIsobaricUniqueness := L.ck.2.1.2.2.2.2.2
  obtain ⟨a0, ε0, r0, hr0⟩ := L.fn.1.1.2.2.1
  obtain ⟨k, hk, ⟨σ0⟩⟩ := L2.models.1 F
  let σ1 : k ≃+* K := σ0.trans (eqv h1)
  have hc : ∀ x, σ1 x = algebraMap F K (σ0 x) := fun _ => rfl
  obtain ⟨φ0, hφ0⟩ := formEx hC hr0 f hf
  obtain ⟨-, π0, -, hπ0, -, -⟩ := hφ0
  obtain ⟨π'0, hl0⟩ := (L2.liftC a0 ε0 r0 hr0 k F σ0 f.n).1 π0 hπ0.1
  obtain ⟨ρ0, hm0⟩ := (L2.liftC a0 ε0 r0 hr0 k K σ1 f.n).2 f.pos π'0
  have hρc : ρ0.Cuspidal := hm0.cusp
  have hρu : ρ0.Unitary := hm0.uni.2 (hl0.uni.1 hπ0.2.1)
  have hne : ρ0.V ≠ ⊥ := fun h => by
    have hlt := ρ0.irr.2.2.1
    rw [h, hρc.2.1] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨φg, hmem, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let g : RamanujanSelberg.Form K := ⟨f.n, f.pos, φg, ((hFL K).1 f.n ρ0 hρc hρu).1 φg hmem hne0⟩
  have hgood : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat (w.under (𝓞 F)) f.φ a ∧ π0.HasSatakeParameters (w.under (𝓞 F)) a ∧
      RamanujanSelberg.Sat w g.φ a := by
    filter_upwards [ae_under (K := K) hπ0.2.2, ArtinGaloisProofs.FormLocalComponentsFinite.vecSat L2 K f.n ρ0 hρc φg hmem hne0]
      with w ⟨a, ha1, ha2⟩ hv
    exact ⟨a, ha1, ha2, hv a ((satTrans σ0 σ1 hc hl0 hm0 w a).2 ha2)⟩
  have hg : Sph g.φ := hgood.mono fun w ⟨a, _, _, h⟩ => ⟨a, h⟩
  refine ⟨g, ⟨hf, fun _ => rfl, ?_, ?_⟩, ?_⟩
  · show ∑ _ : Fin 1, f.n = f.n
    simp
  · filter_upwards [hgood] with w ⟨a, ha1, _, ha3⟩ a' ha'
    rw [ArtinGaloisProofs.FormLocalComponentsFinite.sat_unique f.cusp.ne ha' ha1, inertia_one h1 w]
    refine ⟨fun _ => a, fun _ => ha3, ?_⟩
    show _ = ∑ _ : Fin 1, _
    simp [single]
  · intro a ε r hr
    obtain ⟨φ, hφ⟩ := formEx hC hr f hf
    obtain ⟨θ, hθ⟩ := formEx hC hr g hg
    refine ⟨φ, θ, hφ, ?_, ofSum_single hθ⟩
    obtain ⟨hn, π, ψ, hπ, hπr, hX⟩ := hφ
    obtain ⟨hn', πg, ψ', hπg, hπgr, hX'⟩ := hθ
    obtain ⟨π', hl⟩ := (L2.liftC a ε r hr k F σ0 f.n).1 π hπ.1
    obtain ⟨ρ, hm⟩ := (L2.liftC a ε r hr k K σ1 f.n).2 f.pos π'
    have hEq : πg = ρ := repEq hIU hπg.1 hm.cusp (by
      filter_upwards [hgood, ae_under (K := K) hπ.2.2, hπg.2.2]
        with w ⟨a1, h1a, _, h3a⟩ ⟨b, hb1, hb2⟩ ⟨c, hc1, hc2⟩
      have e1 := ArtinGaloisProofs.FormLocalComponentsFinite.sat_unique f.cusp.ne hb1 h1a
      have e2 := ArtinGaloisProofs.FormLocalComponentsFinite.sat_unique g.cusp.ne hc1 h3a
      subst e1 e2
      exact ⟨_, hc2, (satTrans σ0 σ1 hc hl hm w _).2 hb2⟩)
    subst hEq
    exact res_of hB.2.2 hn hn' hX hX'
      (famRes σ0 σ1 L2 hc π' ψ ψ' ((hl.rc ψ).1 hπr) ((hm.rc ψ').1 hπgr))
end ArtinGaloisProofs.e_one
