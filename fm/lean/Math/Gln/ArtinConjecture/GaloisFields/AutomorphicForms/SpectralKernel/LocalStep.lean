import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.CosetIndicatorTranslates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.WhittakerModel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureLocalStep
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {T : Finset (RamanujanSelberg.Pl k)}

theorem prod_sub {U : Subgroup (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r)} (hU : IsOpen (U : Set (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r))) (w : T) :
    ∃ Ks : ∀ v : T, Subgroup (GL (Fin r) (v.1.adicCompletion k)),
      (∀ v, IsOpen (Ks v : Set (GL (Fin r) (v.1.adicCompletion k)))) ∧
      (∀ v, IsCompact (Ks v : Set (GL (Fin r) (v.1.adicCompletion k)))) ∧ PiS w Ks (Ks w) ≤ U := by
  have h1 : (U : Set (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r)) ∈ 𝓝 (1 : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r) := hU.mem_nhds U.one_mem
  rw [nhds_pi, Filter.mem_pi] at h1
  obtain ⟨I, -, t, ht, hsub⟩ := h1
  have : ∀ v : T, ∃ J : Subgroup (GL (Fin r) (v.1.adicCompletion k)),
      IsOpen (J : Set (GL (Fin r) (v.1.adicCompletion k))) ∧ IsCompact (J : Set (GL (Fin r) (v.1.adicCompletion k))) ∧
      (J : Set (GL (Fin r) (v.1.adicCompletion k))) ⊆ t v := fun v =>
    small_sub (x := LocalCorrespondence.lf v.1) (n := r) (t v) (ht v)
  choose Ks hKo hKc hKt using this
  refine ⟨Ks, hKo, hKc, fun u hu => hsub fun v _ => hKt v ?_⟩
  by_cases h : v = w
  · subst h; exact hu.1
  · exact hu.2 v h

theorem leftCosetIndicator_eq_sum {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U U0 : Subgroup G} {Q : Finset G} (hQ : ∀ q ∈ Q, q ∈ U)
    (hcov : ∀ s ∈ U, ∃ q ∈ Q, q⁻¹ * s ∈ U0) (hd : ∀ q ∈ Q, ∀ q' ∈ Q, q⁻¹ * q' ∈ U0 → q = q') (hle : U0 ≤ U)
    (Y : G) : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U Y = ∑ q ∈ Q, ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U0 (Y * q) := by
  funext z
  rw [Finset.sum_apply]
  simp only [ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator]
  have := sum_leftCoset_ite_eq (Ω := (U : Set G)) hQ hcov hd (fun v hv y hy => U.mul_mem hy (hle hv)) (fun _ => (1 : ℂ))
    (fun _ _ _ => rfl) (Y⁻¹ * z)
  simp only [SetLike.mem_coe] at this
  rw [← this]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [mul_inv_rev, mul_assoc]

theorem update_mul (w : T) (y q : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r) (a : GL (Fin r) (w.1.adicCompletion k)) :
    Function.update y w a * q = Function.update (y * q) w 1 * Pi.mulSingle w (a * q w) := by
  funext v
  by_cases h : v = w
  · subst h; simp [Pi.mul_apply]
  · simp [Pi.mul_apply, Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

theorem update_left (w : T) (y : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r) (u g : GL (Fin r) (w.1.adicCompletion k)) :
    Function.update y w (u * g) = Pi.mulSingle w u * Function.update y w g := by
  funext v
  by_cases h : v = w
  · subst h; simp [Pi.mul_apply]
  · simp [Pi.mul_apply, Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

end ArtinGaloisProofs.SpectralMeasureLocalStep

open ArtinGaloisProofs.SpectralMeasureLocalStep in
theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.localWhittakerOnCosetsClaim_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.LocalWhittakerOnCosetsClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.LocalWhittakerOnCosetsClaim ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.LocalWhittakerOnCosets
  intro k _ _ r T w ψ σ σ' K U hr hc h1 hg hD hOK hUo hUc y
  obtain ⟨B, hB0, hB⟩ := hD
  obtain ⟨Ks, hKo, hKc, hle⟩ := prod_sub hUo w
  obtain ⟨Q, hQ, hcov, hd⟩ := exists_reps hUc (isOpen_placeProductSubgroup hKo (hKo w)) hle
  haveI : FiniteDimensional ℂ (SymplecticTransfer.LB.fx σ.π (Ks w)) := SymplecticTransfer.LB.fd_adm (ArtinGaloisProofs.JacquetAdmissibility.admis' σ) (hKo w)
  let bs := Module.finBasis ℂ (SymplecticTransfer.LB.fx σ.π (Ks w))
  let e : {q // q ∈ Q} × Fin (Module.finrank ℂ (SymplecticTransfer.LB.fx σ.π (Ks w))) → σ.V :=
    fun p => σ.π (p.1.1 w) (bs p.2 : σ.V)
  refine mem_whittakerModel_of_equivariant₂ σ hc h1 hg e _ ?_ ?_
  · intro c hc0
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hf : ∀ a, K (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (Function.update y w a)) = ∑ q ∈ Q,
        K (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (PiS w Ks (Ks w)) (Function.update (y * q) w 1 * Pi.mulSingle w (a * q w))) := by
      intro a
      rw [leftCosetIndicator_eq_sum hQ hcov hd hle, map_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [update_mul]
    rw [Finset.sum_congr rfl fun a _ => by rw [hf a, smul_eq_mul, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_eq_zero fun q hq => core_GT hB0 hB hKo hKc hOK _ c.support c (fun g => g * q w) ?_
    intro a ha
    have ha' : a = ∑ j, (bs.repr ⟨a, ha⟩ j) • (bs j : σ.V) := by
      have := congrArg Subtype.val (bs.sum_repr ⟨a, ha⟩)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    rw [ha']
    simp only [map_sum, map_smul, map_mul, Module.End.mul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 := hc0 (⟨q, hq⟩, j)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h0
    simp_rw [smul_comm (c _) (bs.repr ⟨a, ha⟩ j)]
    rw [← Finset.smul_sum]
    simp only [e] at h0
    rw [h0, smul_zero]
  · intro u hb hd g
    have hs : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (Function.update y w (u * g)) =
        fun z => ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator U (Function.update y w g) (Pi.mulSingle w u⁻¹ * z) := by
      funext z
      simp only [ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator]
      rw [update_left, mul_inv_rev, Pi.mulSingle_inv, mul_assoc]
    rw [hs, hOK.1 u hb hd _ (isLocallyConstant_leftCosetIndicator hUo _) (hasCompactSupport_leftCosetIndicator hUc _), AddChar.inv_apply', Circle.coe_inv]
