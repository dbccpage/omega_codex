import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DegreeOneTransport.Places
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_one
section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {k : CharactersWithLocalConditions.Fld} [NumberField k] (σ0 : k ≃+* F) (σ1 : k ≃+* K)

theorem famRes (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hc : ∀ a, σ1 a = algebraMap F K (σ0 a))
    {n : ℕ} (π' : AutomorphicRepresentationsGL.Cusp k (Fin n)) (ψ : AutomorphicRepresentation.Fam F n) (ψ' : AutomorphicRepresentation.Fam K n)
    (h0 : AutomorphicRepComparison.FamPar σ0 ψ (AutomorphicRepComparison.famC π')) (h1 : AutomorphicRepComparison.FamPar σ1 ψ' (AutomorphicRepComparison.famC π')) : ψ.Res ψ' := by
  have hc' : ∀ a : k, σ1 (AutomorphicRepresentationsGL.incl (le_refl k) a) = algebraMap F K (σ0 a) := fun a => by
    rw [incl_refl]; exact hc a
  refine ⟨fun v w e he => ?_, fun τ => ?_⟩
  · exact L2.auxiliaryHypotheses₃.df.res k k F K (le_refl k) σ0 σ1 hc' (AutomorphicRepComparison.famC π').fin (AutomorphicRepComparison.famC π').fin
      (fun u u' hu => by rw [eq_of_over_refl k hu]; exact (restrict_parameter_self _ _).symm) v w e n (ψ.fin v) (ψ'.fin w) he
      (h0.1 v) (h1.1 w)
  · exact L2.auxiliaryHypotheses₃.di.res k k F K (le_refl k) σ0 σ1 hc' n ψ ψ' _ _ h0 h1 (resInf_refl k _) τ

theorem satTrans (hc : ∀ a, σ1 a = algebraMap F K (σ0 a)) {rec rec' : LocalCorrespondence.Rec} {n : ℕ} {π : AutomorphicRepresentation.Rep F n}
    {ρ : AutomorphicRepresentation.Rep K n} {π' : AutomorphicRepresentationsGL.Cusp k (Fin n)} (h0 : AutomorphicRepComparison.IsRepresentationOfModelCuspForm rec σ0 π π') (h1 : AutomorphicRepComparison.IsRepresentationOfModelCuspForm rec' σ1 ρ π')
    (w : RamanujanSelberg.Pl K) (a : Multiset ℂ) : ρ.HasSatakeParameters w a ↔ π.HasSatakeParameters (w.under (𝓞 F)) a := by
  rw [h1.sat, h0.sat, place_transport_eq_under σ0 σ1 hc w]
end two

theorem repEq (hU : AutomorphicRepresentation.JacquetShalikaIsobaricUniqueness) {K : Type} [Field K] [NumberField K] {n : ℕ} {ρ₁ ρ₂ : AutomorphicRepresentation.Rep K n}
    (h1 : ρ₁.Cuspidal) (h2 : ρ₂.Cuspidal) (hs : ∀ᶠ v in cofinite, ∃ a, ρ₁.HasSatakeParameters v a ∧ ρ₂.HasSatakeParameters v a) : ρ₁ = ρ₂ := by
  obtain ⟨p, hp⟩ := hU K 1 1 (fun _ => n) (fun _ => n) (fun _ => ρ₁) (fun _ => ρ₂) (fun _ => h1) (fun _ => h2)
    (hs.mono fun v ⟨a, ha1, ha2⟩ => ⟨fun _ => a, fun _ => a, fun _ => ha1, fun _ => ha2, rfl⟩)
  obtain ⟨h, hV⟩ := hp 0
  have hV' : ρ₁.V = ρ₂.V := hV
  have hW : ρ₁.W = ρ₂.W := h1.2.1.trans h2.2.1.symm
  cases ρ₁; cases ρ₂
  simp only at hV' hW
  subst hV' hW
  rfl

theorem ofSum_single {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec} {g : RamanujanSelberg.Form F} {θ : ArtinGalois.Par.Fam F}
    (h : ArtinGalois.Par.OfForm r g θ) : ArtinGalois.Par.OfSum r (ArtinGalois.Par.single g) θ := by
  refine ⟨fun _ => θ, fun _ => h, fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine ⟨show θ.n = ∑ _ : Fin 1, θ.n by simp, fun _ => 1, ?_, fun _ => ⟨by simp, fun w => ?_⟩⟩
    · show (⨆ _ : Fin 1, _) = ⊤
      simp
    · show _ = LocalCorrespondence.LF.nrm ((0 : ℝ) : ℂ) w • _
      simp [LocalCorrespondence.LF.nrm]
  · show _ = ∑ _ : Fin 1, _
    simp [ArtinGalois.Par.single]
  · show _ = ∑ _ : Fin 1, _
    simp [ArtinGalois.Par.single]
end ArtinGaloisProofs.e_one
