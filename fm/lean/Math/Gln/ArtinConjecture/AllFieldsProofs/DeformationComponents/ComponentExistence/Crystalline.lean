import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_crystalline : ST.crystallineConditionComparison (p := p) := by
  classical
  intro C w 𝒦 k P j _ hpres
  obtain ⟨hat, hind, hloc⟩ := hpres
  have hind' : PadicHodge.Ind j P := hind
  have fd : FiniteDimensional ℚ k := hat.1
  have hL := PadicHodge.local_admissibility_laws p
  have key : ∀ γ γ' : PadicHodge.Γ p, ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) = (γ' : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j → γ = γ' := by
    intro γ γ' e
    have h1 : PadicHodge.res j (γ'⁻¹ * γ) = PadicHodge.res j 1 := by
      refine AlgEquiv.ext fun x => j.injective ?_
      rw [PadicHodge.res_spec, PadicHodge.res_spec]
      have := congrArg γ'.symm (RingHom.congr_fun e x)
      simpa using this
    exact (inv_mul_eq_one.1 (LarsenPink.res_inj j h1)).symm
  refine ⟨fun j' => if e : ∃ γ : PadicHodge.Γ p, (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = j' then
      Finset.univ.val.map (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w e.choose) else 0, ?_⟩
  intro σ hσ
  have hh : ∀ γ : PadicHodge.Γ p, (if e : ∃ δ : PadicHodge.Γ p, (δ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j =
      (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j then Finset.univ.val.map (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w e.choose) else 0) =
      Finset.univ.val.map (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w γ) := by
    intro γ
    have e : ∃ δ : PadicHodge.Γ p, (δ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j := ⟨γ, rfl⟩
    rw [dif_pos e, key _ _ e.choose_spec]
  have hH : PadicHodge.localGaloisComap j k P = 𝒦.fixingSubgroup := hloc
  constructor
  · rintro ⟨hdR, hcris⟩
    refine ⟨hH ▸ hcris.2 j hind', fun γ => ?_⟩
    have := PadicHodge.deRhamWithHodgeTateWeights.ht hdR hind' γ
    rw [hh γ, hH] at this
    exact this
  · rintro ⟨hc, hht⟩
    have hc' : PadicHodge.Crys (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ) := by rw [hH]; exact hc
    refine ⟨PadicHodge.deRham_of_one_embedding hL hind' fd (hL.cris_dR _ _ _ hc') fun γ => ?_, PadicHodge.cris_one hL hind' fd hc'⟩
    rw [hh γ, hH]
    exact hht γ

end ArtinAllFieldsProofs.CrystallinePath
