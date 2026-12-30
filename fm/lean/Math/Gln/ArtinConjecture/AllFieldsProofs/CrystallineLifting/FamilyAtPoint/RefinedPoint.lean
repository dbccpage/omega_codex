import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.IntegralPoints

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace ArtinAllFieldsProofs.FamilyAtPoint
noncomputable section
open PeriodModule

theorem refined_of_isUnit_at_point {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m g f : ℕ} {A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {k : Fld}
    {P : Ideal Zb} {j : Qb →+* Qp p} {ρ : G → Matrix (Fin m) (Fin m) A.R} {η : ℕ → G → A.Rˣ} {kB : ℕ → Sg E → ℕ}
    {IsA : Γ p → Prop} {lo hi : ℤ} {y : PolarisedDeformation.Pt A} {E' : PadicCoeffField p} (hEE' : E ≤ E') (x : A.R →+* OE E')
    (hFin : FinPt A y E' x) (hBig : PeriodModule.Big (localGaloisComap j k P) E) (hRD : RDx (localGaloisComap j k P) f)
    (hu : ∀ γ ∈ localGaloisComap j k P, IsUnit ((ρ (res j γ)).map x).det)
    (W : Γ p → Fin m → ℤ) (α : Fin m → Qp p) (ew : ℕ → Γ p → ℤ)
    (hRef : Classicality.IsRefinedCrystallinePoint (localGaloisComap j k P) f W α (PeriodModule.mL fun γ => (ρ (res j γ)).map x))
    (hC : ∀ i, 1 ≤ i → i ≤ m →
      PadicHodge.Crys (localGaloisComap j k P) (chL fun γ => Units.map x.toMonoidHom (η i (res j γ))) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix (localGaloisComap j k P) (chL fun γ => Units.map x.toMonoidHom (η i (res j γ))) f
        (Matrix.scalar (Fin 1) (∏ l, if l.val < i then α l else 1)) ∧
      ∀ δ, PhiModuleTheory.T.DBs (chL fun γ => Units.map x.toMonoidHom (η i (res j γ))) δ ![ew i δ])
    (hew : ∀ i δ, 1 ≤ i → i ≤ m → ew i δ ≤ (g : ℤ) + partialWeightSum (W δ) i)
    (hkB : ∀ i δ σ, 1 ≤ i → i ≤ m → Cmp δ σ → (kB i σ : ℤ) ≤ (g : ℤ) + partialWeightSum (W δ) i - ew i δ)
    (hbox : ∀ δ, IsA δ → ∀ l, lo ≤ W δ l ∧ W δ l ≤ hi) :
    PeriodModule.IsPeriodDeRhamPoint A k P j ρ η g kB IsA lo hi y := by
  have : FiniteDimensional ℚ_[p] E' := hFin.1
  set H := localGaloisComap j k P with hHdef
  set V : Γ p → Matrix (Fin m) (Fin m) (OE E') := fun γ => (ρ (res j γ)).map x with hVdef
  obtain ⟨hRF, hCr, hWs, hinj, A₀, hFm, hcp⟩ := hRef
  have hRL : IsRepL H (PeriodModule.mL V) := hRF.1
  have hE : ∀ g ∈ H, ∀ a b, (PeriodModule.mL V g).val a b ∈ E' := fun g _ a b => PointMatrixEntries.mL_entry_mem V g a b
  have hn : ∀ g ∈ H, ∀ a b, ‖(PeriodModule.mL V g).val a b‖ ≤ 1 := fun g _ a b => PointMatrixEntries.norm_matrixToQpBarRep_le_one V g a b
  set ρ' := WedgeCloseness.lg hRL hE hn with hρ'
  have he : ∀ g ∈ H, PeriodModule.mL V g = PadicHodge.toL ρ' g := fun g hg => (WedgeCloseness.toQpBarRep_integralModel hRL hE hn g hg).symm
  have hval : ∀ g ∈ H, (ρ' g).val = V g := fun g hg => by
    apply WedgeCloseness.map_inj'
    have e := congrArg Units.val (WedgeCloseness.toQpBarRep_integralModel hRL hE hn g hg)
    change (ρ' g).val.map (OE E').val = _ at e
    rw [e, PointMatrixEntries.matrixToQpBarRep_val V (hu g hg)]
  have hBig' : PeriodModule.Big H E' := fun a ha γ => hEE' (hBig a ha γ)
  refine ⟨E', hEE', x, hFin, fun o => by rw [hFin.2]; exact y.commutes o, fun i hi1 him => ?_,
    fun δ hA => ⟨hRL, W δ, fun l => hbox δ hA l, (hWs δ).2⟩⟩
  obtain ⟨hCc, hCf, hCd⟩ := hC i hi1 him
  have hP := PeriodModule.wCrisK1_of p (PeriodModule.perTr p) (PeriodModule.phiF p) (PeriodModule.ordP p) E' H m g f i ρ'
    (fun γ => Units.map x.toMonoidHom (η i (res j γ))) A₀ α W (ew i) (fun σ => kB i (BaseCoefficientField.rs hEE' σ)) hBig'
    (WedgeCloseness.rp_lg_val hRL hE hn) (WedgeCloseness.crys_congr he hCr) hRD (WedgeCloseness.frobeniusMatrix_congr₄ he hFm) hcp hinj hi1 him hCc hCf
    (fun δ => ⟨(hWs δ).1.monotone, WedgeCloseness.deRhamBasis_congr_of_eqOn hRL.1 he (hWs δ).2⟩) hCd (fun δ => hew i δ hi1 him)
    (fun δ σ hc => hkB i δ _ hi1 him (CompatibleEmbeddingRestriction.compatible_restrictEmbedding hEE' hc))
  obtain ⟨z, hz, hz0⟩ := hP
  have hz' := (PeriodFamilyCongruence.per_congr H (BasePointWedgeDual.wdg_congr_on_subgroup H i hval (fun _ _ => rfl)) _ _ _ z).1 hz
  exact ⟨z, BaseCoefficientField.per_coarse hEE' (kB i) _ (fun _ => rfl) hz', hz0⟩

end
end ArtinAllFieldsProofs.FamilyAtPoint
