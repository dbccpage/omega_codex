import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDevissage.FirstCohomology
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
open ArtinGaloisProofs.CircleQuotientDevissage

theorem ArtinGalois.PadicHodgeTateDualityStatements.circAsmC_holds : ArtinGalois.PadicHodgeTateDualityStatements.CircAsmC := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.CircAsmC ArtinGalois.PadicHodgeTateDualityStatements.CircleModuleBaseChangeAllPrimes
  intro hQRm hSpl hSum p _
  unfold ArtinGalois.CircleBaseChangeModule.CircleM2
  intro hp7 hStr hCM hCirc _hOpen hAS H G' _hHo hG'n hG'o hG'H
  obtain ⟨z, hz, hE⟩ := hSpl p hp7 hAS
  obtain ⟨G'', hG''G', hG''n, hG''o, a, hab⟩ := hCirc z hz G' hG'n hG'o
  refine ⟨G'', a, a + 1, hG''G', hG''n, ?_⟩
  intro R _ _ _ hR0 hpc d ρ th _hρ1 hρm hρc hρG' hth
  have hXp : PolynomialVariableImage p R ∣ (p : R) := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero a)) hpc
  obtain ⟨hQt, hQc⟩ := hQRm p hp7 hAS R hR0 hXp
  have hS := hStr hp7 hAS R hR0 hXp
  obtain ⟨hmul, hfix, hcont, hthP⟩ := hCM hp7 R hR0 hXp
  obtain ⟨hthm, hthc⟩ := hthP th hth
  obtain ⟨ι, E, hE1, hE2, hE3, hE4, hE5⟩ := hE (a + 1) R hR0 hpc
  have hG''H : G'' ≤ H := hG''G'.trans hG'H
  have hA : ∀ g ∈ G'', ∀ (v : Fin d → AnnulusBaseChange p R) (j : Fin d),
      tensorAnnulusAction p R ρ th g v j - ιQ p R (thetaTr p (PolynomialVariableImage p R) g (a + 1)) * annulusBaseChangeAction p R g (v j) ∈
        Ideal.span {AnnulusBaseChangeX p R} ^ (a + 1) :=
    fun g hg v j => act_red ρ th g (a + 1) (hρG' g (hG''G' hg)) (hth g (a + 1)) v j
  have hC := hab (a + 1)
  refine ⟨fun w hw => ?_, fun y' hy' => ?_⟩
  · have hw' : ∀ g ∈ G'', ∀ j, ∃ r, tensorAnnulusAction p R ρ th g w j - w j = ιQ p R r := fun g hg j => by
      obtain ⟨u, hu⟩ := hw g hg
      exact ⟨u j, by rw [← Pi.sub_apply, ← hu]; rfl⟩
    have fin : ∀ w' : Fin d → AnnulusBaseChange p R, (∀ g ∈ G'', ∀ j, MemBaseAddPowIdeal (a + 1) (tensorAnnulusAction p R ρ th g w' j - w' j)) →
        ∀ j, MemBaseAddPowIdeal (a + 1) (AnnulusBaseChangeX p R ^ a * w' j) :=
      fun w' hw'' j => fin0 hE1 hE3 hE4 G'' a hE5 hA hC.1 w' hw'' j
    choose r hr using invariants_mem_range_devissage hQt hS hfix hQc.toIsHausdorff fin w hw'
    exact ⟨r, funext fun j => (hr j).symm⟩
  · have hρc' : ∀ k, ∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, ∀ i j,
        ρ g i j - ρ g₀ i j ∈ Ideal.span {PolynomialVariableImage p R} ^ k := fun k g₀ hg₀ =>
      (hρc k g₀ (hG''H hg₀)).filter_mono (nhdsWithin_mono g₀ fun x hx => hG''H hx)
    have hwc : ∀ (w : Fin d → AnnulusBaseChange p R) (k : ℕ), ∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀,
        tensorAnnulusAction p R ρ th g w - tensorAnnulusAction p R ρ th g₀ w ∈
          (Ideal.span {AnnulusBaseChangeX p R} ^ k) • (⊤ : Submodule (AnnulusBaseChange p R) (Fin d → AnnulusBaseChange p R)) :=
      fun w k g₀ hg₀ => ArtinGaloisProofs.thm4.tensorAnnulusAction_cont hcont G'' ρ th hρc' hthc w k g₀ hg₀
    have hy : Hyp G'' ρ th y' := by
      refine ⟨fun k g₀ hg₀ => ?_, fun g hg h hh j => ⟨0, ?_⟩⟩
      · refine ((hy'.1 k g₀ (hG''H hg₀)).filter_mono (nhdsWithin_mono g₀ fun x hx => hG''H hx)).mono
          fun g hg j => memBaseAddPowIdeal_of_mem_pow ?_
        have := (ArtinGaloisProofs.thm4.mem_smul_top_pi _ _).1 hg j
        rwa [Pi.sub_apply] at this
      · rw [hy'.2 g (hG''H hg) h (hG''H hh), map_zero, Pi.add_apply, sub_self]
    have fin : ∀ y, Hyp G'' ρ th y → ∃ w : Fin d → AnnulusBaseChange p R, ∀ g ∈ G'', ∀ j,
        MemBaseAddPowIdeal (a + 1) (AnnulusBaseChangeX p R ^ a * y g j - (tensorAnnulusAction p R ρ th g w j - w j)) := fun y hy =>
      fin1 hE1 hE3 hE4 G'' a hE5 hA hE2 (hSum p z G'' hG''o a (a + 1) hC.2 (Fin d × ι)) y (hy.1 (a + 1))
        (fun g hg h hh j => by obtain ⟨r, hr⟩ := hy.2 g hg h hh j; rw [hr]; exact memBaseAddPowIdeal_base _ _)
    obtain ⟨W, hW⟩ := devissage_first_cohomology hQt hS hfix hmul (fun g hg h hh => hρm g (hG''H hg) h (hG''H hh)) hthm hwc
      hQc.toIsHausdorff hQc.toIsPrecomplete fin y' hy
    refine ⟨W, fun g hg => ?_⟩
    choose r hr using hW g hg
    refine ⟨r, funext fun j => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (hr j).symm
