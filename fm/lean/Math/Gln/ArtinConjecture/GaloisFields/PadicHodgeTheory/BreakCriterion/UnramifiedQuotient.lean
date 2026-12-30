import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.HodgeTateUnique
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.BreakOnComponent
open DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData

section
variable {p : ℕ} [Fact p.Prime]

theorem gal_le {k k' : Fld} (le : k ≤ k') : Gal k' ≤ Gal k := by
  intro g hg
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (le hx)

theorem loc_le {k k' : Fld} (le : k ≤ k') (j : Qb →+* Ql p) (P : Ideal Zb) : localGaloisSubgroup j k' P ≤ localGaloisSubgroup j k P := by
  intro g hg
  simp only [localGaloisSubgroup, Subgroup.mem_comap, Subgroup.mem_inf] at hg ⊢
  exact ⟨hg.1, gal_le le hg.2⟩

theorem loc_open {k : Fld} (fd : FiniteDimensional ℚ k) {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) :
    IsOpen (localGaloisSubgroup j k P : Set (Γ p)) := ((PadicHodge.trans p).op P j k hj fd).1

theorem isRepL_pullback_of_repAt {k : Fld} (fd : FiniteDimensional ℚ k) {j : Qb →+* Ql p} {P : Ideal Zb} (hj : Ind j P) {n : ℕ}
    {V : Rep p n} (rep : RepAt k P V) : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j k P) (pullbackToLocalGalois j V) := by
  refine ⟨loc_open fd hj, fun a ha b hb => ?_, ?_⟩
  · show V (res j (a * b)) = V (res j a) * V (res j b)
    rw [map_mul]
    exact rep.1 _ ha _ hb
  · exact rep.2.comp ((PadicHodge.trans p).inj j).2.1.continuousOn (fun g hg => hg)

theorem ht_le {m : ℕ} {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p m}
    (h : ∀ γ, ∃ M, HasHodgeTateWeightMultiset H W γ M ∧ (∀ x ∈ M, x ≤ 0) ∧ M.count 0 = 1) :
    ∀ γ M, HasHodgeTateWeightMultiset H W γ M → ∀ x ∈ M, x ≤ 0 := by
  intro γ M hM x hx
  obtain ⟨M', h', hle, -⟩ := h γ
  rw [ht_unique hM h'] at hx
  exact hle x hx

theorem key (hB14 : LemmaB1_4) (hSR : SlopesRes) (hSU : SlopesUniq) (hWD : PotCrystallineHasWeilDeligne) (hWi : ExteriorTwistWeilDeligne)
    {b κ : ℕ} (hκ : 0 < κ) {k k' : Fld} {P : Ideal Zb} (fd : FiniteDimensional ℚ k) (fd' : FiniteDimensional ℚ k')
    (le : k ≤ k') {V : Rep p (2 * b + 1)} {σ : AutomorphyLiftingStatement.Rep (2 * b + 1) (AutomorphyLiftingStatement.Ol p)} (rep : RepAt k P V)
    (step : ArtinGalois.BEnd.StepAt k P b κ V) (lat : Lat k' P V σ) {j : Qb →+* Ql p} (hj : Ind j P)
    (cr : IsCrystallineRep (localGaloisSubgroup j k' P) (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))) :
    (∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j k' P) (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)) γ (stepWeights b κ)) ∧
    ∀ i, Break (localGaloisSubgroup j k P) (pullbackToLocalGalois j V) κ i ↔
      0 < i ∧ i < 2 * b + 1 ∧ 1 ≤ UnrQuot (localGaloisSubgroup j k' P) (TwistedExteriorPower κ i (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))) := by
  obtain ⟨X, hX⟩ := lat
  have o : IsOpen (localGaloisSubgroup j k P : Set (Γ p)) := loc_open fd hj
  have o' : IsOpen (localGaloisSubgroup j k' P : Set (Γ p)) := loc_open fd' hj
  have lle : localGaloisSubgroup j k' P ≤ localGaloisSubgroup j k P := loc_le le j P
  have eW : ∀ g ∈ localGaloisSubgroup j k' P, pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ) g = X * pullbackToLocalGalois j V g * X⁻¹ := fun g hg => hX _ hg
  have eV : ∀ g ∈ localGaloisSubgroup j k' P, pullbackToLocalGalois j V g = X⁻¹ * pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ) g * X⁻¹⁻¹ := fun g hg => by
    rw [eW g hg]; group
  have rV : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j k P) (pullbackToLocalGalois j V) := isRepL_pullback_of_repAt fd hj rep
  have tVW := res1 X o' le_rfl eW
  have tWV := res1 X⁻¹ o' le_rfl eV
  have cV : IsCrystallineRep (localGaloisSubgroup j k' P) (pullbackToLocalGalois j V) := tWV.1 cr
  have htlH : PadicHodge.IsHodgeTateLocal (localGaloisSubgroup j k P) (pullbackToLocalGalois j V) := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _
    (((PadicHodge.local_admissibility_laws p).desc _ (localGaloisSubgroup j k P) (localGaloisSubgroup j k' P) (pullbackToLocalGalois j V) lle rV).1 ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ cV))
  have tVV := res1 (H := localGaloisSubgroup j k P) (ρ := pullbackToLocalGalois j V) (ρ' := pullbackToLocalGalois j V) 1 o' lle (fun g hg => by simp)
  have htV' := tVV.2.2.1 htlH
  have htV : ∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j k' P) (pullbackToLocalGalois j V) γ (stepWeights b κ) := fun γ => (htV'.2 γ _).1 (step j hj γ)
  have htW' := tVW.2.2.1 htV'.1
  have htW : ∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j k' P) (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)) γ (stepWeights b κ) := fun γ => (htW'.2 γ _).1 (htV γ)
  obtain ⟨r, hr⟩ := hWD p _ (localGaloisSubgroup j k' P) (localGaloisSubgroup j k' P) _ cr.1 le_rfl cr
  have hrV : PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j k' P) (pullbackToLocalGalois j V) r 0 := tWV.2.2.2 r 0 hr
  refine ⟨htW, fun i => ?_⟩
  constructor
  · rintro ⟨hi0, hin, s, hs, h0⟩
    refine ⟨hi0, hin, ?_⟩
    obtain ⟨cWV, -, -, wdV⟩ := hWi p b κ i (localGaloisSubgroup j k' P) (pullbackToLocalGalois j V) hκ hi0 hin cV htV
    obtain ⟨cWW, htWW, -, wdW⟩ := hWi p b κ i (localGaloisSubgroup j k' P) (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)) hκ hi0 hin cr htW
    obtain ⟨r1, hr1, e1⟩ := wdV r hrV
    obtain ⟨r2, hr2, e2⟩ := wdW r hr
    have hs' := slopes_tr hSU hr1 hr2 (fun γ hγ f hd => by rw [e1 γ hγ f hd, e2 γ hγ f hd]) s
      (hSR p _ (localGaloisSubgroup j k P) (localGaloisSubgroup j k' P) _ s lle o' hs)
    have := (hB14 p _ (localGaloisSubgroup j k' P) _ cWW (ht_le htWW) ⟨s, hs'⟩ s hs').2
    rw [← this]
    exact Multiset.one_le_count_iff_mem.mpr h0
  · rintro ⟨hi0, hin, hu⟩
    refine ⟨hi0, hin, ?_⟩
    obtain ⟨cWV, -, -, wdV⟩ := hWi p b κ i (localGaloisSubgroup j k' P) (pullbackToLocalGalois j V) hκ hi0 hin cV htV
    obtain ⟨cWW, htWW, -, wdW⟩ := hWi p b κ i (localGaloisSubgroup j k' P) (pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ)) hκ hi0 hin cr htW
    obtain ⟨r1, hr1, e1⟩ := wdV r hrV
    obtain ⟨r2, hr2, e2⟩ := wdW r hr
    have homV : ∀ a ∈ localGaloisSubgroup j k P, ∀ b ∈ localGaloisSubgroup j k P, pullbackToLocalGalois j V (a * b) = pullbackToLocalGalois j V a * pullbackToLocalGalois j V b := rV.2.1
    have rWV : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j k P) (TwistedExteriorPower κ i (pullbackToLocalGalois j V)) := ⟨o, twistedExteriorPower_map_mul κ i _ _ homV,
      contOn_of_open (fun g => (TwistedExteriorPower κ i (pullbackToLocalGalois j V) g).val) _ _ o' lle
        (fun a ha b hb => by simp only [twistedExteriorPower_map_mul κ i _ _ homV a ha b hb, Units.val_mul]) cWV.1.2.2⟩
    obtain ⟨r0, hr0⟩ := hWD p _ (localGaloisSubgroup j k P) (localGaloisSubgroup j k' P) _ rWV lle cWV
    obtain ⟨s, hs⟩ := (hSU p _ (localGaloisSubgroup j k P) _).2.1 r0 0 hr0
    refine ⟨s, hs, ?_⟩
    have hs' := slopes_tr hSU hr1 hr2 (fun γ hγ f hd => by rw [e1 γ hγ f hd, e2 γ hγ f hd]) s
      (hSR p _ (localGaloisSubgroup j k P) (localGaloisSubgroup j k' P) _ s lle o' hs)
    have := (hB14 p _ (localGaloisSubgroup j k' P) _ cWW (ht_le htWW) ⟨s, hs'⟩ s hs').2
    rw [← Multiset.one_le_count_iff_mem, this]
    exact hu

end
end ArtinGaloisProofs.BreakOnComponent
