import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopeBreakFromUnitCriterion
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterSumConnection.SameBreaks
set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

namespace ArtinGaloisProofs.PotentiallyCrystallineBreaks
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem approx_down {n : ℕ} {k K : Fld} {P : Ideal Zb} {U V : Rep n (Ql p)} (le : k ≤ K)
    (h : ArtinGalois.Loc.Approx K P U V) : ArtinGalois.Loc.Approx k P U V := by
  obtain ⟨k', l, f, ρ, ρ', a, b, c⟩ := h
  exact ⟨k', le.trans l, f, ρ, ρ', a, b, c⟩

theorem conj_one_rep {n : ℕ} (σ : Rep n (Ol p)) : LocalLiftingRing.cj 1 σ = σ := funext fun g => by simp [LocalLiftingRing.cj]

theorem approx_up (AF : ArtinGalois.Loc.ApproxFacts) {n : ℕ} {k K : Fld} {P : Ideal Zb} {U V : Rep n (Ql p)}
    (hat : ArtinGalois.Loc.IsPadicPlace p k P) (le : k ≤ K) (fK : FiniteDimensional ℚ K)
    (h : ArtinGalois.Loc.Approx k P U V) : ArtinGalois.Loc.Approx K P U V := by
  obtain ⟨k', l, f, ρ, ρ', a, b, c⟩ := h
  have f2 : FiniteDimensional ℚ (k' ⊔ K : Fld) := fd_sup f fK
  have hat' : ArtinGalois.Loc.IsPadicPlace p k' P := ⟨f, hat.2.1, hat.2.2⟩
  have c2 := AF.res p n k' (k' ⊔ K) P ρ ρ' 1 1 hat' le_sup_left f2 c
  rw [conj_one_rep, conj_one_rep] at c2
  have m : loc (k' ⊔ K) P ≤ loc k' P := loc_mono le_sup_left
  exact ⟨k' ⊔ K, le_sup_right, f2, ρ, ρ', a.mono m, b.mono m, c2⟩

theorem rep_up {n : ℕ} {k K : Fld} {P : Ideal Zb} {U : Rep n (Ql p)} (le : k ≤ K)
    (h : ArtinGalois.Loc.RepAt k P U) : ArtinGalois.Loc.RepAt K P U :=
  ⟨fun a ha b hb => h.1 a (loc_mono le ha) b (loc_mono le hb), h.2.mono fun _ hx => loc_mono le hx⟩

theorem crys_up {n : ℕ} {k K : Fld} {P : Ideal Zb} {U : Rep n (Ql p)} (le : k ≤ K)
    (fK : FiniteDimensional ℚ K) (h : ArtinGalois.Loc.CrysAt k P U) : ArtinGalois.Loc.CrysAt K P U := fun j hj =>
  (local_properties_restrict_iso (local_admissibility_laws p) (isOpen_localGaloisSubgroup hj K) (Subgroup.comap_mono (loc_mono le)) (X := 1) (fun g _ => by simp)).1 (h j hj)

theorem isPotentiallyCrystallineAt_of_le {n : ℕ} {k K : Fld} {P : Ideal Zb} {U : Rep n (Ql p)} (le : k ≤ K)
    (fK : FiniteDimensional ℚ K) (h : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U) : ArtinGalois.Loc.IsPotentiallyCrystallineAt K P U := by
  obtain ⟨r, kc, lc, fc, cr⟩ := h
  have f2 : FiniteDimensional ℚ (kc ⊔ K : Fld) := fd_sup fc fK
  exact ⟨rep_up le r, kc ⊔ K, le_sup_right, f2, crys_up le_sup_left f2 cr⟩

theorem crys_above {n : ℕ} {k : Fld} {P : Ideal Zb} {U : Rep n (Ql p)} (fk : FiniteDimensional ℚ k)
    (h : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U) : ∃ K : Fld, k ≤ K ∧ FiniteDimensional ℚ K ∧ ArtinGalois.Loc.CrysAt K P U := by
  obtain ⟨-, kc, lc, fc, cr⟩ := h
  exact ⟨kc ⊔ k, le_sup_right, fd_sup fc fk, crys_up le_sup_left (fd_sup fc fk) cr⟩

theorem isHodgeTateLocal_pullR_of_potentiallyCrystalline {n : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* Qp p} (h : Ind j P)
    [fk : FiniteDimensional ℚ k] {U : Rep n (Ql p)} (hU : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U) :
    IsHodgeTateLocal (localGaloisComap j k P) (DworkFamily.St.pullbackToLocalGalois j U) := by
  have L := local_admissibility_laws p
  obtain ⟨K, lK, fK, cK⟩ := crys_above fk hU
  exact (L.desc n _ _ _ (Subgroup.comap_mono (loc_mono lK)) (ArtinGaloisProofs.ConnectingCharacterSums.isLocalRep_pullback₂ h hU.1)).2
    (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ (cK j h)))

theorem ht_res {n : ℕ} {k K : Fld} {P : Ideal Zb} {j : Qb →+* Qp p} (h : Ind j P) (le : k ≤ K)
    [FiniteDimensional ℚ k] [FiniteDimensional ℚ K] {U : Rep n (Ql p)} (hU : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U)
    (γ : Γ p) (M : Multiset ℤ) :
    HasHT (localGaloisComap j k P) (DworkFamily.St.pullbackToLocalGalois j U) γ M ↔ HasHT (localGaloisComap j K P) (DworkFamily.St.pullbackToLocalGalois j U) γ M :=
  ((local_properties_restrict_iso (local_admissibility_laws p) (isOpen_localGaloisSubgroup h K) (Subgroup.comap_mono (loc_mono le)) (X := 1) (fun g _ => by simp)).2.2.2.1
    (isHodgeTateLocal_pullR_of_potentiallyCrystalline h hU)).2 γ M

theorem step_up {b κ : ℕ} {k K : Fld} {P : Ideal Zb} (fk : FiniteDimensional ℚ k) (le : k ≤ K)
    (fK : FiniteDimensional ℚ K) {U : DworkFamily.St.Rep p (2 * b + 1)} (hU : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U)
    (hs : ArtinGalois.BEnd.StepAt k P b κ U) : ArtinGalois.BEnd.StepAt K P b κ U := fun j h γ =>
  (ht_res h le hU γ _).1 (hs j h γ)

end
end ArtinGaloisProofs.PotentiallyCrystallineBreaks
