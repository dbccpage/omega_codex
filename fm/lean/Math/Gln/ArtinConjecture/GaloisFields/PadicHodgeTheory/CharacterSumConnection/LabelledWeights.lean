import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterSumConnection.CrystallineConnection
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterSumConnection.Reachability

set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

namespace ArtinGaloisProofs.ConnectingCharacterSums
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem weights {b κ : ℕ} {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb} {j : Qb →+* Qp p} (h : Ind j P)
    {χ : Fin (2 * b + 1) → G → (Ql p)ˣ} (hU : ArtinGalois.Loc.RepAt k P (TensorProductLifting.dg χ)) (hs : ArtinGalois.BEnd.StepAt k P b κ (TensorProductLifting.dg χ))
    {H1 : Subgroup (Γ p)} (oH1 : IsOpen (H1 : Set (Γ p))) (H1k : H1 ≤ localGaloisComap j k P)
    (crS : Crys H1 (dgL fun a γ => χ a (res j γ))) :
    ∃ A, PhiModuleTheory.P.Chr H1 (fun a γ => χ a (res j γ)) A ∧ ∀ γ, Finset.univ.val.map (A γ) = ArtinGalois.Data.stepWeights b κ := by
  have L := local_admissibility_laws p
  obtain ⟨A, hA, hh⟩ := PhiModuleTheory.P.chr_of_crys crS
  have htl : IsHodgeTateLocal (localGaloisComap j k P) (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg χ)) :=
    ⟨isLocalRep_pullback₂ h hU, fun γ => ⟨_, card_stepWeights₂ b κ, hs j h γ⟩⟩
  refine ⟨A, hA, fun γ => ?_⟩
  have t := ((local_properties_restrict_iso L oH1 H1k (ρ := DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg χ)) (ρ' := dgL fun a γ => χ a (res j γ)) (X := 1)
    (fun g _ => by simp; rfl)).2.2.2.1 htl).2 γ (ArtinGalois.Data.stepWeights b κ)
  exact ht_uniq (hh γ) (t.1 (hs j h γ))

theorem break_iff_break_pullback_diagonal (hB : ArtinGalois.Data.B1_1) {b κ : ℕ} (hκ : 0 < κ) {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb}
    {j : Qb →+* Qp p} (h : Ind j P) {χ : Fin (2 * b + 1) → G → (Ql p)ˣ}
    (hR : ∀ a, ArtinGalois.Loc.RepAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ a)) {H1 : Subgroup (Γ p)}
    (oH1 : IsOpen (H1 : Set (Γ p))) (H1k : H1 ≤ localGaloisComap j k P)
    (cr : ∀ a, Crys H1 (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ a)))
    {A : Γ p → Fin (2 * b + 1) → ℤ} (hA : PhiModuleTheory.P.Chr H1 (fun a γ => χ a (res j γ)) A)
    (wA : ∀ γ, Finset.univ.val.map (A γ) = ArtinGalois.Data.stepWeights b κ) (m : ℕ) (hm0 : 0 < m) (hm : m < 2 * b + 1) :
    PhiModuleTheory.P.Brk A m ↔ ArtinGalois.Data.Break (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg χ)) κ (2 * b + 1 - m) := by
  have L := local_admissibility_laws p
  rw [break_iff_exists_finset A hm.le]
  have chT : ∀ a γ M, HasHT (localGaloisComap j k P) (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ a)) γ M ↔
      HasHT H1 (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ a)) γ M := fun a => by
    have htl := (L.desc 1 _ H1 _ H1k (isLocalRep_pullback₂ h (hR a))).2 (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ (cr a)))
    exact ((local_properties_restrict_iso L oH1 H1k (X := 1) (fun g _ => by simp)).2.2.2.1 htl).2
  symm
  refine hB p (2 * b + 1) κ (DworkFamily.St.localGaloisSubgroup j k P) (fun a => DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg fun _ : Fin 1 => χ a))
    (DworkFamily.St.pullbackToLocalGalois j (TensorProductLifting.dg χ)) (fun a γ => -A γ a) hκ (isOpen_localGaloisSubgroup h k) (fun a => Or.inr ⟨H1, H1k, oH1, cr a⟩)
    (fun a γ => by rw [neg_neg]; exact (chT a γ _).2 ((hA a).2 γ)) (fun g _ => ?_) (fun γ => ?_)
    (2 * b + 1 - m) (by omega) (by omega)
  · ext i i'
    simp [DworkFamily.St.pullbackToLocalGalois, TensorProductLifting.dg, Matrix.diagonal_apply]
  · have e : ((((2 * b + 1 : ℕ) : ℤ) - 1) / 2) = b := by push_cast; omega
    rw [e]
    change _ = ArtinGalois.Data.stepWeights b κ
    rw [← stepWeights_map_neg₃, ← wA γ, Multiset.map_map]
    rfl

end
end ArtinGaloisProofs.ConnectingCharacterSums
