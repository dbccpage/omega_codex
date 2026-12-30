import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SameBreaks.FieldExtension
set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

namespace ArtinGaloisProofs.PotentiallyCrystallineBreaks
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ht_shift {n : ℕ} {k : Fld} {P : Ideal Zb} [FiniteDimensional ℚ k] {j j' : Qb →+* Qp p} (γ : Γ p)
    (hjj : ∀ x, γ (j x) = j' x) (hj' : Ind j' P) {V : Rep n (Ql p)}
    (hV : IsHodgeTateLocal (localGaloisComap j k P) (DworkFamily.St.pullbackToLocalGalois j V)) (M : Multiset ℤ)
    (h1 : HasHT (localGaloisComap j' k P) (DworkFamily.St.pullbackToLocalGalois j' V) 1 M) : HasHT (localGaloisComap j k P) (DworkFamily.St.pullbackToLocalGalois j V) γ M := by
  have rc := LarsenPink.res_conj hjj
  have t := (((local_admissibility_laws p).res n (localGaloisComap j k P) (localGaloisComap j' k P) (DworkFamily.St.pullbackToLocalGalois j V) (DworkFamily.St.pullbackToLocalGalois j' V) 1 γ
    (isOpen_localGaloisSubgroup hj' k) (fun g hg => by
      show res j _ ∈ loc k P
      rw [← rc]; exact hg) (fun g _ => by
      simp only [one_mul, inv_one, mul_one]
      show V (res j' g) = V (res j (γ⁻¹ * g * γ))
      rw [rc])).2.2.2.1 hV).2 1 M
  rw [one_mul] at t
  exact t.2 h1

theorem isHodgeTateLocal_of_crystallineAt {n : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* Qp p} (h : Ind j P) {V : Rep n (Ql p)}
    (cV : ArtinGalois.Loc.CrysAt k P V) : IsHodgeTateLocal (localGaloisComap j k P) (DworkFamily.St.pullbackToLocalGalois j V) :=
  (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ (cV j h))

theorem ht_one {b κ : ℕ} {K : Fld} {P : Ideal Zb} [fK : FiniteDimensional ℚ K] {U V : DworkFamily.St.Rep p (2 * b + 1)}
    (hU : ArtinGalois.Loc.IsPotentiallyCrystallineAt K P U) (hs : ArtinGalois.BEnd.StepAt K P b κ U) (cV : ArtinGalois.Loc.CrysAt K P V)
    (ha : ArtinGalois.Loc.Approx K P U V) {j : Qb →+* Qp p} (hj : Ind j P) :
    HasHT (localGaloisComap j K P) (DworkFamily.St.pullbackToLocalGalois j V) 1 (ArtinGalois.Data.stepWeights b κ) := by
  have L := local_admissibility_laws p
  obtain ⟨k2, l2, f2, ρ, ρ', ⟨X, hX⟩, ⟨X', hX'⟩, -, h, E, R, ρu, I, -, S1, S2, -⟩ := ha
  have := f2
  have a2 : HasHT (localGaloisComap j k2 P) (DworkFamily.St.pullbackToLocalGalois j U) 1 (ArtinGalois.Data.stepWeights b κ) := (ht_res hj l2 hU 1 _).1 (hs j hj 1)
  have c1 := (local_properties_restrict_iso L (isOpen_localGaloisSubgroup hj k2) le_rfl (ρ := DworkFamily.St.pullbackToLocalGalois j U) (ρ' := localPullbackRep j ρ) (X := X)
    (fun g hg => hX _ hg)).2.2.2.1 (isHodgeTateLocal_pullR_of_potentiallyCrystalline hj (isPotentiallyCrystallineAt_of_le l2 f2 hU))
  have b1 : HasHT (localGaloisComap j k2 P) (localPullbackRep j ρ) 1 (ArtinGalois.Data.stepWeights b κ) := (c1.2 1 _).1 a2
  have d1 : PadicHodge.deRhamWithHodgeTateWeights (2 * b + 1) p k2 P ρ h := S1.1
  have d2 : PadicHodge.deRhamWithHodgeTateWeights (2 * b + 1) p k2 P ρ' h := S2.1
  have eh : h j = ArtinGalois.Data.stepWeights b κ := ArtinGaloisProofs.ConnectingCharacterSums.ht_uniq ((d1.2 j hj).2) b1
  have b2 : HasHT (localGaloisComap j k2 P) (localPullbackRep j ρ') 1 (ArtinGalois.Data.stepWeights b κ) := eh ▸ (d2.2 j hj).2
  have c2 := (local_properties_restrict_iso L (isOpen_localGaloisSubgroup hj k2) le_rfl (ρ := localPullbackRep j ρ') (ρ' := DworkFamily.St.pullbackToLocalGalois j V) (X := X'⁻¹)
    (fun g hg => by
      show V (res j g) = X'⁻¹ * gen ρ' (res j g) * X'⁻¹⁻¹
      rw [hX' _ hg]; group)).2.2.2.1 (L.hodgeTateOfDeRham _ _ _ (d2.2 j hj).1)
  have b3 : HasHT (localGaloisComap j k2 P) (DworkFamily.St.pullbackToLocalGalois j V) 1 (ArtinGalois.Data.stepWeights b κ) := (c2.2 1 _).1 b2
  exact ((local_properties_restrict_iso L (isOpen_localGaloisSubgroup hj k2) (Subgroup.comap_mono (loc_mono l2)) (X := 1) (fun g _ => by simp)).2.2.2.1
    (isHodgeTateLocal_of_crystallineAt hj cV)).2 1 _ |>.2 b3

theorem step_of_approx {b κ : ℕ} {K : Fld} {P : Ideal Zb} [fK : FiniteDimensional ℚ K]
    {U V : DworkFamily.St.Rep p (2 * b + 1)} (hU : ArtinGalois.Loc.IsPotentiallyCrystallineAt K P U) (hs : ArtinGalois.BEnd.StepAt K P b κ U)
    (cV : ArtinGalois.Loc.CrysAt K P V) (ha : ArtinGalois.Loc.Approx K P U V) : ArtinGalois.BEnd.StepAt K P b κ V := fun j hj γ =>
  ht_shift γ (fun _ => rfl) (LarsenPink.Ind.gal hj γ) (isHodgeTateLocal_of_crystallineAt hj cV) _ (ht_one hU hs cV ha (LarsenPink.Ind.gal hj γ))

end
end ArtinGaloisProofs.PotentiallyCrystallineBreaks
