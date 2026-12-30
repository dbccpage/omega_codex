import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzUnipotentIntegralBijection
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Loc
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

theorem integ_smul (x g : GL ι F) (f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) :
    integ Λ U (f.mapDomain (x • ·)) g = integ Λ U f (x⁻¹ * g) := IwahoriSchwartzHecke.integ_smul x g f

theorem integ_tor (hU : IsDeep Λ U) (t : ι → Fˣ) (f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) (g : GL ι F) :
    integ Λ U (tor Λ U t f) g = integ Λ U f (g * (diag t)⁻¹) := IwahoriSchwartzHecke.integ_tor hU t f g

theorem integ_injective (hU : IsDeep Λ U) : Function.Injective (integ (ι := ι) Λ U) := IwahoriSchwartzHecke.integ_injective hU

theorem range_integ (hU : IsDeep Λ U) : Set.range (integ Λ U) = framedFlagSchwartzFunctions ι Λ U :=
  (Set.range_subset_iff.2 (IwahoriSchwartzHecke.integ_mem hU.toIsTame)).antisymm fun _ => IwahoriSchwartzHecke.integ_surj hU

theorem integral_comp_hecke_one {U' : Subgroup Fˣ} (hU : IsTame U) (hU' : IsTame U') (h : U' ≤ U) :
    integ Λ U' ∘ₗ hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U') 1 = integ Λ U := by
  ext x g
  exact (IwahoriSchwartzHecke.integ_pull hU' (IwahoriSchwartzHecke.iwahori_mono h) (iwahori_le_maxCompact hU) x g).trans (IwahoriSchwartzHecke.integ_single x 1 g).symm

theorem weyl_comp_hecke_one {U' : Subgroup Fˣ} (hU : IsDeep Λ U) (hU' : IsDeep Λ U') (h : U' ≤ U ∨ U ≤ U') (w : Equiv.Perm ι) :
    weyl Λ U' w ∘ₗ hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U') 1 = hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U') 1 ∘ₗ weyl Λ U w :=
  (IwahoriSchwartzHecke.hecke_perm_comp_hecke_one hU.toIsTame hU'.toIsTame h _).trans (IwahoriSchwartzHecke.hecke_one_comp_hecke_perm hU.toIsTame hU'.toIsTame h _).symm

theorem integ_up (hU : IsTame U) (x : GL ι F ⧸ maxCompact ι F) (g : GL ι F) : integ Λ U (up Λ U (Finsupp.single x 1)) g =
    if ∃ n ∈ unip ι F, ((g * n : GL ι F) : GL ι F ⧸ maxCompact ι F) = x then 1 else 0 :=
  (IwahoriSchwartzHecke.integ_pull hU (iwahori_le_maxCompact hU) le_rfl x g).trans (if_congr Iff.rfl rfl rfl)

theorem exists_disc_expansion (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ (n : ℕ) (a b : Fin n → MvPolynomial ι ℤ),
    ∀ w : Equiv.Perm ι, ∑ k, a k * MvPolynomial.rename w (b k) =
      if w = 1 then ∏ x ∈ (Finset.univ : Finset ι).offDiag, (MvPolynomial.X x.1 - MvPolynomial.X x.2) else 0 :=
  IwahoriSchwartzHecke.exists_disc_expansion ι
end ArtinAllFields.Loc
