import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.LocalCoboundaries
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

theorem selmerDifferential_all_finite (hSC : GreenbergWilesSelmerCount) (hCC : ComplexConjugationFixedCount) (E : Cf p) (δ s : Qb) (F : Fld)
    (r₀ : Rep p (OE E)) (V : Finset (Ideal Zb)) (m : ℕ) (hm : 1 ≤ m) (fd : FiniteDimensional ℚ_[p] E)
    (hOm : Finite (IntegersModPrimePow₃ E m)) (hp2 : p ≠ 2) (ok : Ok δ s F) (hl : IsLift δ s F r₀)
    (hu : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀) (hV : ArtinGalois.Sel.Reps p F V) :
    {y : G → Mx E m →+ ZMod (p ^ m) | Z1d p m (Gal F) (fun g => am E δ r₀ m g) y ∧
      C1S F (fun P => (p : Zb) ∈ P) y ∧ cut (Gal F) y = y}.Finite := by
  have hM := modAm E δ s F r₀ m hm fd hOm hp2 ok hl hu
  have ⟨_, _, _, _, ha1, hmul, hac⟩ := hM
  obtain ⟨-, h2, -, -⟩ := hSC p m F (Mx E m) (fun g => am E δ r₀ m g) V
    (fun P => LocalCoboundaries (fun g => am E δ r₀ m g) (loc F P))
    (Nat.card (IntegersModPrimePow₃ E m) ^ (p * (p - 1) / 2)) hM (totReal_of ok.tr) hV
    (fun c hc => hCC p δ s F E r₀ m hp2 ok hl c hc)
    (fun P hP => localCoboundaries_cocycle_and_coboundary_mem (fun g => am E δ r₀ m g) F (loc F P) inf_le_right ha1 hmul hac)
  refine h2.subset fun y hy => ⟨hy.1, hy.2.1, hy.2.2, fun P hP z hz => ?_⟩
  obtain ⟨x, rfl⟩ := hz
  exact cob_orth m (fun g => am E δ r₀ m g) F (loc F P) inf_le_right ha1 hmul y hy.1 hy.2.1 x

end ArtinGaloisProofs.AdjointSelmerVanishing
