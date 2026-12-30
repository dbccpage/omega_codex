import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.KisinCrystallineQuotient
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem trivial_rep_defined_over (E : Cf p) (k : Fld) (P : Ideal Zb) :
    LocalLiftingRing.Over E (loc k P) (fun _ => (1 : GL (Fin n) (kl p))) := by
  refine ⟨fun a _ b _ => by simp, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, fun g _ i j => ?_⟩
  by_cases e : i = j
  · exact ⟨1, by simp [e]⟩
  · exact ⟨0, by simp [e]⟩

theorem exists_ring (E : Cf p) (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily p) (hA : ArtinGalois.Loc.IsPadicPlace p k P)
    (fd : FiniteDimensional ℚ_[p] E) (L : Large E k P) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R), ArtinGalois.Loc.CrysRing E k P h R ρ I := by
  obtain ⟨R, ρ, u⟩ := LocalLiftingRing.univ_exists p n E k P (fun _ => 1) fd hA.1 hA.2.1 (trivial_rep_defined_over E k P)
  obtain ⟨I, q, -⟩ := BreuilKisin.kisin_potentially_crystalline_lifting_rings n p k P E _ R ρ h hA.1 hA.2.1 hA.2.2 fd L u k le_rfl hA.1
  exact ⟨R, ρ, I, ⟨fd, L, u, q⟩⟩

theorem formallySmooth_crystallineRing (E : Cf p) (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily p) (hA : ArtinGalois.Loc.IsPadicPlace p k P)
    (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) (I : Ideal R.R) (c : ArtinGalois.Loc.CrysRing E k P h R ρ I) :
    FSmooth E (R.R ⧸ I) := by
  obtain ⟨I', q', s', -⟩ := BreuilKisin.kisin_potentially_crystalline_lifting_rings n p k P E _ R ρ h hA.1 hA.2.1 hA.2.2 c.fd c.large c.univ k le_rfl hA.1
  have e : I = I' := le_antisymm (PerfectRingCohomology.CrystallineLiftingDimension.quot_le c.fd c.univ q' c.quot fun _ x => x)
    (PerfectRingCohomology.CrystallineLiftingDimension.quot_le c.fd c.univ c.quot q' fun _ x => x)
  subst e
  exact s'

end ArtinGaloisProofs.KisinCrystallineQuotient
