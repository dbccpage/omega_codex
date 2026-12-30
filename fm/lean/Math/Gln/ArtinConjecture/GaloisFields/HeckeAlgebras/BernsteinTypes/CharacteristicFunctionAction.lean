import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnramifiedOperators.FixedVectorOperator
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnramifiedOperators.SphericalCriterion
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedHeckeOperator
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem sum_T {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w)
    (hh : RamifiedHeckeFunction D c W0) (hA : IsSupportedAtPlace₂ hh w) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
    (T : Module.End ℂ (FixedVectorsOfSet σ (Ucg (D := D) w))) (hT : IsLocT w (ArtinGaloisProofs.LocalHeckeFunction.h0f hh w) σ T)
    (Rs : Finset (FiniteAdelicGL₁₁ D)) (hRs : Reps hh Rs) (v : σ.V) (hv : v ∈ FixedVectorsOfSet σ (Ucg (D := D) w)) :
    ∑ x ∈ Rs, B.iC ((hh.h x : c.O) : Ql B.p) • σ.π (atW D w x) v = (T ⟨v, hv⟩ : σ.V) := by
  obtain ⟨hRs1, hRs2⟩ := hRs
  have hlift := ArtinGaloisProofs.LocalHeckeFunction.isLift hw hh hA
  have hval : ∀ x ∈ Rs, hh.h x = ArtinGaloisProofs.LocalHeckeFunction.h0f hh w (atW D w x) := fun x hx => by
    rw [hlift x, if_pos (ArtinGaloisProofs.LocalHeckeFunction.cond_of hA (hRs1 x hx))]
  have hinj : Set.InjOn (atW D w) (Rs : Set (FiniteAdelicGL₁₁ D)) := by
    intro x hx x' hx' he
    have hx'' : x⁻¹ * x' ∈ LocalLevelProductSet D := ArtinGaloisProofs.LocalHeckeFunction.inv_mul_mem_level_of_local_mem hw (ArtinGaloisProofs.LocalHeckeFunction.cond_of hA (hRs1 x hx))
      (ArtinGaloisProofs.LocalHeckeFunction.cond_of hA (hRs1 x' hx'))
      (by rw [he, inv_mul_cancel]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup)
    have h1 : x'⁻¹ * x' ∈ LocalLevelProductSet D := by rw [inv_mul_cancel]; exact one_mem (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D)
    exact (hRs2 x' (hRs1 x' hx')).unique ⟨hx, hx''⟩ ⟨hx', h1⟩
  have hR1 : ∀ x ∈ Rs.image (atW D w), ArtinGaloisProofs.LocalHeckeFunction.h0f hh w x ≠ 0 := by
    intro x hx
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    rw [← hval x0 hx0]; exact hRs1 x0 hx0
  have hR2 : ∀ y, ArtinGaloisProofs.LocalHeckeFunction.h0f hh w y ≠ 0 → ∃! x, x ∈ Rs.image (atW D w) ∧ x⁻¹ * y ∈ Ucg (D := D) w := by
    intro y hy
    obtain ⟨x0, ⟨hx0, hu⟩, huniq⟩ := hRs2 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) hy
    refine ⟨atW D w x0, ⟨Finset.mem_image_of_mem _ hx0, ?_⟩, ?_⟩
    · have := (hu w).1 hw
      rwa [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
    · rintro x ⟨hx, hxu⟩
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hx
      have : x1⁻¹ * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y ∈ LocalLevelProductSet D :=
        ArtinGaloisProofs.LocalHeckeFunction.inv_mul_mem_level_of_local_mem hw (ArtinGaloisProofs.LocalHeckeFunction.cond_of hA (hRs1 x1 hx1)) (ArtinGaloisProofs.LocalHeckeFunction.loc_cond w y)
          (by rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self])
      rw [huniq x1 ⟨hx1, this⟩]
  rw [hT _ hR1 hR2 ⟨v, hv⟩, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun x hx => by rw [hval x hx]

end ArtinGaloisProofs.UnramifiedHeckeOperator
