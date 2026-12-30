import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductDoubleCosets.FibreSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Filter
open scoped Classical
noncomputable section
open ArtinGalois.Z

theorem ArtinGalois.HeckeEigenStandardLevel.doubleCosetEulerProduct_holds : ArtinGalois.HeckeEigenStandardLevel.DoubleCosetEulerProduct := by
  unfold ArtinGalois.HeckeEigenStandardLevel.DoubleCosetEulerProduct
  intro K _ _ N X Λ F s hJ h1 hloc hglob
  letI : ∀ w, DecidableEq (ArtinGaloisProofs.z6eul.LocalLevelQuotient Λ w) := fun w => Classical.decEq _
  have hs : ∀ w, Summable fun y => ‖ArtinGaloisProofs.z6eul.phi Λ F s w y‖ := hloc
  have hg : Summable fun j : ArtinGaloisProofs.z6eul.PlaceOutsideS Λ =>
      ∑' y, if y = ArtinGaloisProofs.z6eul.oo Λ j then 0 else ‖ArtinGaloisProofs.z6eul.phi Λ F s j.1 y‖ := by
    refine (hglob.comp_injective Subtype.val_injective).congr fun j => ?_
    refine tsum_congr fun y => ?_
    have e : y = ArtinGaloisProofs.z6eul.oo Λ j ↔ y.out ∈ Λ.J j.1 := by
      rw [← ArtinGaloisProofs.z6eul.mk_eq_o, QuotientGroup.out_eq']; rfl
    by_cases h : y = ArtinGaloisProofs.z6eul.oo Λ j
    · rw [if_pos (e.1 h), if_pos h]
    · rw [if_neg (mt e.2 h), if_neg h]; rfl
  obtain ⟨hP, hsum⟩ := ArtinGaloisProofs.z6eul.glob Λ (ArtinGaloisProofs.z6eul.phi Λ F s)
    (fun w hw => ArtinGaloisProofs.z6eul.phi_o Λ s hJ h1 w hw) hs hg
  refine ⟨_, hP, ?_⟩
  have hf := hsum.tsum_fiberwise (fun a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => DoubleCoset.mk X.U X.U a.out)
  refine hf.congr_fun fun c => ?_
  exact (ArtinGaloisProofs.z6eul.fiber_val Λ s hJ h1 c).symm
