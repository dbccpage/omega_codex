import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ModerateGrowth.MatrixCoefficients
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ModerateGrowth.WhittakerFunctions
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerGrowthBound

theorem irred_of {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    (h : π.IsIrreducible) : SymplecticTransfer.Irred π := by
  have := h
  refine ⟨?_, fun W hW => ?_⟩
  · rcases subsingleton_or_nontrivial V with hs | hs
    · exfalso
      have e : (⊥ : Subrepresentation π) = ⊤ := Subrepresentation.toSubmodule_injective
        (Submodule.ext fun v => ⟨fun _ => trivial, fun _ => by rw [Subsingleton.elim v 0]; exact zero_mem _⟩)
      exact bot_ne_top e
    · exact hs
  · let S : Subrepresentation π := ⟨W, fun g v hv => hW g v hv⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top S with e | e
    · left; exact congrArg Subrepresentation.toSubmodule e
    · right; exact congrArg Subrepresentation.toSubmodule e

theorem supA_eq_superdiagonal_sum {A : Type} [CommRing A] {n : ℕ} (u : Matrix (Fin n) (Fin n) A) :
    SymplecticTransfer.supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  unfold SymplecticTransfer.supA
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val + 1 = j.val
  · rw [if_pos h, if_pos (Fin.covBy_iff.2 (Nat.covBy_iff_add_one_eq.2 h))]
  · rw [if_neg h, if_neg (fun h' => h (Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 h')))]

theorem blockTriangular_of_unitriangular₄ {A : Type} [CommRing A] {n : ℕ} {u : GL (Fin n) A} (hu : SymplecticTransfer.UniT u) :
    u.val.BlockTriangular id := fun i j h => by
  rw [hu i j h.le, one_apply_ne (fun e => by rw [e] at h; exact lt_irrefl _ h)]

theorem diag_of {A : Type} [CommRing A] {n : ℕ} {u : GL (Fin n) A} (hu : SymplecticTransfer.UniT u) (i : Fin n) :
    u.val i i = 1 := by
  rw [hu i i le_rfl, one_apply_eq]

end ArtinGaloisProofs.WhittakerGrowthBound

theorem ArtinGalois.Z.matrixCoefficientModerateGrowth_holds : ArtinGalois.Z.MatrixCoefficientModerateGrowth := by
  unfold ArtinGalois.Z.MatrixCoefficientModerateGrowth
  intro x n σ τ B a b hn hB
  obtain ⟨C, N, h⟩ := ArtinGaloisProofs.WhittakerGrowthBound.matrixCoefficient_moderate_growth_GL (F := x.F) (v := x.v) σ.π τ.π σ.smooth
    (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.π σ.smooth (ArtinGaloisProofs.WhittakerGrowthBound.irred_of σ.irr)) τ.smooth B hB hn a b
  unfold ArtinGalois.Z.Mod
  exact ⟨C, N, fun g R h1 h2 => h g R h1 h2⟩

theorem ArtinGalois.Z.whittakerModerateGrowth_holds : ArtinGalois.Z.GrW := by
  unfold ArtinGalois.Z.GrW
  intro x n σ D hn W hW
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  obtain ⟨C, N, h⟩ := ArtinGaloisProofs.WhittakerGrowthBound.whittaker_moderate_growth_GL (F := x.F) (v := x.v) σ.π σ.smooth
    (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.π σ.smooth (ArtinGaloisProofs.WhittakerGrowthBound.irred_of σ.irr)) hn D.ψ D.cont D.ne Λ
    (fun u hu ξ => by
      rw [ArtinGaloisProofs.WhittakerGrowthBound.supA_eq_superdiagonal_sum]
      exact hΛ u (ArtinGaloisProofs.WhittakerGrowthBound.blockTriangular_of_unitriangular₄ hu) (ArtinGaloisProofs.WhittakerGrowthBound.diag_of hu) ξ) a
  unfold ArtinGalois.Z.Mod
  exact ⟨C, N, fun g R h1 h2 => h g R h1 h2⟩
