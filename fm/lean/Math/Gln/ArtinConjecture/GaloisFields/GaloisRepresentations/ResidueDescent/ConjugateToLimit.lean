import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeResidue
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.ConjugacyAtPoint
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.UltrafilterLimit
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.MatrixReindexing
set_option autoImplicit false
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice
noncomputable section

theorem ArtinGalois.JetResidueLattice.residueQ_holds : ArtinGalois.JetResidueLattice.ResidueQ := by
  unfold ArtinGalois.JetResidueLattice.ResidueQ
  intro U V hFl
  unfold ArtinGalois.JG.Jets
  intro A _ _ _ _ π _ ρ hρ x
  obtain ⟨P', hP'⟩ := ArtinGaloisProofs.ResidualConjugacy.resConj U V π ρ hρ x
  obtain ⟨P, Q, pq, qp, hPQ⟩ := ArtinGaloisProofs.ResidualConjugacy.seed_conj_over_kF U.M U.hGr
  obtain ⟨X, hX⟩ := U.hAt.i0
  obtain ⟨Pe, Pt, h1, h2, hPe⟩ := ArtinGaloisProofs.ResidualConjugacy.reindex U.B.p (Ql U.B.p)
  let W : GL (Fin U.B.p) (Ql U.B.p) := ⟨P * Pt * (P'⁻¹).val, P'.val * Pe * Q, by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P'⁻¹).val P'.val (Pe * Q), P'.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc Pt Pe Q, h2,
        Matrix.one_mul, pq], by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P (Pt * (P'⁻¹).val), qp, Matrix.one_mul, ← Matrix.mul_assoc Pe Pt (P'⁻¹).val, h1,
        Matrix.one_mul, P'.mul_inv]⟩
  refine ⟨X * W, fun g hg j => ?_⟩
  have hs := hFl g hg
  have hmem : ArtinSoluble.ulim g ∈ CharactersWithLocalConditions.Gal (U.Δ.d2.k ⊔ U.Δ.d9.F) := by
    have := ArtinGaloisProofs.ResidualConjugacy.toGQ_mem_gal_compositum U.M U.hGr hs
    rwa [ArtinSoluble.toAbsGaloisRat_ofSeq] at this
  filter_upwards [ArtinGaloisProofs.ResidualConjugacy.norm_ultralimit_entry_sub_le U g hg hmem j] with n hn a b
  have e3 := congrArg Units.val (hX (ArtinSoluble.ulim g) hmem)
  have e4 := hPQ ⟨_, hs⟩
  rw [ArtinSoluble.toAbsGaloisRat_ofSeq] at e4
  have e5 : (ρ g).val.map (fun y => ((x y : U.S.E) : Ql U.B.p)) =
      P'.val * (Pe * (U.M.Y.seed.map (ArtinSoluble.Main.CrystallineBoundaryPoints.toQ U.M)) ⟨_, hs⟩ * Pt) * (P'⁻¹).val := by
    rw [hP' g hs, ← hPe]; rfl
  have key : (X * W).val * ((ρ g).val.map fun y => ((x y : U.S.E) : Ql U.B.p)) * ((X * W)⁻¹).val =
      (LocalLiftingRing.push (toPadicAlgClosure U.S.E) U.r₀ (ArtinSoluble.ulim g)).val := by
    rw [e3, Units.val_mul, Units.val_mul, Units.val_mul, e4, mul_inv_rev, Units.val_mul]
    exact (ArtinGaloisProofs.ResidualConjugacy.mat_conj Pe Pt h2 P Q P'.val (P'⁻¹).val P'.inv_mul X.val (X⁻¹).val _ _ e5).symm
  rw [key]
  exact hn a b
