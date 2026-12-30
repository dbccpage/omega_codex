import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LatticeResidue
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ResidueDescent.BasePointConjugacy
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ResidualConjugacy
open ArtinSoluble ArtinSoluble.Main ArtinSoluble.Main.CrystallineBoundaryPoints ArtinGalois.JG ArtinGalois.JetResidueLattice

theorem resEntry (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (x : A →ₐ[U.S.E] U.S.E) (a : U.M.Y.O) :
    ((x (π (V.j (V.g (U.M.e (ofO U.M a))))) : U.S.E) : DworkFamily.St.Ql U.B.p) = toQ U.M a := by
  rw [e_ofO_eq_algebraMap]
  obtain ⟨x0, -, hg⟩ := V.toGerm
  rw [hg.1, V.scal, MvPowerSeries.c_eq_algebraMap]
  erw [AlgHom.commutes, AlgHom.commutes]
  rfl

theorem origin_scalarEmbedding_at_point (U : At) (a : U.M.Y.O) : U.M.Y.origin (ofO U.M a) = a := by
  simp [R.Family.origin, axis_ofO_eq_algebraMap]

theorem resConj (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (ρ : (ℕ → CharactersWithLocalConditions.G) → GL (Fin U.B.p) A) (hρ : IsRhoOf U V π ρ)
    (x : A →ₐ[U.S.E] U.S.E) :
    ∃ P : GL (Fin U.B.p) (DworkFamily.St.Ql U.B.p), ∀ s (hs : ArtinSoluble.ofSeq U.B.p s ∈ U.M.S.kF),
      (ρ s).val.map (fun y => ((x y : U.S.E) : DworkFamily.St.Ql U.B.p)) =
        P.val * Matrix.of (fun a b : Fin U.B.p => toQ U.M (U.M.Y.seed ⟨_, hs⟩ (a : ℕ) (b : ℕ))) * (P⁻¹).val := by
  obtain ⟨ρY, -, r, -, -, ⟨κ, _, πκ, jκ, -, -, hcomp, hseed⟩, P, hP⟩ := hρ
  let φ : A →+* DworkFamily.St.Ql U.B.p := U.S.E.val.toRingHom.comp x.toRingHom
  have hxs : Function.Surjective x.toRingHom := fun e => ⟨algebraMap U.S.E A e, x.commutes e⟩
  have hk : RingHom.ker x.toRingHom = IsLocalRing.maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hxs)
  have hz : ∀ y, πκ y = 0 → x y = 0 := fun y hy => by
    have : y ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal y).2 fun hu => by
      have := hu.map πκ
      rw [hy] at this
      exact not_isUnit_zero this
    rw [← hk] at this
    exact this
  have hent : ∀ (v : A) (w : U.M.Y.O), πκ v = jκ w → ((x v : U.S.E) : DworkFamily.St.Ql U.B.p) = toQ U.M w := fun v w h => by
    have h2 : πκ (π (V.j (V.g (U.M.e (ofO U.M w))))) = jκ w := by
      have := RingHom.congr_fun hcomp (ofO U.M w)
      rw [RingHom.comp_apply, RingHom.comp_apply, origin_scalarEmbedding_at_point] at this
      exact this
    have h3 : x (v - π (V.j (V.g (U.M.e (ofO U.M w))))) = 0 := hz _ (by rw [map_sub, h, h2, sub_self])
    rw [map_sub, sub_eq_zero] at h3
    rw [h3, resEntry]
  refine ⟨Matrix.GeneralLinearGroup.map φ P, fun s hs => ?_⟩
  have e1 : (ρ s).val.map (fun y => ((x y : U.S.E) : DworkFamily.St.Ql U.B.p)) = (ρ s).val.map φ := rfl
  rw [e1, hP s hs, Matrix.map_mul, Matrix.map_mul]
  congr 1
  · congr 1
    ext a b
    simp only [Matrix.map_apply, Matrix.of_apply]
    refine hent _ _ ?_
    have := congrArg (fun f : ArtinSoluble.MatRep U.M.S.GkF (ZMod U.B.p) κ => f ⟨_, hs⟩ (a : ℕ) (b : ℕ)) hseed
    simpa using this

end ArtinGaloisProofs.ResidualConjugacy
