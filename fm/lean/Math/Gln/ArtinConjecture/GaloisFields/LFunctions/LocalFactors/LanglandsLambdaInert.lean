import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.UnitarySum
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalParameterDataExistence

def trivialWeilDeligneRep₂ (x : LocalCorrespondence.LF) : LocalCorrespondence.WD x 1 where
  ρ := 1
  N := 0
  smooth := by simp
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => by
    simp only [MonoidHom.one_apply, Matrix.mulVecLin_one]
    exact Module.End.isSemisimple_id

theorem exists_isInd_dim_two {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (V : LocalCorrespondence.WD y 1) {m : ℕ} (U : LocalCorrespondence.WD x m) (hm : m = 2)
    (h : LocalCorrespondence.WD.IsInd (fun _ : Unit => e) (fun _ => V) U) :
    ∃ U' : LocalCorrespondence.WD x 2, LocalCorrespondence.WD.IsInd (fun _ : Unit => e) (fun _ => V) U' := by
  subst hm
  exact ⟨U, h⟩

theorem lam_ex (hLL : LocalCorrespondence.LLC) {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
    {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : ArtinGalois.EllipticWhittakerLocal.QL G) (ε : LocalCorrespondence.EpsilonFactorFunction) : ∃ lam : ℂ, Q.Lam ε lam := by
  obtain ⟨D', hD'⟩ := ArtinGaloisProofs.InducedConductorBound.psi_ex hLL.2.1 Q.e Q.Dy
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.InducedConductorBound.ind_ex Q.e (trivialWeilDeligneRep₂ Q.x)
  obtain ⟨U', hU'⟩ := exists_isInd_dim_two Q.e (trivialWeilDeligneRep₂ Q.x) U (by rw [Q.deg2]) hU
  exact ⟨_, D', U', trivialWeilDeligneRep₂ Q.x, hD', fun _ => rfl, rfl, hU', rfl⟩

end ArtinGaloisProofs.LocalParameterDataExistence
