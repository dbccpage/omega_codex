import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false
open CategoryTheory
noncomputable section

theorem ArtinGalois.Fam.toFin_holds : ArtinGalois.Fam.ToFin := by
  unfold ArtinGalois.Fam.ToFin
  intro B D c W0 C n j cc F 𝔞 h ⟨d⟩
  obtain ⟨hba⟩ := F.ba 𝔞 h
  refine ⟨{ i := d.i ≫ F.b 𝔞 h, r := F.a 𝔞 h ≫ d.r, h := ?_ }, ?_⟩
  · exact ((Homotopy.ofEq (by simp only [Category.assoc])).trans
      (((hba.compRight d.r).compLeft d.i).trans (Homotopy.ofEq (by simp only [Category.id_comp])))).trans d.h
  · intro w kk ψ hψ
    refine ⟨((Homotopy.ofEq (by simp only [Category.assoc])).trans
      ((d.t w kk ψ hψ).compRight (F.b 𝔞 h))).trans ?_⟩
    exact (Homotopy.ofEq (by simp only [Category.assoc, Category.id_comp])).trans
      ((((hba.compRight (cochainMapOfHom D ψ ≫ F.b 𝔞 h)).compLeft d.i).symm).trans
        (Homotopy.ofEq (by simp only [Category.assoc])))
