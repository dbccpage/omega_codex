import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.HeckeOperators
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.sfreet
open ArtinGalois.Fam

set_option maxHeartbeats 800000

theorem main (hCc : CcModelIn) (hDU : RetractsAtAllLargeLevels) (hOps : OpsIn2) (hU : OpUnif) (hTw : TwLim) (hTF : ToFin)
    (hK : KonigRet) (hL : LimRetF) (hKT : KonigTop) (hTE : TopEx) : SpecFreeT := by
  intro B D c W0 C hN hS hSpec n j
  obtain ⟨c1, hc1⟩ := hDU B D c W0 C hN hS hSpec n j
  obtain ⟨c2, hc2⟩ := hU B D c W0 n j
  obtain ⟨cc, hcc1, hcc2, hcc3⟩ : ∃ cc, c1 ≤ cc ∧ c2 ≤ cc ∧ 1 ≤ cc :=
    ⟨max (max c1 c2) 1, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨w, hw, htf⟩ := hN
  have hTFf : HasTorsionFreeLocalFactor (LevelSubgroup D n cc) := hOps.2.1 B D n cc w hw htf
  have hTw0 : TwAt D c W0 n (aFree D c n j) cc := hTw B D c W0 n j cc fun k => (hc2 k cc hcc2).2.2
  obtain ⟨F⟩ := hCc B D c W0 n j cc hcc3 hTFf hTw0
  have hex : ∀ k, ∃ e : FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k), e.CommutesWithReducedHeckeOperators := by
    intro k
    obtain ⟨e, he⟩ := hTF B D c W0 C n j cc F (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k) (hc1 cc hcc1 k)
    exact ⟨e, fun w kk _ ψ _ hψ _ => he w kk ψ hψ⟩
  obtain ⟨e, heT, heR⟩ := hK B D c W0 C n j cc F hTw0 hex
  obtain ⟨e0, he0⟩ := hL B D c W0 C n j cc F e heR
  have hTop := hKT B D c W0 C n j cc F e e0 hTw0 heT heR he0
  obtain ⟨hab⟩ := F.ab (aFree D c n j) le_rfl
  obtain ⟨hba⟩ := F.ba (aFree D c n j) le_rfl
  refine ⟨cc, hcc3, hTw0, e0.i ≫ F.a _ le_rfl, F.b _ le_rfl ≫ e0.r, ⟨?_⟩, ?_⟩
  · exact (Homotopy.ofEq (by simp only [Category.assoc])).trans
      ((((hab.compRight e0.r).compLeft e0.i).trans (Homotopy.ofEq (by simp only [Category.id_comp]))).trans e0.h)
  · intro w kk
    obtain ⟨ψ, hψ⟩ := hTE B D c W0 n j cc w kk hcc3 hTw0
    refine ⟨ψ, hψ, ?_⟩
    obtain ⟨H⟩ := hTop w kk ψ hψ
    exact ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      (((H.compRight (F.a _ le_rfl)).trans (Homotopy.ofEq (by simp only [Category.assoc]))).trans
        (((hba.compLeft (cochainMapOfHom D ψ)).compLeft (F.a _ le_rfl)).compLeft e0.i |>.trans
          (Homotopy.ofEq (by simp only [Category.comp_id, Category.assoc]))))⟩

end ArtinGaloisProofs.sfreet

theorem ArtinGalois.Fam.freeSpecializationOfFiniteModel_holds : ArtinGalois.Fam.FreeSpecializationOfFiniteModel := by
  unfold ArtinGalois.Fam.FreeSpecializationOfFiniteModel
  exact ArtinGaloisProofs.sfreet.main
