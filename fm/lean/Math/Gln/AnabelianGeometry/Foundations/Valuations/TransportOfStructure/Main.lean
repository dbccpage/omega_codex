import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem semilinearAutPreservesPicSubgroup_holds : SemilinearAutPreservesPicSubgroup := by
  intro l _ Ω κ F _ _ _ _ b M s hs ht x hx
  have he := preservesIntegralConstants_of_kAut b M.t s hs ht
  have hle : (M.SameDiscClasses).map (Pic.push s) ≤ M.SameDiscClasses := by
    rw [GaussModel.SameDiscClasses, AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨y, ⟨Q, Q', w, hw, hQ, hQ', rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := exists_index_mem_V_iff_symm M he w.1
    exact AddSubgroup.subset_closure ⟨_, _, _, gd_discTransport M he w j hj hw, ov_push_discTransport M s he w j hj Q hQ,
      ov_push_discTransport M s he w j hj Q' hQ', push_df s Q Q'⟩
  exact hle ⟨x, hx, rfl⟩

end PadicSections.G.LocalCurveModels
