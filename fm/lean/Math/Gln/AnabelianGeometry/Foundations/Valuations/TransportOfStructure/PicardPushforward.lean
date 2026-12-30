import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem push_mem_Pm {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (s : ConstantPreservingAut₃ Ω F)
    (hs : ∀ c, ∃ c', s.σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O)) (ht : s.σ M.t = M.t) :
    ∀ x ∈ M.SameComponentClasses, Pic.push s x ∈ M.SameComponentClasses := by
  intro x hx
  have he := preservesIntegralConstants_of_kAut b M.t s hs ht
  have hle : (M.SameComponentClasses).map (Pic.push s) ≤ M.SameComponentClasses := by
    rw [GaussModel.SameComponentClasses, AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨y, ⟨Q, Q', w, w', hw, hw', hQ, hQ', hww, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := exists_index_mem_V_iff_symm M he w.1
    have hj' : ∀ z, z ∈ M.V j ↔ s.σ.symm z ∈ M.V w'.1 := by rw [← hww]; exact hj
    exact AddSubgroup.subset_closure ⟨_, _, _, _, gd_discTransport M he w j hj hw, gd_discTransport M he w' j hj' hw',
      ov_push_discTransport M s he w j hj Q hQ, ov_push_discTransport M s he w' j hj' Q' hQ', rfl, push_df s Q Q'⟩
  exact hle ⟨x, hx, rfl⟩

end PadicSections.G.LocalCurveModels
