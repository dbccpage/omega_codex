import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G.LtL_MC_A
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem ext_hom (S : Set F) (hS : IntermediateField.adjoin Ω S = ⊤) (f g : F →+* F)
    (h1 : ∀ c, f (algebraMap Ω F c) = g (algebraMap Ω F c)) (h2 : ∀ x ∈ S, f x = g x) : f = g := by
  let E : IntermediateField Ω F := { RingHom.eqLocusField f g with algebraMap_mem' := h1 }
  have hle : IntermediateField.adjoin Ω S ≤ E := IntermediateField.adjoin_le_iff.2 h2
  ext x
  have hx : x ∈ E := hle (hS ▸ IntermediateField.mem_top)
  exact hx

theorem ext_equiv (S : Set F) (hS : IntermediateField.adjoin Ω S = ⊤) (a b : F ≃+* F)
    (h1 : ∀ c, a (algebraMap Ω F c) = b (algebraMap Ω F c)) (h2 : ∀ x ∈ S, a x = b x) : a = b := by
  have := ext_hom S hS a.toRingHom b.toRingHom h1 h2
  ext x
  exact congrArg (fun f : F →+* F => f x) this

theorem aut_algebraMap_eq_of_trivial_on_constants {s : ConstantPreservingAut₃ Ω F} (h : OnK s 1) (c : Ω) : s.σ (algebraMap Ω F c) = algebraMap Ω F c := by
  have := h c
  simpa using this

end PadicSections.G.LtL_MC_A
