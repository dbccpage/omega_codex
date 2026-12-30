import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConjugateCorrespondence.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ConjugateCorrespondence.Part04
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackExistence
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G.ConjugateCorrespondenceExistence
open PadicSections.B PadicSections.G.ZarhinThetaJacobians

variable {Ω F E : Type} [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E]

theorem exists_Ph (b : F →ₐ[Ω] E) (D' : HDiv Ω E) : ∃ D'' : HDiv Ω F, IsDivisorPushforward b D' D'' := by
  let f : HPlace Ω E → HDiv Ω F := fun W =>
    if h : ∃ V : HPlace Ω F, W.1.comap b.toRingHom = V.1 then Finsupp.single h.choose 1 else 0
  refine ⟨D'.sum (fun W n => n • f W), fun V => ?_⟩
  rw [Finsupp.sum_apply]
  apply Finsupp.sum_congr
  intro W _
  by_cases h1 : ∃ V' : HPlace Ω F, W.1.comap b.toRingHom = V'.1
  · have hf : f W = Finsupp.single h1.choose 1 := dif_pos h1
    rw [hf, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h2 : W.1.comap b.toRingHom = V.1
    · have : h1.choose = V := Subtype.ext (h1.choose_spec.symm.trans h2)
      rw [if_pos this, if_pos h2, smul_eq_mul, mul_one]
    · have : h1.choose ≠ V := fun h => h2 (h ▸ h1.choose_spec)
      rw [if_neg this, if_neg h2, smul_zero]
  · have hf : f W = 0 := dif_neg h1
    rw [hf, smul_zero, Finsupp.coe_zero, Pi.zero_apply, if_neg (fun h => h1 ⟨V, h⟩)]

theorem push_mk (s : ConstantPreservingAut₃ Ω F) (D : HDiv Ω F) :
    Pic.push s (QuotientAddGroup.mk D : Pic Ω F) = QuotientAddGroup.mk (HDiv.push s D) := rfl

end PadicSections.G.ConjugateCorrespondenceExistence

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.ArtinSchreierPicard PadicSections.G.ConjugateCorrespondencePush PadicSections.G.CorrespondenceAutomorphismExtension PadicSections.G.ConjugateCorrespondenceExistence

theorem conjugateCorrespondence_holds : CorrespondenceStatementC := by
  intro Ω F F' _ _ _ _ _ _ _ φ hF hF' hCr
  obtain ⟨n, L, fL, aL, hL, p, q, c, hφ⟩ := hCr
  choose Ji Ji' hJ using fun i => ext_aut hF hF' (hL i) (p i) (q i)
  refine ⟨Finset.univ.biUnion Ji, Finset.univ.biUnion Ji', ?_⟩
  intro g s s' hs hs' hJs hJs' x
  choose si hsp hsq using fun i => hJ i g s s' hs hs'
    (fun z hz => hJs z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))
    (fun z hz => hJs' z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    choose D' hD' using fun i => exists_divisor_pullback Ω F (L i) hF (hL i) (p i) D
    choose D'' hD'' using fun i => exists_Ph (q i) (D' i)
    have h1 := hφ D D' D'' (fun i => ⟨hD' i, hD'' i⟩)
    have h2 := hφ (HDiv.push s D) (fun i => HDiv.push (si i) (D' i)) (fun i => HDiv.push s' (D'' i))
      (fun i => ⟨pu_push_push (p i) s (si i) (hsp i) (hD' i), divisor_correspondence_push_of_compatible (q i) s' (si i) (hsq i) (hD'' i)⟩)
    rw [push_mk, h2, h1, push_mk, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]

end PadicSections.G.LocalCurveModels
