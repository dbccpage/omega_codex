import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.PowerIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.FrameDefs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.TwistFrame₂ PadicSections.G.FrobeniusPowerFrame PadicSections.G.FrobeniusPowerStatements PadicSections.G.FrobeniusPowerBijection PadicSections.G.FrobeniusExponentFrame

theorem levelFrameSecondProperty_of_clauses (hMdE : MdE) (hEx2 : CurveMapExistence) (hGnB : GnB) (hTwQ : TwQ) (hFrobeniusPowerModelMapExists : FrobeniusPowerModelMapUpToPowExists) (hI1Q : PowerFrameMapProperty)
    (hAcD : FrobeniusPowerFrameAutomorphismClause) (hLcD : FrobeniusPowerFrameLevelClause) : LevelFrameSecondProperty := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN 𝓕 h𝓕 i
  have hp : p.Prime := Fact.out
  have : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨hM, hJd, hT0, hT, hT8, hCz, hPw, hPwK, hZt, hTl, hc0, hn, hDns, hZle, hZm, hMor, hI1⟩,
    -, -⟩ := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  have hF : B.IsFunField k 𝓕.Z := hZm.1
  have hF' : B.IsFunField k (FrobeniusPowerField 𝒯 p i 𝓕.Z) :=
    (PadicSections.G.FunctionFieldTransport.isFun_iff (eQ 𝒯 p i 𝓕.Z) _ (heQ 𝒯 p i 𝓕.Z)).1 hF
  have hg : B.IsGenus k 𝓕.Z 𝓕.Zm.C.g := hGnB p k Ω hp hU2 𝓕.Z 𝓕.Zm hZm
  have hg' : B.IsGenus k (FrobeniusPowerField 𝒯 p i 𝓕.Z) 𝓕.Zm.C.g :=
    (PadicSections.G.GenusTransportEquiv.genus_iff (eQ 𝒯 p i 𝓕.Z) _ (heQ 𝒯 p i 𝓕.Z) _).1 hg
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  obtain ⟨Zm', hZm'⟩ := hMdE p k Ω hp hU2 (FrobeniusPowerField 𝒯 p i 𝓕.Z) hF' 𝓕.Zm.C.g hg' hMd0.2.2.1
  have hMd0' : Zm'.C.IsCurveModel := hZm'.2.1.1
  obtain ⟨J, hJu, hMp, hPu, -, -⟩ := hEx2 p k Ω hp hU2 Zm'.C 𝓕.Zm.C hMd0' hMd0 Zm'.C.g 𝓕.Zm.C.g
    (FrobeniusPowerField 𝒯 p i 𝓕.Z) 𝓕.Z hF' hF Zm'.j Zm'.e 𝓕.Zm.j 𝓕.Zm.e hZm'.2.2 hZm.2.2
    (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z))
  have hJ := (hJu J).2 rfl
  have hTw := hTwQ p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 i Zm' hZm' J hJ
  obtain ⟨e, π₂, hMor2, hrel⟩ := hFrobeniusPowerModelMapExists p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 i Zm' hZm' J hJ hTw
  refine ⟨frobeniusExponentFrameOfModel p i e 𝓕 Zm' π₂, rfl, ?_, J, hTw⟩
  refine (frame_ok_iff_clauses p _).2 ⟨⟨hM, hJd, hT0, hT, hT8, hCz, hPw, hPwK, hZt, hTl, hc0, ?_, hDns, ?_, hZm',
    hMor2, ?_⟩, hAcD p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 i Zm' hZm' J hJ hMp hTw e π₂ hMor2 hrel,
    hLcD p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 i Zm' hZm' J hJ hMp hTw hPu e π₂ hMor2 hrel⟩
  · exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hn
  · exact (frobeniusPowerField_le 𝒯 p i 𝓕.Z).trans hZle
  · exact hI1Q p k Ω hp hU2 Zm'.C 𝓕.Zm.C hMd0' hMd0 i J hTw 𝓕.T 𝓕.π' π₂ e hI1 hrel

end PadicSections.G.Mv
