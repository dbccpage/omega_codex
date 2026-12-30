import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.TwistedLevelField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.TwistFrame₂ PadicSections.G.TwistFrameStatements

theorem frameFrobeniusTwist_of_clauses (hMdE : MdE) (hEx2 : CurveMapExistence) (hMp0 : FunctionFieldMapProperties) (hGnB : GnB) (hI : I1T) (hA : AcU)
    (hL : LcU) : FrU := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ N hN 𝓕 h𝓕
  have hp : p.Prime := Fact.out
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have hok := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  obtain ⟨⟨hM, hJd, hT0, hT, hT8, hCz, hPw, hPwK, hZt, hTl, hc0, hn, hDns, hZle, hZm, hMor, hI1⟩,
    -, -⟩ := hok
  have he : ∀ c : k, eZ 𝒯 p 𝓕.Z (algebraMap k 𝓕.Z c) =
      algebraMap k (subfieldInTwist 𝒯 p 𝓕.Z) ((frobeniusEquiv k p).symm c) := by
    intro c
    apply Subtype.ext
    change (algebraMap k 𝒯.T c) = (algebraMap k 𝒯.T) (frobenius k p ((frobeniusEquiv k p).symm c))
    rw [← frobeniusEquiv_apply, RingEquiv.apply_symm_apply]
  have hF : B.IsFunField k 𝓕.Z := hZm.1
  have hF' : B.IsFunField k (subfieldInTwist 𝒯 p 𝓕.Z) :=
    (PadicSections.G.FunctionFieldTransport.isFun_iff (eZ 𝒯 p 𝓕.Z) _ he).1 hF
  have hg : B.IsGenus k 𝓕.Z 𝓕.Zm.C.g := hGnB p k Ω hp hU2 𝓕.Z 𝓕.Zm hZm
  have hg' : B.IsGenus k (subfieldInTwist 𝒯 p 𝓕.Z) 𝓕.Zm.C.g :=
    (PadicSections.G.GenusTransportEquiv.genus_iff (eZ 𝒯 p 𝓕.Z) _ he _).1 hg
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  obtain ⟨Zm', hZm'⟩ := hMdE p k Ω hp hU2 (subfieldInTwist 𝒯 p 𝓕.Z) hF' 𝓕.Zm.C.g hg' hMd0.2.2.1
  have hMd0' : Zm'.C.IsCurveModel := hZm'.2.1.1
  obtain ⟨J, hJu, hMp, hPu, hPh, -⟩ := hEx2 p k Ω hp hU2 𝓕.Zm.C Zm'.C hMd0 hMd0' 𝓕.Zm.C.g Zm'.C.g
    𝓕.Z (subfieldInTwist 𝒯 p 𝓕.Z) hF hF' 𝓕.Zm.j 𝓕.Zm.e Zm'.j Zm'.e hZm.2.2 hZm'.2.2 (aZ 𝒯 p 𝓕.Z)
  have hJ : (J : 𝓕.Zm.C.F →+* Zm'.C.F).comp 𝓕.Zm.j = Zm'.j.comp (aZ 𝒯 p 𝓕.Z : 𝓕.Z →+* subfieldInTwist 𝒯 p 𝓕.Z) :=
    (hJu J).2 rfl
  have hTw : IsFrobeniusTwistMap k p 1 𝓕.Zm.C Zm'.C J :=
    PadicSections.G.Mv.isFrobeniusTwistMap_one hEx2 p k Ω hp hU2 𝓕.Zm.C Zm'.C hMd0 hMd0' 𝓕.Z (subfieldInTwist 𝒯 p 𝓕.Z) hF hF' 𝓕.Zm.j 𝓕.Zm.e
      Zm'.j Zm'.e hZm.2.2 hZm'.2.2 (eZ 𝒯 p 𝓕.Z) (aZ 𝒯 p 𝓕.Z) (twistedSubfield_inclusion_eq_pow 𝒯 p 𝓕.Z) J hJ
  refine ⟨twistedFrameOfModel p 𝓕 Zm' J, rfl, ?_, J, hTw⟩
  refine (frame_ok_iff_clauses p _).2 ⟨⟨hM, hJd, hT0, hT, hT8, hCz, hPw, hPwK, hZt, hTl, hc0, hn, hDns, ?_, hZm', ?_, ?_⟩,
    hA p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 Zm' hZm' J hJ hMp hTw,
    hL p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 Zm' hZm' J hJ hMp hTw hPu hPh⟩
  · intro x hx
    exact (PadicSections.G.FixedFieldEquivRestriction.mem_fixedField_twistLeft_iff 𝒯 p N x).2 (hZle hx)
  · exact (hMp0 p k k Ω hp hU2 𝓕.Zm.C Zm'.C hMd0 hMd0' J hMp).2.2.2.2.2.2 𝓕.T 𝓕.π' hMor
  · exact hI p k Ω hp hU2 𝓕.Zm.C Zm'.C hMd0 hMd0' 1 J hTw 𝓕.T 𝓕.π' hI1

end PadicSections.G.Mv
