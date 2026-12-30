import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.PlaceBelowPush

noncomputable section

open Classical

namespace PadicSections.G.ActionCondition

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.TwistFrame₂ PadicSections.G.TwistFrameStatements PadicSections.G.RestrictionUnderPush

theorem twist_actionCondition_of_hypotheses (hEx2 : CurveMapExistence) (hMp0 : FunctionFieldMapProperties) : AcU := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ N hN 𝓕 h𝓕 Zm' hZm' J hJ hMp hTw g hg
  have hp : p.Prime := Fact.out
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hZm, -, -⟩, hAC, -⟩ := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hMd0' : Zm'.C.IsCurveModel := hZm'.2.1.1
  have hF : B.IsFunField k 𝓕.Z := hZm.1
  have hF' : B.IsFunField k (subfieldInTwist 𝒯 p 𝓕.Z) := hZm'.1
  have hker : ∀ h ∈ 𝒯.d.ker, ∀ c : k, 𝒯.ρ h (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c := by
    intro h hh c
    rw [h𝒯.1.1 h c, (MonoidHom.mem_ker).1 hh]; rfl
  have hmem : ∀ h ∈ 𝒯.d.ker, ∀ z ∈ 𝓕.Z, 𝒯.ρ h z ∈ 𝓕.Z := by
    intro h hh z hz
    have hAh := hAC h hh
    obtain ⟨_, _, _, _, _, hz2, _⟩ := hAh
    obtain ⟨z₁, hz₁, -⟩ := hz2 ⟨z, hz⟩
    rw [← hz₁]; exact z₁.2
  have hg' : g⁻¹ ∈ 𝒯.d.ker := inv_mem hg
  obtain ⟨γ, hγ, γ', hγ', h1, h2, h3⟩ := hAC g hg
  set sO := actionRestriction 𝒯 𝓕.Z g (hmem g hg) (hker g hg)
  set sZ := twistedActionRestriction 𝒯 p 𝓕.Z g (hmem g hg) (hker g hg)
  have hsb : Function.Bijective sZ := twistedActionRestriction_bijective 𝒯 p 𝓕.Z g (hmem g hg) (hmem g⁻¹ hg') (hker g hg)
  obtain ⟨J₂, hJ₂u, -, -, -, hJ₂b⟩ := hEx2 p k Ω hp hU2 Zm'.C Zm'.C hMd0' hMd0' Zm'.C.g Zm'.C.g
    (subfieldInTwist 𝒯 p 𝓕.Z) (subfieldInTwist 𝒯 p 𝓕.Z) hF' hF' Zm'.j Zm'.e Zm'.j Zm'.e hZm'.2.2 hZm'.2.2 sZ
  have hJ₂ : (J₂ : Zm'.C.F →+* Zm'.C.F).comp Zm'.j = Zm'.j.comp (sZ : _ →+* _) := (hJ₂u J₂).2 rfl
  set γ'' : Zm'.C.F ≃ₐ[Ω] Zm'.C.F := AlgEquiv.ofBijective J₂ (hJ₂b hsb)
  have hγ''j : ∀ z, γ'' (Zm'.j z) = Zm'.j (sZ z) := fun z => congrArg (fun f => f z) hJ₂
  obtain ⟨J₃, hJ₃u, -⟩ := hEx2 p k Ω hp hU2 𝓕.Zm.C Zm'.C hMd0 hMd0' 𝓕.Zm.C.g Zm'.C.g
    𝓕.Z (subfieldInTwist 𝒯 p 𝓕.Z) hF hF' 𝓕.Zm.j 𝓕.Zm.e Zm'.j Zm'.e hZm.2.2 hZm'.2.2 ((aZ 𝒯 p 𝓕.Z).comp sO)
  have hγ'j : ∀ z : 𝓕.Z, γ' (𝓕.Zm.j z) = 𝓕.Zm.j (sO z) := by
    intro z
    obtain ⟨z₁, hz₁, hz₂⟩ := h2 z
    rw [hz₂]; congr 1; exact Subtype.ext hz₁
  have hJz : ∀ z, J (𝓕.Zm.j z) = Zm'.j (aZ 𝒯 p 𝓕.Z z) := fun z => congrArg (fun f => f z) hJ
  have hA : (γ''.toAlgHom.comp J) = J₃ := by
    apply (hJ₃u _).1
    ext z
    change γ'' (J (𝓕.Zm.j z)) = Zm'.j (aZ 𝒯 p 𝓕.Z (sO z))
    rw [hJz, hγ''j]
    have := congrArg (fun f => f z) (aZ_comp_resO_eq_resZ_comp_aZ 𝒯 p 𝓕.Z g (hmem g hg) (hker g hg))
    simp only [AlgHom.comp_apply] at this
    rw [this]
  have hB : (J.comp γ'.toAlgHom) = J₃ := by
    apply (hJ₃u _).1
    ext z
    change J (γ' (𝓕.Zm.j z)) = Zm'.j (aZ 𝒯 p 𝓕.Z (sO z))
    rw [hγ'j, hJz]
  have hc : ∀ f, γ'' (J f) = J (γ' f) := fun f => by
    have := congrArg (fun u : 𝓕.Zm.C.F →ₐ[Ω] Zm'.C.F => u f) (hA.trans hB.symm)
    exact this
  have hFL : Zm'.C.FunctionSubfieldOver (k0 k k Ω) = Zm'.j.fieldRange := hZm'.2.2.2.2.1
  refine ⟨γ, hγ, γ'', ?_, h1, ?_, ?_⟩
  · intro f
    change f ∈ Zm'.C.FunctionSubfieldOver (k0 k k Ω) ↔ γ'' f ∈ Zm'.C.FunctionSubfieldOver (k0 k k Ω)
    rw [hFL]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨sZ z, (hγ''j z).symm⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := hsb.2 w
      refine ⟨z, ?_⟩
      apply γ''.injective
      rw [hγ''j, hw]
  · intro z
    exact ⟨sZ z, rfl, hγ''j z⟩
  · intro t V V' X X₁ hX hX₁
    have hp1 := und_push_eq_push_und hMp0 p k Ω hp hU2 𝓕.Zm.C Zm'.C hMd0 hMd0' J hMp γ' γ'' hc
    change 𝓕.pr t (𝓕.π' (und J (B.HPlace.push (ka γ'') V)) - 𝓕.π' (und J (B.HPlace.push (ka γ'') V'))) =
      ZarhinThetaJacobians.cl 𝓕.T₀ X₁
    erw [hp1 V, hp1 V']
    exact h3 t (und J V) (und J V') X X₁ hX hX₁

end PadicSections.G.ActionCondition
