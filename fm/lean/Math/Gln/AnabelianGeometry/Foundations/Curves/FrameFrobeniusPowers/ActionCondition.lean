import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.FrameDefs
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.PlaceBelowPush
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

noncomputable section

open Classical

namespace PadicSections.G.RestrictionBijective₂

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂ PadicSections.G.FrobeniusPowerFrame PadicSections.G.FrobeniusExponentFrame PadicSections.G.RestrictionUnderPush

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem actionRestriction_bijective (𝒯 : T2 K k) (Z : IntermediateField k 𝒯.T) (g : 𝒯.Pg)
    (hm : ∀ z ∈ Z, 𝒯.ρ g z ∈ Z) (hm' : ∀ z ∈ Z, 𝒯.ρ g⁻¹ z ∈ Z)
    (hk : ∀ c : k, 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c) :
    Function.Bijective (actionRestriction 𝒯 Z g hm hk) := by
  refine ⟨(actionRestriction 𝒯 Z g hm hk).toRingHom.injective, fun w => ⟨⟨𝒯.ρ g⁻¹ w.1, hm' _ w.2⟩, ?_⟩⟩
  apply Subtype.ext
  change 𝒯.ρ g (𝒯.ρ g⁻¹ w.1) = w.1
  have h := map_mul 𝒯.ρ g g⁻¹
  rw [mul_inv_cancel, map_one] at h
  exact (congrArg (fun e : RingAut 𝒯.T => e (w.1 : 𝒯.T)) h).symm

theorem frobeniusPowerFrameAutomorphismClause_of_hypotheses (hEx2 : CurveMapExistence) (hMp0 : FunctionFieldMapProperties) (hTwP : TwP) : FrobeniusPowerFrameAutomorphismClause := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ _ N hN 𝓕 h𝓕 i Zm' hZm' J hJ hMp hTw
    e π₂ hMor2 hrel g hg
  have hp : p.Prime := Fact.out
  obtain ⟨⟨-, hJd, -, -, -, -, -, -, -, -, -, -, -, -, hZm, -, -⟩, hAC, -⟩ := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hMd0' : Zm'.C.IsCurveModel := hZm'.2.1.1
  have hF : B.IsFunField k 𝓕.Z := hZm.1
  have hF' : B.IsFunField k (FrobeniusPowerField 𝒯 p i 𝓕.Z) := hZm'.1
  have hker : ∀ h ∈ 𝒯.d.ker, ∀ c : k, 𝒯.ρ h (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c := by
    intro h hh c
    rw [h𝒯.1.1 h c, (MonoidHom.mem_ker).1 hh]; rfl
  have hmem : ∀ h ∈ 𝒯.d.ker, ∀ z ∈ 𝓕.Z, 𝒯.ρ h z ∈ 𝓕.Z := by
    intro h hh z hz
    have hAh := hAC h hh
    obtain ⟨_, _, _, _, _, hz2, _⟩ := hAh
    obtain ⟨z₁, hz₁, -⟩ := hz2 ⟨z, hz⟩
    rw [← hz₁]; exact z₁.2
  have hmemq : ∀ h ∈ 𝒯.d.ker, ∀ z ∈ FrobeniusPowerField 𝒯 p i 𝓕.Z, 𝒯.ρ h z ∈ FrobeniusPowerField 𝒯 p i 𝓕.Z := by
    rintro h hh _ ⟨w, hw, rfl⟩
    exact ⟨𝒯.ρ h w, hmem h hh w hw, (map_pow _ _ _).symm⟩
  have hg' : g⁻¹ ∈ 𝒯.d.ker := inv_mem hg
  obtain ⟨γ, hγ, γ', hγ', h1, h2, h3⟩ := hAC g hg
  set sO := actionRestriction 𝒯 𝓕.Z g (hmem g hg) (hker g hg)
  set sQ := actionRestriction 𝒯 (FrobeniusPowerField 𝒯 p i 𝓕.Z) g (hmemq g hg) (hker g hg)
  have hsb : Function.Bijective sQ :=
    actionRestriction_bijective 𝒯 (FrobeniusPowerField 𝒯 p i 𝓕.Z) g (hmemq g hg) (hmemq g⁻¹ hg') (hker g hg)
  obtain ⟨J₂, hJ₂u, -, -, -, hJ₂b⟩ := hEx2 p k Ω hp hU2 Zm'.C Zm'.C hMd0' hMd0' Zm'.C.g Zm'.C.g
    (FrobeniusPowerField 𝒯 p i 𝓕.Z) (FrobeniusPowerField 𝒯 p i 𝓕.Z) hF' hF' Zm'.j Zm'.e Zm'.j Zm'.e hZm'.2.2 hZm'.2.2 sQ
  have hJ₂ : (J₂ : Zm'.C.F →+* Zm'.C.F).comp Zm'.j = Zm'.j.comp (sQ : _ →+* _) := (hJ₂u J₂).2 rfl
  set γ'' : Zm'.C.F ≃ₐ[Ω] Zm'.C.F := AlgEquiv.ofBijective J₂ (hJ₂b hsb)
  have hγ''j : ∀ z, γ'' (Zm'.j z) = Zm'.j (sQ z) := fun z => congrArg (fun f => f z) hJ₂
  obtain ⟨J₃, hJ₃u, -⟩ := hEx2 p k Ω hp hU2 Zm'.C 𝓕.Zm.C hMd0' hMd0 Zm'.C.g 𝓕.Zm.C.g
    (FrobeniusPowerField 𝒯 p i 𝓕.Z) 𝓕.Z hF' hF Zm'.j Zm'.e 𝓕.Zm.j 𝓕.Zm.e hZm'.2.2 hZm.2.2
    ((IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z)).comp sQ)
  have hγ'j : ∀ z : 𝓕.Z, γ' (𝓕.Zm.j z) = 𝓕.Zm.j (sO z) := by
    intro z
    obtain ⟨z₁, hz₁, hz₂⟩ := h2 z
    rw [hz₂]; congr 1; exact Subtype.ext hz₁
  have hJz : ∀ z, J (Zm'.j z) = 𝓕.Zm.j (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) z) :=
    fun z => congrArg (fun f => f z) hJ
  have hA : (J.comp γ''.toAlgHom) = J₃ := by
    apply (hJ₃u _).1
    ext z
    change J (γ'' (Zm'.j z)) = 𝓕.Zm.j (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) (sQ z))
    rw [hγ''j, hJz]
  have hB : (γ'.toAlgHom.comp J) = J₃ := by
    apply (hJ₃u _).1
    ext z
    change γ' (J (Zm'.j z)) = 𝓕.Zm.j (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) (sQ z))
    rw [hJz, hγ'j]
    rfl
  have hc : ∀ f, γ' (J f) = J (γ'' f) := fun f => by
    have := congrArg (fun u : Zm'.C.F →ₐ[Ω] 𝓕.Zm.C.F => u f) (hB.trans hA.symm)
    exact this
  have hFL : Zm'.C.FunctionSubfieldOver (k0 k k Ω) = Zm'.j.fieldRange := hZm'.2.2.2.2.1
  obtain ⟨-, hbij, -⟩ := hTwP p k Ω hp hU2 Zm'.C 𝓕.Zm.C hMd0' hMd0 i J hTw
  refine ⟨γ, hγ, γ'', ?_, h1, ?_, ?_⟩
  · intro f
    change f ∈ Zm'.C.FunctionSubfieldOver (k0 k k Ω) ↔ γ'' f ∈ Zm'.C.FunctionSubfieldOver (k0 k k Ω)
    rw [hFL]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨sQ z, (hγ''j z).symm⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := hsb.2 w
      refine ⟨z, ?_⟩
      apply γ''.injective
      rw [hγ''j, hw]
  · intro z
    exact ⟨sQ z, rfl, hγ''j z⟩
  · intro (t : Fin (𝓕.r + 1)) V V' (X : 𝓕.T₀.M) (X₁ : 𝓕.T₀.M) hX hX₁
    obtain ⟨W, rfl⟩ := hbij.2 V
    obtain ⟨W', rfl⟩ := hbij.2 V'
    have hp1 := und_push_eq_push_und hMp0 p k Ω hp hU2 Zm'.C 𝓕.Zm.C hMd0' hMd0 J hMp γ'' γ' hc
    change 𝓕.pr t (π₂ (B.HPlace.push (ka γ'') (und J W)) - π₂ (B.HPlace.push (ka γ'') (und J W'))) =
      ZarhinThetaJacobians.cl 𝓕.T₀ X₁
    change 𝓕.pr t (π₂ (und J W) - π₂ (und J W')) = ZarhinThetaJacobians.cl 𝓕.T₀ X at hX
    change ((𝓕.i X₁ : ↥(B.DegreeZeroDivisors Ω 𝓕.M.C.F)) : 𝓕.M.C.Dv) = B.HDiv.push (ka γ) (𝓕.i X : 𝓕.M.C.Dv) at hX₁
    rw [← hp1, ← hp1, hrel, hrel]
    rw [hrel, hrel, ← smul_sub, map_nsmul] at hX
    obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (𝓕.pr t (𝓕.π' W - 𝓕.π' W'))
    have hdeg : B.HDiv.push (ka γ) (𝓕.i Y : 𝓕.M.C.Dv) ∈ B.DegreeZeroDivisors Ω 𝓕.M.C.F := by
      refine (AddMonoidHom.mem_ker).2 ?_
      change B.HDiv.deg _ = 0
      rw [B.HDiv.deg_push B.placeDegreeAutInvariant_holds]
      exact (AddMonoidHom.mem_ker).1 (𝓕.i Y).2
    set Y₁ := 𝓕.i.symm ⟨_, hdeg⟩
    have hY₁ : ((𝓕.i Y₁ : ↥(B.DegreeZeroDivisors Ω 𝓕.M.C.F)) : 𝓕.M.C.Dv) = B.HDiv.push (ka γ) (𝓕.i Y : 𝓕.M.C.Dv) := by
      simp [Y₁]
    have h3' := h3 t W W' Y Y₁ hY.symm hY₁
    rw [← smul_sub, map_nsmul, h3']
    have hXY : X - p ^ e • Y ∈ 𝓕.T₀.Λ := by
      apply (QuotientAddGroup.eq_iff_sub_mem).1
      rw [QuotientAddGroup.mk_nsmul]
      change ZarhinThetaJacobians.cl 𝓕.T₀ X = p ^ e • ZarhinThetaJacobians.cl 𝓕.T₀ Y
      rw [← hX]
      change _ = p ^ e • (QuotientAddGroup.mk Y : ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T₀)
      rw [hY]
    have hP := (hJd.2.2.2.2.1 _).1 hXY
    have hP2 := B.push_mem_Prin (ka γ) hP
    have hXY₁ : X₁ - p ^ e • Y₁ ∈ 𝓕.T₀.Λ := by
      apply (hJd.2.2.2.2.1 _).2
      have e1 : ((𝓕.i (X₁ - p ^ e • Y₁) : ↥(B.DegreeZeroDivisors Ω 𝓕.M.C.F)) : 𝓕.M.C.Dv) =
          B.HDiv.push (ka γ) ((𝓕.i (X - p ^ e • Y) : ↥(B.DegreeZeroDivisors Ω 𝓕.M.C.F)) : 𝓕.M.C.Dv) := by
        simp only [map_sub, map_nsmul, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, hX₁, hY₁]
      rw [e1]; exact hP2
    symm
    rw [← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_iff_sub_mem).2 hXY₁

end PadicSections.G.RestrictionBijective₂
