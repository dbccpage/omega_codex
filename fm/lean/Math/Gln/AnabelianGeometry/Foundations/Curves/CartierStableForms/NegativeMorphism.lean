import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.MainWithJacobian
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem morphism_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (C : Cv K Ω) :
    Mor k C T (fun _ => 0) := by
  intro V y hy
  have hl : y ∈ T.Λ := (QuotientAddGroup.eq_zero_iff y).1 hy.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hT.o5c y hl]; exact bot_le
  · intro σ _
    exact ((QuotientAddGroup.eq_zero_iff _).2 ((hT.o4 σ).1 y hl)).symm
  · intro s u rd rp hs _
    exact ((QuotientAddGroup.eq_zero_iff _).2 ((hT.o8 s hs).1 y hl)).symm

theorem thetaPullbackAlongNeg_of_hypotheses (hKta : Kta) (hKtb : Ktb) (hKtd : Ktd) (hKtf : Ktf) : ThetaPullbackAlongNeg := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ a D hK
  have hπn := morphism_neg hT hπ
  obtain ⟨D'', -, e'', hv'', -⟩ := hKta p K k Ω hp hU C hC h T hT (-π) hπn a
  obtain ⟨c'', hc''⟩ := hv''
  obtain ⟨e, c, hv⟩ := hK
  obtain ⟨e₃, c₃, hv₃, -⟩ :=
    hKtd p K k Ω hp hU C hC h T hT π hπ (-π) hπn a D D'' e e'' c c'' hv hc''
  have hz : π + -π = fun _ => 0 := by funext V; simp
  have hmor0 : Mor k C T (π + -π) := by rw [hz]; exact morphism_zero hT C
  have hK0 : HasThetaPullbackDatum C T (π + -π) a (D + D'') := ⟨e₃, c₃, hv₃⟩
  have hKf : HasThetaPullbackDatum C T (π + -π) a 0 :=
    hKtf p K k Ω hp hU C hC h T hT (π + -π) hmor0 a (Or.inr ⟨0, fun V => by simp⟩)
  have hP : D + D'' - 0 ∈ B.Prin Ω C.F :=
    ((hKtb p K k Ω hp hU C hC h T hT (π + -π) hmor0 a (D + D'') hK0).2 0).1 hKf
  refine ((hKtb p K k Ω hp hU C hC h T hT (-π) hπn a D'' ⟨e'', c'', hc''⟩).2 (-D)).2 ?_
  have e1 : D'' - -D = D + D'' - 0 := by abel
  rw [e1]
  exact hP

end PadicSections.G.Mv
