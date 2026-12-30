import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.SatakeUniqueness
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD lf)
open Matrix

open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison

theorem main (hWDa : ArtinGalois.EL.WDa) (hWDb : ArtinGalois.EL.WDb) (hWDd : ArtinGalois.EL.WDd) (hR1 : ArtinGalois.EL.R1) (hAbs : ArtinGalois.IdeleNormCharacters.NormPowerCharacterExists) :
    ArtinGalois.LocalConstantReductions.NSwap0 := by
  intro hLoc hM hB hO hDeepLevelStatement hFG hFS hSmallParameterNoCommonPole hE22
  intro a ε r hL F _ _ τ φ S D m c hτφ hS hunr
  obtain ⟨C, M, hTC, hSt⟩ := deep_bound hL hM φ S D m c
  obtain ⟨η, hη1, hηS, hηdeep⟩ := hDeepLevelStatement F S M
  have hNP := hB.nearPar a ε r hL F τ φ hτφ
  obtain ⟨τs, hτsS, hτsN, -⟩ := hNP.2.2.2
  have hτs : OfForm r τs φ := hNP.1 τs hτsS hτsN
  obtain ⟨τ', hτ'S, -, hτ'AE⟩ := (hB.tw F).1 τs η hτsS hηS hη1
  have hOE := hO.1 a ε r hL F F
  obtain ⟨cη, hcη0⟩ := (hM.comp a ε r hL F (single η) (fun _ => hηS)).1
  have hηc : OfForm r η cη := (hOE.2.2.2.2.2 η cη).mp hcη0
  obtain ⟨φ', hφ'⟩ := (hOE.1 φ cη).1
  have hτ' : OfForm r τ' φ' := (hM.compTw a ε r hL F τs τ' φ φ' hτs hτ'S).2 η cη hη1 hηc hφ' hτ'AE
  have hφ1 : η.φ 1 ≠ 0 := by
    intro h0
    obtain ⟨v0, hv0⟩ := hS
    obtain ⟨u, -, hu⟩ := hηdeep v0 hv0
    apply hu
    obtain ⟨w, hw⟩ := (hL.1 (lf v0)).1 u
    have := (hM.compOne a ε r hL F η cη hη1 hηc).1 v0 w 1
    rw [one_mul, h0, mul_zero, hw] at this
    rw [this, h0]
  refine ⟨τ', η, φ', hη1, hηS, ?_, hτ', ?_⟩
  · filter_upwards [hτ'AE, hτsN] with v h1 h2
    intro m hm
    rw [h1 m hm]; simp only [Pi.mul_apply]; rw [h2 m hm]
  intro A X θ ζ ζ' hA hAX hXθ hsθ hdθ hfθ hθm hCθ hζ hζ'
  have hθX := near_symm hXθ
  obtain ⟨aθ, haθ⟩ := (hOE.1 θ θ).2.2.2.1
  obtain ⟨aX, haX⟩ := (hOE.1 X X).2.2.2.1
  have hOK := hO.2.1 a ε r hL F F
  have hn : θ.n = X.n := ((hOK.2.2.2.2.2 θ X aθ aX haθ haX).mp hθX).1
  have hsX : Small X := hM.small a ε r hL F A X hA hAX
  have hcompX := (hM.comp a ε r hL F A hA.2).2 X hAX
  have hdX : HasAutomorphicDeterminant r X := hcompX.2.2.1
  have hfX : Functional ε r X := (hFS a ε r hL F F A A X X X hA hA hAX hAX).1
  have hpθ : Poly θ := (hOK.2.2.2.2.1 θ θ).2.2 hsθ
  have hγ : GamEq ε r θ X := hFG a ε r hL F θ X hθX hfθ hfX hpθ
  have h22 := hE22 a ε r hL F θ X hθX hdθ hdX hγ
  have hζT : IsTensorFamily₃ θ φ' ζ := ((hOE.2.2.1 φ' θ ζ ζ).1 hζ).2
  have hζ'T : IsTensorFamily₃ X φ' ζ' := ((hOE.2.2.1 φ' X ζ' ζ').1 hζ').2
  obtain ⟨ψ0, hψ0⟩ := (hOE.1 φ θ).1
  obtain ⟨ψ0', hψ0'⟩ := (hOE.1 φ X).1
  obtain ⟨θd, hθd⟩ := (hOE.1 θ θ).2.1
  obtain ⟨Xd, hXd⟩ := (hOE.1 X X).2.1
  obtain ⟨φ'd, hφ'd⟩ := (hOE.1 φ' φ').2.1
  have hFE := (hO.2.2.2.2 a ε r hL F F).2.2.2
  have hchar := fun v => eta_char hL hM hR1 η hη1 cη hηc hφ1 v
  have hin : ∀ v ∈ S, ∀ (ζd ζ'd : Fam F), Dual ζ ζd → Dual ζ' ζ'd → ∀ (D' : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W),
      LocalCorrespondence.LF.deg Φ = -1 → (ζ.fin v).inv = ⊥ ∧ (ζ'.fin v).inv = ⊥ ∧ ∀ s, (ζ.fin v).WeilDeligneLFactorInv Φ s = (ζ'.fin v).WeilDeligneLFactorInv Φ s ∧
        (ζ.fin v).eps ε Φ D'.ψ s = (ζ'.fin v).eps ε Φ D'.ψ s ∧ (ζd.fin v).WeilDeligneLFactorInv Φ s = (ζ'd.fin v).WeilDeligneLFactorInv Φ s := by
    intro v hv ζd ζ'd hζd hζ'd D' Φ hΦ
    obtain ⟨hc1, χ, hχc, -, hχl, hχ⟩ := hchar v
    have hl0 : ψ0.n = φ.n * θ.n := ((hψ0.1 v).1)
    have hSt' := hSt v hv θ.n hθm
    rw [← hl0] at hSt'
    obtain ⟨u, hu1, hu2⟩ := hηdeep v hv
    refine fam_in (r := r) hWDa hWDb v (hWDd a ε r hL (lf v)) (hL.1 (lf v)).1 (hLoc.1 a ε r hL (lf v)) φ θ X φ' cη ψ0 ψ0'
      ζ ζ' θd Xd ζd ζ'd (D v) C M m c hψ0 hψ0' hn hφ' hζT hζ'T hζd hζ'd hθd hXd (hTC v hv) hSt' hθm (hCθ v hv)
      (hsθ.1 v) (hsX.1 v) ((h22.1 v).1) ((h22.1 v).2.2) hc1 χ hχc hχ ⟨u, hu1, ?_⟩ D' Φ hΦ
    intro h1; apply hu2
    have := hχl u; rw [h1, Units.val_one] at this
    unfold ArtinGalois.EL.loc at this
    rw [eq_div_iff hφ1, one_mul] at this
    exact this.symm
  have hout : ∀ v ∉ S, ∀ (ζd ζ'd : Fam F), Dual ζ ζd → Dual ζ' ζ'd → ∀ (D' : LocalCorrespondence.Ms (lf v)) (Φ : (lf v).W),
      LocalCorrespondence.LF.deg Φ = -1 → ∀ s, (ζ.fin v).WeilDeligneLFactorInv Φ s = (ζ'.fin v).WeilDeligneLFactorInv Φ s ∧
        (ζ.fin v).eps ε Φ D'.ψ s = (ζ'.fin v).eps ε Φ D'.ψ s ∧ (ζd.fin v).WeilDeligneLFactorInv Φ s = (ζ'd.fin v).WeilDeligneLFactorInv Φ s := by
    intro v hv ζd ζ'd hζd hζ'd D' Φ hΦ s
    obtain ⟨hc1, χ, hχc, hχu, -, hχ⟩ := hchar v
    exact fam_out hL.1 hL.2.1 hWDa hWDb v (hWDd a ε r hL (lf v)) φ θ X φ' cη ζ ζ' θd Xd φ'd ζd ζ'd (hunr v hv) hφ'
      hζT hζ'T hθd hXd hφ'd (hFE θ φ' ζ θd φ'd ζd hθd hφ'd hζd hζT) (hFE X φ' ζ' Xd φ'd ζ'd hXd hφ'd hζ'd hζ'T)
      (hsθ.1 v) (hsX.1 v) ((h22.1 v).2.2) hc1 χ hχc hχu hχ D' Φ hΦ s
  obtain ⟨ζd0, hζd0⟩ := (hOE.1 ζ ζ).2.1
  obtain ⟨ζ'd0, hζ'd0⟩ := (hOE.1 ζ' ζ').2.1
  have hFrob : ∀ v : RamanujanSelberg.Pl F, ∃ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 := fun v => (hM.llc.2.1.1 (lf v)).2.2
  refine ⟨fun hN => ?_, fun v hv => ?_, ?_⟩
  · refine nice_transfer ζ ζ' ?_ ?_ ?_ (hOE.1 ζ' ζ').2.1 hN
    · funext w hw
      rw [hζT.2.1 w hw, hζ'T.2.1 w hw, h22.2.1 w hw (hsθ.2.1 w hw) (hsX.2.1 w hw)]
    · funext w hw
      rw [hζT.2.2 w hw, hζ'T.2.2 w hw, h22.2.2 w hw (hsθ.2.2 w hw) (hsX.2.2 w hw)]
    · intro D' Φ ζd ζ'd hD' hΦ hζd hζ'd v s
      by_cases hv : v ∈ S
      · exact (hin v hv ζd ζ'd hζd hζ'd (D' v) (Φ v) (hΦ v)).2.2 s
      · exact hout v hv ζd ζ'd hζd hζ'd (D' v) (Φ v) (hΦ v) s
  · obtain ⟨Φ, hΦ⟩ := hFrob v
    exact (hin v hv ζd0 ζ'd0 hζd0 hζ'd0 (D v) Φ hΦ).1
  · obtain ⟨v0, hv0⟩ := hS
    obtain ⟨Φ, hΦ⟩ := hFrob v0
    exact fam_part3 hL hM hB hO hAbs hR1 v0 τ' hτ'S φ' hτ' A X hA hAX ζ' hζ'T
      (hin v0 hv0 ζd0 ζ'd0 hζd0 hζ'd0 (D v0) Φ hΦ).2.1
