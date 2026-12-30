import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.KummerCondition

noncomputable section

open Classical

namespace PadicSections.G.FrameFromMap

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.HomomorphismIdentity

theorem frameFromMap_of_hypotheses (hZf : JacobianGaloisAuxiliaryF) (hPuE : ZarhinThetaJacobians.PuE) (hPuP : PuP) (hEx2 : CurveMapExistence) (hKth : Kth) (hKtb : Ktb) (hMp0 : FunctionFieldMapProperties)
    (hKtd : Ktd) (hneg : ThetaPullbackAlongNeg) (hGn : PadicSections.G.ModelStatements.GnP) (hZm : PadicSections.G.ModelStatements.ZmE)
    (hRs : PadicSections.G.ModelStatements.AutomorphismRestriction₂) (hLf : PadicSections.G.ModelStatements.KernelActionLiftsToModel) (hGp : PadicSections.G.ModelStatements.GpE)
    (hUn : PadicSections.G.KummerPrimaryClasses.UnS) : PadicSections.G.MapToPowerStatements.R2b := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 T ι pr hT n₂ π hπ
  have hp : p.Prime := Fact.out
  obtain ⟨b1, b2, b3, b4, b5⟩ := hT
  obtain ⟨h1, h2, h3, h4, h5⟩ := hπ
  obtain ⟨P, hP⟩ := hGp k Ω p hp hU2 MX.C m1.2.1.1
  obtain ⟨n₀, hn₀, C₂, j, π₂, hC₂, hMp, hMor₂, hrel, hI1, hstab⟩ :=
    hZf p k Ω hp hU2 _ T b1 MX.C m1.2.1.1 π h2 P hP
      (hGn p l K k hl hK 𝒯 h𝒯 Ω hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
        MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 T ι pr ⟨b1, b2, b3, b4, b5⟩
        n₂ π ⟨h1, h2, h3, h4, h5⟩) h3
  obtain ⟨Z, hZ, jZ, eZ, hok, hcomp, hmemZ⟩ := hZm p K k 𝒯 Ω hp hU2 N MX m1 C₂ j hC₂ hMp
  set N₀ : ℤ := n₀ * n₂ * n₁ with hN₀
  have hN₀0 : N₀ ≠ 0 := mul_ne_zero (mul_ne_zero hn₀ h1) e1
  set ε : ℤ := if 0 < N₀ then 1 else -1 with hεdef
  have hε0 : ε ≠ 0 := by by_cases h : 0 < N₀ <;> simp [ε, h]
  have hεN : ((N₀.natAbs : ℕ) : ℤ) = ε * N₀ := by
    by_cases h : 0 < N₀
    · simp [ε, h, abs_of_pos h]
    · have h' : N₀ < 0 := lt_of_le_of_ne (not_lt.1 h) hN₀0
      simp [ε, h, abs_of_neg h']
  refine ⟨N₀.natAbs, Z, ⟨C₂, jZ, eZ⟩, ε • π₂, Int.natAbs_ne_zero.mpr hN₀0, hZ, hok,
    PadicSections.G.MorphismMultiples.mor_zsmul b1 hMor₂ ε, PadicSections.G.KummerPrimaryClasses.i1_zsmul hI1 ε hε0, ?_, ?_⟩
  · intro g hg
    obtain ⟨-, γ, hγ, hlift⟩ := hLf p K k Ω hp hU2 𝒯.d 𝒯.ρ' N hNn h𝒯.2.1.1 M a1 g hg
    obtain ⟨hkeep, γ₁, hγ₁, hlift₁⟩ := hLf p K k Ω hp hU2 𝒯.d 𝒯.ρ N hNn h𝒯.1.1 MX m1 g hg
    have hE : ∀ (t : Fin (r + 1)) (V V' : MX.C.CurvePlace₂),
        pr t (π (B.HPlace.push (ka γ₁) V) - π (B.HPlace.push (ka γ₁) V')) =
          JacobianPushHom a2 (ka γ) (pr t (π V - π V')) := by
      intro t V V'
      obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (pr t (π V - π V'))
      rw [h5 g hg γ hγ γ₁ hγ₁ hlift hlift₁ t V V' X (DegreeZeroDivisorPushHom i (ka γ) X) hX.symm
        (degreeZeroDivisorPushHom_spec i _ X), ← hX]
      rfl
    have hrelρ : ∀ V V' : MX.C.CurvePlace₂, π (B.HPlace.push (ka γ₁) V) - π (B.HPlace.push (ka γ₁) V') =
        PadicSections.G.InverseAutomorphismPush.re a2 (ka γ) ι pr b4 (π V - π V') := by
      intro V V'
      show _ = PadicSections.G.InverseAutomorphismPush.rm a2 (ka γ) ι pr (π V - π V')
      rw [PadicSections.G.InverseAutomorphismPush.powerAutomorphism_apply]
      conv_lhs => rw [← b4.2.2 (π (B.HPlace.push (ka γ₁) V) - π (B.HPlace.push (ka γ₁) V'))]
      exact Finset.sum_congr rfl fun t _ => congrArg (ι t) (hE t V V')
    have hst := hstab γ₁ hγ₁ _ hrelρ
    obtain ⟨γ', hγ', hjγ, hund⟩ := hRs p k Ω hp hU2 C₂ MX.C j hC₂.1 m1.2.1.1 hMp γ₁ hγ₁ hst
    refine ⟨γ, hγ, γ', hγ', hlift, ?_, ?_⟩
    · intro z
      set y : fx k 𝒯.ρ N := IntermediateField.inclusion hZ z with hy
      set y₁ : fx k 𝒯.ρ N := ⟨𝒯.ρ g y, hkeep y⟩ with hy₁
      have hj1 : γ₁ (MX.j y) = MX.j y₁ := hlift₁ y y₁ rfl
      have hjr : MX.j y₁ = j (γ' (jZ z)) := by rw [hjγ, hcomp z, ← hj1]
      have hy₁Z : (y₁ : 𝒯.T) ∈ Z := (hmemZ y₁).2 ⟨γ' (jZ z), hjr.symm⟩
      refine ⟨⟨y₁, hy₁Z⟩, rfl, ?_⟩
      apply (j : C₂.F →+* MX.C.F).injective
      show j (γ' (jZ z)) = j (jZ ⟨y₁, hy₁Z⟩)
      rw [hcomp, ← hjr]
      rfl
    · intro t V V' X X₁ hX hX₁
      obtain ⟨W, rfl⟩ := hUn p k Ω hp hU2 C₂ MX.C j hC₂.1 m1.2.1.1 hMp V
      obtain ⟨W', rfl⟩ := hUn p k Ω hp hU2 C₂ MX.C j hC₂.1 m1.2.1.1 hMp V'
      have hs : ∀ W : MX.C.CurvePlace₂, (ε • π₂) (und j W) = (ε * n₀) • π W := by
        intro W; rw [Pi.smul_apply, ← hrel W, mul_smul]
      rw [← hund, ← hund, hs, hs, ← smul_sub, map_zsmul, hE, ← map_zsmul]
      rw [hs, hs, ← smul_sub, map_zsmul] at hX
      rw [hX, degreeZeroDivisorPushHom_eq i (ka γ) X X₁ hX₁]
      rfl
  · intro hle v A D X D₀ x hA hKc hX hiX hKR
    have := PadicSections.G.KummerClassLemma.kummer_condition hPuE hPuP hEx2 hKth hKtb hMp0 hKtd hneg hp hU2 M MX m1 m2 φ hφ n₁ c u e5
      b1 ι pr b4 n₂ π h2 h4 n₀ C₂ j hC₂ hMp π₂ hMor₂ hn₀ hrel Z hZ jZ eZ hok hcomp ε hε0 v A D X D₀ x
      hA hKc hX hiX hKR
    rw [this, ← natCast_zsmul, hεN, hN₀]
    ring_nf

end PadicSections.G.FrameFromMap
