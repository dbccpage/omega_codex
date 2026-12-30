import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part02
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.KodairaSpencerVanishing
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem covH1_of_covZ2_raX (hPair0 : Pair0) (hTwE : FrobeniusTwistExistence) (hTwC : TwistedCurveStatement) (hTwP : TwP) (hCst : Cst)
    (hKd0 : CoverDifferentialsFirstProperty) (hDe : DerivationStatement) (hCurveDifferentialProperty : CurveDifferentialProperty) (hSrA : SrA) (hSrB : SrB) (hAu0 : CurveAutomorphismProperties)
    (hCa0 : CartierOperatorStatement) (hZ : TameCoverKodairaSpencerZeroEach) (hRa : RaX) (hGpT : GenericPlaceOverFrobeniusTwist) : CartierStableSubspaceExists := by
  intro p k Ω _ _ _ hp hU l _ hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ C' hC2 L F₁ D ks hSL hFm hD hKs hJac hMo G G' _ _ _ _ φ Cm Cm' j j' ρ ρ' χ s v X₀ P X hφ hG' hCm hCm' hCov hCov' hs ho hX₀ hKx hP hCor Δm hΔm hOd F₂ hF₂
  have hl' : l.Prime := Fact.out
  have hcardG' : ¬ p ∣ Fintype.card G' := by
    obtain ⟨a, ha⟩ := hG'
    rw [ha]
    intro h
    exact hl ((Nat.prime_dvd_prime_iff_eq hp hl').mp (hp.dvd_of_dvd_pow h)).symm
  have hcard : ¬ p ∣ Fintype.card G := by
    intro h
    have h1 : Fintype.card G ∣ Fintype.card G' := by
      have := Subgroup.card_subgroup_dvd_card φ.range
      rw [Nat.card_eq_fintype_card (α := G')] at this
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_range_of_injective hφ]
    exact hcardG' (h.trans h1)
  obtain ⟨Δm'⟩ := hDe p k k Ω hp hU Cm' hCm'.1
  have hAu : ∀ g, ρ g ∈ RationalAutomorphisms k Cm := hCov.2.2.2.1
  have hAu' : ∀ g, (ρ'.comp φ) g ∈ RationalAutomorphisms k Cm' := fun g => hCov'.2.2.2.1 (φ g)
  obtain ⟨jj, X', hP0⟩ := hPair0 p k Ω hp hU Cm hCm.1 Δm Cm' hCm'.1 Δm' P hP hCm hJac G ρ (ρ'.comp φ)
    (rm l s χ) hcard hAu hAu' hOd X hCor
  obtain ⟨⟨C₁, j₁, hC₁, hTw⟩, -⟩ := hTwE p k Ω hp hU Cm' hCm'.1 jj
  obtain ⟨C₂, j₂, j₃, ρ₁, hC₂, hTw₂, hCov₁, hcomp⟩ :=
    hTwC p k Ω hp hU C' Cm' C₁ hC2.1 hCm'.1 hC₁.1 G' j' ρ' hCov' jj j₁ hTw
  obtain ⟨-, hbij, -, -⟩ := hTwP p k Ω hp hU Cm' C₁ hCm'.1 hC₁.1 jj j₁ hTw
  obtain ⟨P₁, hP₁⟩ := hbij.2 P
  have hGp₁ := hGpT p k Ω hp hU Cm' C₁ hCm'.1 hC₁.1 jj j₁ hTw P P₁ hP hP₁
  obtain ⟨Δ₂⟩ := hDe p k k Ω hp hU C₂ hC₂
  obtain ⟨Δ₁, hΔ₁⟩ := hKd0 p k Ω hp hU C₂ C₁ hC₂ hC₁.1 Δ₂ G' hcardG' j₃ ρ₁ hCov₁
  have hMo₂ : ¬ MoC C₂ := fun h => hMo (((hCst p k Ω hp hU C' hC2.1).2 C₂ jj j₂ hC₂ hTw₂).2 h)
  obtain ⟨F₂', hF₂', hks0⟩ := (hCst p k Ω hp hU C₂ hC₂).1 L hSL hMo₂
  obtain ⟨F₃, hF₃, hvan⟩ := hZ p k Ω hp hU C₂ C₁ hC₂ hC₁.1 G' hcardG' j₃ ρ₁ hCov₁ Δ₂ Δ₁ hΔ₁ L F₂' hSL hF₂'
    (fun D' hD' => hks0 Δ₂ D' hD')
  have hAu₁ : ∀ g, (ρ₁.comp φ) g ∈ RationalAutomorphisms k C₁ := fun g => hCov₁.2.2.2.1 (φ g)
  obtain ⟨hCorX', hBne⟩ := hP0 C₁ Δ₁ j₁ P₁ (ρ₁.comp φ) hC₁.1 hTw hP₁ (fun g f => hcomp (φ g) f)
  obtain ⟨X'', hX'', hGX, hCorX''⟩ := hRa p k Ω hp hU Cm C₁ hCm.1 hC₁.1 P₁ hGp₁ G ρ (ρ₁.comp φ)
    (rm l s χ) hcard hAu hAu₁ X' hCorX'
  obtain ⟨A, hA, -⟩ := hSrA p k k Ω hp hU Cm hCm.1 Δm C₁ hC₁.1 Δ₁ P₁ hGp₁ X'' hGX
  obtain ⟨B', hB, -⟩ := hSrB p k k Ω hp hU Cm hCm.1 Δm C₁ hC₁.1 Δ₁ P₁ hGp₁ X'' hGX
  have hBne' : B' ≠ 0 := hBne X'' B' hX'' hGX hB
  obtain ⟨hPQ, hks⟩ := hCurveDifferentialProperty p k Ω hp hU Cm hCm.1 Δm C₁ hC₁.1 Δ₁ P₁ hGp₁ L F₂ F₃ hSL hF₂ hF₃ G ρ
    (ρ₁.comp φ) (rm l s χ) hcard hAu hAu₁ hOd X'' A B' hCorX'' hGX hA hB
  have hCaC₁ := hCa0 p k k Ω hp hU C₁ hC₁.1 Δ₁
  have hCam := hCa0 p k k Ω hp hU Cm hCm.1 Δm
  refine ⟨Submodule.map (Δm.FormsWithBoundedPoles 0).subtype (LinearMap.range B'), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Submodule.map_subtype_le _ _
  · intro hbot
    apply hBne'
    ext η
    have hmem : ((B' η : Δm.FormsWithBoundedPoles 0) : Cm.F) ∈ Submodule.map (Δm.FormsWithBoundedPoles 0).subtype (LinearMap.range B') :=
      ⟨B' η, ⟨η, rfl⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using hmem
  · rintro g _ ⟨_, ⟨η, rfl⟩, rfl⟩
    have hη₂ : Δ₁.sh ((ρ₁.comp φ) g) (η : C₁.F) ∈ Δ₁.FormsWithBoundedPoles 0 :=
      (hAu0 p k k Ω hp hU C₁ hC₁.1 Δ₁ _ (hAu₁ g)).1 η η.2
    refine ⟨B' ⟨_, hη₂⟩, ⟨⟨_, hη₂⟩, rfl⟩, ?_⟩
    exact hPQ.2.2.2.1 g η ⟨_, hη₂⟩ rfl
  · rintro _ ⟨_, ⟨η, rfl⟩, rfl⟩
    have hη' : Δ₁.CartierOperator p (η : C₁.F) ∈ Δ₁.FormsWithBoundedPoles 0 := hCaC₁.2.2.2.2.1 0 η (by simpa using η.2)
    refine ⟨B' ⟨_, hη'⟩, ⟨⟨_, hη'⟩, rfl⟩, ?_⟩
    exact hPQ.2.1 η ⟨_, hη'⟩ rfl
  · rintro _ ⟨_, ⟨η, rfl⟩, rfl⟩
    exact hPQ.2.2.2.2.2 η
  · rintro ks₂ hks₂ h hh _ ⟨_, ⟨η, rfl⟩, rfl⟩
    obtain ⟨ks₁, hks₁, hks₁v⟩ := hvan D hD
    have e := hks D ks₂ ks₁ hD hks₂ hks₁ ⟨h, hh⟩ η
    have hq : ((A ⟨h, hh⟩ : Δ₁.FormsWithBoundedPoles 0) : C₁.F) * (η : C₁.F) ∈ B.LSp (2 • Δ₁.K₀) := by
      have := PadicSections.G.RiemannRochSpaceMul.riemannRochSpace_mul_mem (A ⟨h, hh⟩).2 η.2
      have e2 : Δ₁.K₀ + 0 + (Δ₁.K₀ + 0) = 2 • Δ₁.K₀ := by rw [two_nsmul]; abel
      rwa [e2] at this
    rw [hks₁v _ hq] at e
    simpa using (neg_eq_zero.mp e.symm)

end PadicSections.G.Mv
