import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinGlobalization.IntegerCombinations
set_option autoImplicit false
open NumberField
open scoped Classical
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.e_glob
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem good_ind {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hLLC : LocalCorrespondence.LLC) (hKr : ArtinGalois.LocalGlobalisation.KrasnerGlobalisation)
    (hHk : ArtinGalois.LocalGlobalisation.HkExt) (hCFT : GlobalClassFieldTheory₂) (hC1 : CompOne) (hX : OpsEx) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) {F : Fld} [NumberField F]
    (v : RamanujanSelberg.Pl F) (H : Subgroup (lf v).W) (μ : H →* ℂˣ) (hHo : IsOpen (H : Set (lf v).W)) (hidx : 0 < H.index)
    (hker : IsOpen {w : (lf v).W | ∃ h : w ∈ H, μ ⟨w, h⟩ = 1}) (hfin : ∃ m : ℕ, 0 < m ∧ ∀ h, μ h ^ m = 1) :
    ∃ (y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext (lf v) y) (m d : ℕ) (U : WD y m) (T : WD (lf v) d), (∀ w, w ∈ H ↔ ∃ w', e.Im w' w) ∧
      m = 1 ∧ (∀ w' w (h : w ∈ H), e.Im w' w → U.tr w' = μ ⟨w, h⟩) ∧ WD.IsInd (fun _ : Unit => e) (fun _ => U) T ∧
      Good v T.tr := by
  obtain ⟨K, _, h, u, e, ⟨hu, hov, huniq⟩, hIm, hopen⟩ := hKr F v H hHo hidx
  let _ : Algebra F K := ArtinGalois.Top.alg h
  have hSan := hLLC.2.1.2.1 (lf v) (lf u) e
  let f : (lf u).W → (lf v).W := fun w' => (hSan w').exists.choose
  have hf : ∀ w', e.Im w' (f w') := fun w' => (hSan w').exists.choose_spec
  have hfu : ∀ w' w, e.Im w' w → w = f w' := fun w' w hw => (hSan w').unique hw (hf w')
  have hfH : ∀ w', f w' ∈ H := fun w' => (hIm _).2 ⟨w', hf w'⟩
  have hf1 : f 1 = 1 := (hfu 1 1 (fun z => rfl)).symm
  have hfm : ∀ x y, f (x * y) = f x * f y := fun x y => (hfu _ _ (fun z => by
    show e.b ((f x).1.1 ((f y).1.1 z)) = x.1.1 (y.1.1 (e.b z))
    rw [hf x, hf y])).symm
  let μ' : (lf u).W →* ℂˣ :=
    { toFun := fun w' => μ ⟨f w', hfH w'⟩
      map_one' := by
        show μ ⟨f 1, hfH 1⟩ = 1
        rw [show (⟨f 1, hfH 1⟩ : H) = 1 from Subtype.ext hf1]
        exact μ.map_one
      map_mul' := fun x y => by
        show μ ⟨f (x * y), hfH _⟩ = μ ⟨f x, hfH x⟩ * μ ⟨f y, hfH y⟩
        rw [show (⟨f (x * y), hfH _⟩ : H) = ⟨f x, hfH x⟩ * ⟨f y, hfH y⟩ from
          Subtype.ext ((hfm x y).trans (H.coe_mul ⟨f x, hfH x⟩ ⟨f y, hfH y⟩).symm)]
        exact μ.map_mul _ _ }
  have hker' : IsOpen {w' | μ' w' = 1} := by
    have e0 : {w' | μ' w' = 1} = {w' | ∃ w ∈ {w : (lf v).W | ∃ h : w ∈ H, μ ⟨w, h⟩ = 1}, e.Im w' w} := by
      ext w'
      constructor
      · intro hw
        exact ⟨f w', ⟨hfH w', hw⟩, hf w'⟩
      · rintro ⟨w, ⟨hwH, hw1⟩, hIw⟩
        have := hfu w' w hIw
        subst this
        exact hw1
    rw [e0]
    exact hopen _ hker
  have hfin' : ∃ m : ℕ, 0 < m ∧ ∀ w, μ' w ^ m = 1 := by
    obtain ⟨m, hm, hp⟩ := hfin
    exact ⟨m, hm, fun w => hp _⟩
  obtain ⟨χ, hn1, -, ⟨M, hM, hpow⟩, h1, hloc⟩ := hHk K u μ' hker' hfin'
  obtain ⟨ρ, hρ, hArt⟩ := (hCFT K).2 χ M hn1 hM hpow
  obtain ⟨c, hcA, hcF⟩ := hArt a ε r hL
  obtain ⟨θ, hθ⟩ := (hX a ε r hL F K).2.1 c
  obtain ⟨ρ₀, hρ₀, hθA, -⟩ := hAI F K h 1 ρ c θ hρ hcA hθ
  have hcn : c.n = 1 := by
    obtain ⟨hfn, -⟩ := hcF
    exact hfn.symm.trans hn1
  refine ⟨lf u, e, c.n, θ.n, c.fin u, θ.fin v, hIm, hcn, fun w' w hw hI => ?_, ?_, ?_⟩
  · have hw' : w = f w' := hfu w' w hI
    subst hw'
    have e1 := (hC1 a ε r hL K χ c hn1 hcF).1 u w' 1
    rw [one_mul, hloc a hL.1 w'] at e1
    have e2 := mul_right_cancel₀ h1 e1
    show ((c.fin u).ρ w').trace = _
    rw [tr_eq_det hcn, ← e2]
    rfl
  · exact hθ.1 v Unit ⟨fun _ => ⟨u, hu⟩, fun _ => (), fun _ => rfl, fun x => Subtype.ext (huniq x.1 x.2).symm⟩
      (fun _ => e) (fun _ => hov)
  · refine ⟨θ.n, 0, ρ₀, ArtinGaloisProofs.TrivialFamilyDeterminant.one 0, θ, ArtinGaloisProofs.TrivialFamilyDeterminant.trivialFamily F 0, hρ₀, ArtinGaloisProofs.TrivialFamilyDeterminant.artinRep_one F 0, hθA,
      ArtinGaloisProofs.TrivialFamilyDeterminant.ofArtin_one_trivialFamily F 0, ?_⟩
    rw [show ((ArtinGaloisProofs.TrivialFamilyDeterminant.trivialFamily F 0).fin v).tr = 0 from funext fun w => Matrix.trace_fin_zero _, add_zero]

end ArtinGaloisProofs.e_glob
