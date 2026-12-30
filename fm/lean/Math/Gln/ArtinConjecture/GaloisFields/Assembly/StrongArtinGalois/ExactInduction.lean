import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.ArtinFamilySum
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StrongArtinGaloisFamilies
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem sumDatum_single {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : isobaricSumDatum (single f) = cuspFormDatum f := by
  funext v m
  show (∑ _i : Fin 1, (((RamanujanSelberg.q v : ℝ) ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * cuspFormDatum f v m) = cuspFormDatum f v m
  simp

theorem artinRep_mono {F K : Fld} (h : F ≤ K) {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) : ArtinRep K ρ := by
  have hle : DworkFamily.St.Gal K ≤ DworkFamily.St.Gal F := IntermediateField.fixingSubgroup_antitone h
  exact ⟨fun a ha b hb => hρ.1 a (hle ha) b (hle hb), hρ.2.mono hle⟩

theorem single_sum {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} (hf : Sph f.φ) : IsSum (single f) :=
  ⟨fun _ => rfl, fun _ => hf⟩

theorem exI (hM : Main) (hB : Base) (hO : Ops) (hFG : FunGam) (hFS : FunSum) (h22 : ParameterEqOfGammaFactorEq) (hEx : ExactOf)
    (h41a : StrongArtinOfHypothesis) (h41b : MonomialFactorComparison) (h52 : WeakInductionExists) (hWG : GaloisInducibilityHypothesis) (hBCG : InducibleGaloisBaseChange) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks)
    (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (hF : ArtinGalois.Top.GalQ F) (hK : ArtinGalois.Top.GalQ K) :
    letI := ArtinGalois.Top.alg h
    ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, ExI f S := by
  letI := ArtinGalois.Top.alg h
  intro f hf
  have hIF := hWG.1 F hF
  have hIK := hWG.1 K hK
  obtain ⟨S, hW⟩ := h52 F K K h h hIF hK hIK (hBCG F hF hIF) (hBCG K hK hIK) (good_of_spherical_of_galois hB hWG F hF) f hf
    (good_of_spherical_of_galois hB hWG K hK f hf)
  refine ⟨S, (hEx F K).1 f S hW ?_⟩
  intro a ε r hL
  have hSAF := sa_gal hB hWG hBCG h52 h41a F hF
  have hSAK := sa_gal hB hWG hBCG h52 h41a K hK
  have hExF := hO.1 a ε r hL F F
  have hExK := hO.1 a ε r hL F K
  have hyp150 := hO.1 a ε r hL K K
  have hKp := hO.2.1 a ε r hL F K
  have hKpF := hO.2.1 a ε r hL F F
  have hsf := single_sum hf
  have hCf := hM.comp a ε r hL K (single f) hsf.2
  obtain ⟨φ, hφ1⟩ := hCf.1
  have hφ : OfForm r f φ := (hyp150.2.2.2.2.2 f φ).1 hφ1
  obtain ⟨-, hφd, hφdet, -⟩ := hCf.2 φ hφ1
  obtain ⟨θ, hθ⟩ := hExK.2.1 φ
  have hIsS : IsSum S := (hB.dict F K).2.2.1 f S hW
  have hCS := hM.comp a ε r hL F S hIsS.2
  obtain ⟨X, hX⟩ := hCS.1
  obtain ⟨hXn, hXd, hXdet, -⟩ := hCS.2 X hX
  refine ⟨φ, θ, X, hφ, hθ, hX, ?_⟩
  have hsmφ : Small φ := hM.small a ε r hL K (single f) φ hsf hφ1
  have hθk := hKp.1 φ θ hθ
  have hsmθ : Small θ := hθk.1 hsmφ
  have hθdet : HasAutomorphicDeterminant r θ := hθk.2.1 hφdet
  have hθd : HasDat θ (ind F (cuspFormDatum f)) := by
    have := hθk.2.2.2 _ hφd
    rwa [sumDatum_single] at this
  have hsmX : Small X := hM.small a ε r hL F S X hIsS hX
  have hpX : Poly X := (hKpF.2.2.2.2.1 X X).2.2 hsmX
  have hnear : ArtinGalois.Par.Near X θ := by
    refine (hKpF.2.2.2.2.2 X θ _ _ hXd hθd).2 ⟨?_, ((hB.dict F K).1 f S hf hIsS).1 hW⟩
    obtain ⟨hfn, -⟩ := hφ
    rw [hXn, hW.2.2.1, hR.1 F K φ θ hθ, ← hfn, mul_comm]
  have hfX : Functional ε r X := (hFS a ε r hL F F S S X X X hIsS hIsS hX hX).1
  have hfθ : Functional ε r θ := (hFS a ε r hL F K (single f) (single f) φ φ φ hsf hsf hφ1 hφ1).2.2 θ hθ
  have descentField2 : GamEq ε r X θ := hFG a ε r hL F X θ hnear hfX hfθ hpX
  have h22' := h22 a ε r hL F X θ hnear hXdet hθdet descentField2
  refine ⟨h41b a ε r hL F X θ hnear hXdet hθdet ?_, ?_, ?_⟩
  · intro m ρ A φ' ψ' hρ hA hten1 hten2
    obtain ⟨T, hT, hTA⟩ := exists_ofSum_of_ofArtin hM hO hR F hSAF a ε r hL ρ A hρ hA
    have hnear' : ArtinGalois.Par.Near φ' ψ' := by
      filter_upwards [hnear] with v hv
      rw [hR.2.2.2.1 _ _ _ _ _ _ _ (hten1.1 v), hR.2.2.2.1 _ _ _ _ _ _ _ (hten2.1 v), hv]
    have hf1 : Functional ε r φ' := ((hFS a ε r hL F F S T X A φ' hIsS hT hX hTA).2.1 hten1).1
    obtain ⟨AK, hAK⟩ := (hExK.1 A A).2.2.2.2
    have hAKart : OfArtin K ρ AK := (hO.2.2.2.1 F K h m ρ).1 A AK hρ hA hAK
    obtain ⟨TK, hTK, hTKA⟩ := exists_ofSum_of_ofArtin hM hO hR K hSAK a ε r hL ρ AK (artinRep_mono h hρ) hAKart
    obtain ⟨η', hη'⟩ := (hyp150.1 AK φ).1
    have hAθ : IsTensorFamily₃ A θ ψ' := ((hExF.2.2.1 θ A ψ' ψ').1 hten2).2
    have hind : Ind η' ψ' := (hO.2.2.1 F K).1 A ψ' AK φ η' θ hAK hη' hθ hAθ
    have hf2 : Functional ε r ψ' := ((hFS a ε r hL F K TK (single f) AK φ η' hTK hsf hTKA hφ1).2.1 hη').2 ψ' hind
    have hpA : Poly A := (hKpF.2.2.2.2.1 A A).2.2 (hM.small a ε r hL F T A hT hTA)
    exact hFG a ε r hL F φ' ψ' hnear' hf1 hf2 ((hKpF.2.2.1 X A φ' hten1).2.1 hpX hpA)
  · funext w hw
    exact h22'.2.1 w hw (hsmX.2.1 w hw) (hsmθ.2.1 w hw)
  · funext w hw
    exact h22'.2.2 w hw (hsmX.2.2 w hw) (hsmθ.2.2 w hw)

end ArtinGaloisProofs.StrongArtinGaloisFamilies
