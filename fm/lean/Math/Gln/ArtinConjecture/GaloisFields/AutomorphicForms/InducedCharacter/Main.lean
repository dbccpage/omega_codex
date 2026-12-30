import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.ArtinIsobaricSum
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedCharacterIsobaricSum
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem tr_bot {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : LocalGlobalCompatibilityInputs.Main) (hO : Ops) (hQ : InductionHypothesisOverRat)
    (hMF : MonoFun) (hFG : FunGam) (hFS : FunSum) (h21 : SmallIsoOfTraceEq) (h41a : StrongArtinOfHypothesis) (h41b : MonomialFactorComparison) (E : Fld) [NumberField E]
    (χ : RamanujanSelberg.Form E) (c : Fam E) (θ X : Fam ℚ) (P : RamanujanSelberg.RealIsobaricSum ℚ) (hn : χ.n = 1) (hc : OfForm r χ c) (hI : Ind c θ)
    (hP : IsSum P) (hX : OfSum r P X) (hnear : Par.Near X θ) (v : RamanujanSelberg.Pl ℚ) : (X.fin v).tr = (θ.fin v).tr := by
  have hR : ArtinGalois.FamilyRanksAndTraces.Ranks := ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc
  have hD : ArtinGalois.AbelianUnramifiedComparison.Deg := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf _
  have hfr : Module.finrank ℚ (⊥ : Fld) = 1 := IntermediateField.finrank_bot
  letI := Top.alg (bot_le : (⊥ : Fld) ≤ E)
  haveI : IsScalarTower ℚ (⊥ : Fld) E := IsScalarTower.of_algebraMap_eq fun q => by simp [eq_ratCast]
  have hcN : ∀ w, (c.fin w).N = 0 := fun w => by
    obtain ⟨h, -⟩ := hc
    have h1 : c.n = 1 := h.symm.trans hn
    have hnil := Matrix.isNilpotent_trace_of_isNilpotent (c.fin w).nil
    rw [isNilpotent_iff_eq_zero] at hnil
    have key : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), n = 1 → M.trace = 0 → M = 0 := by
      rintro n M rfl hM0
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simpa [Matrix.trace] using hM0
    exact key _ _ h1 hnil
  obtain ⟨-, hX2, -, hX4, -, hX6⟩ := hO.1 a ε r hL (⊥ : Fld) E
  obtain ⟨θB, hθB⟩ := hX2 c
  obtain ⟨-, hX2', hX3', hX4', -, -⟩ := hO.1 a ε r hL ℚ (⊥ : Fld)
  obtain ⟨θ', hθ'⟩ := hX2' θB
  have hθ'' : Ind c θ' := ((hO.2.2.1 ℚ (⊥ : Fld)).2.2.2.2 E θ' θB c).2 hθB hθ'
  have hss : SameSemisimplification θ θ' := ((hX3' θ θ' θ θ).2.2 (((hO.1 a ε r hL ℚ E).2.2.2.1 c θ θ' hI).1 hθ'')).2.1
  have hone := fun i => hM.one ℚ (⊥ : Fld) hfr (P.f i) (hP.2 i)
  choose g hg using hone
  have hex := fun i => (hg i).2 a ε r hL
  choose φ' θ₁ hφ' hres hθ₁ using hex
  obtain ⟨-, -, -, -, -, hX6B⟩ := hO.1 a ε r hL (⊥ : Fld) (⊥ : Fld)
  have hψ : ∀ i, OfForm r (g i) (θ₁ i) := fun i => (hX6B _ _).1 (hθ₁ i)
  let T : RamanujanSelberg.RealIsobaricSum (⊥ : Fld) := ⟨P.r, g, fun _ => 0⟩
  have hT : IsSum T := ⟨fun _ => rfl, fun i => sph_of (hψ i)⟩
  obtain ⟨⟨XB, hXB⟩, hcomp⟩ := hM.comp a ε r hL (⊥ : Fld) T hT.2
  obtain ⟨-, -, hXdet, -⟩ := hcomp XB hXB
  obtain ⟨hBtr, -, -⟩ := sum_form hL hM.comp hO.1 hR hT.1 hXB θ₁ hψ
  obtain ⟨hQtr, -, -⟩ := sum_form hL hM.comp hO.1 hR hP.1 hX φ' hφ'
  have hXtr : ∀ (w : RamanujanSelberg.Pl (⊥ : Fld)) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 ℚ))) (lf w)), e.Over →
      ∀ b x, e.Im b x → (XB.fin w).tr b = (X.fin (w.under (𝓞 ℚ))).tr x := fun w e he b x hbx => by
    rw [hBtr, hQtr, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => res_tr (hres i) w e he b x hbx
  have hθtr : ∀ (w : RamanujanSelberg.Pl (⊥ : Fld)) (e : LocalCorrespondence.Ext (lf (w.under (𝓞 ℚ))) (lf w)), e.Over →
      ∀ b x, e.Im b x → (θB.fin w).tr b = (θ.fin (w.under (𝓞 ℚ))).tr x := fun w e he b x hbx => by
    rw [hss.1]
    exact (ind_tr hD hfr hθ' w e he b x hbx).symm
  have hnB : Par.Near XB θB := (ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := (⊥ : Fld)) hnear).mono fun w hw => by
    obtain ⟨e, he, -, -, -⟩ := over_one hD hfr w
    funext b
    obtain ⟨x, hx, -⟩ := hM.llc.2.1.2.1 _ _ e b
    rw [hXtr w e he b x hx, hθtr w e he b x hx, hw]
  have hmono : ArtinGalois.E.Mono r θB := by
    refine ⟨ind_mono_N hD hθB hcN, 1, 0, fun _ => θB, fun j => j.elim0,
      fun _ => ⟨E, inferInstance, bot_le, χ, c, hn, hc, hθB⟩, fun j => j.elim0, fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
      <;> rw [Fintype.sum_option, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero] <;> rfl
  obtain ⟨-, hθdet, -⟩ := hMF.1 a ε r hL _ θB hmono
  obtain ⟨-, -, hK3, -, hK5, -⟩ := hO.2.1 a ε r hL (⊥ : Fld) (⊥ : Fld)
  have hkey : ∀ n (ρ : AbsGaloisRat → GL (Fin n) ℂ) (A φ₂ ψ₂ : Fam (⊥ : Fld)), ArtinRep (⊥ : Fld) ρ → OfArtin (⊥ : Fld) ρ A →
      IsTensorFamily₃ XB A φ₂ → IsTensorFamily₃ θB A ψ₂ → GamEq ε r φ₂ ψ₂ := by
    intro n ρ A φ₂ ψ₂ hρ hA h1 h2
    have hSA : ∀ d, StrongArtinUpToDimension (⊥ : Fld) d := fun d => h41a (⊥ : Fld) (hQ _) d
    obtain ⟨TA, hTA, hTAA⟩ := artin_sum hL hM.comp hM.small hO hMF h21 hR (⊥ : Fld) hSA hρ hA
    obtain ⟨-, hf1, -⟩ := hFS a ε r hL (⊥ : Fld) (⊥ : Fld) T TA XB A φ₂ hT hTA hXB hTAA
    have hmA := ((hMF.2.2 a ε r hL _ n ρ hρ).2 A hA).1
    obtain ⟨-, -, hf2⟩ := hMF.1 a ε r hL _ ψ₂ ((hMF.2.1 a ε r hL _ θB A ψ₂ hmono).1 hmA h2)
    refine hFG a ε r hL (⊥ : Fld) φ₂ ψ₂ ?_ (hf1 h1).1 hf2 ((hK3 _ _ _ h1).2.1 ?_ ?_)
    · refine hnB.mono fun w hw => ?_
      rw [hR.2.2.2.1 _ _ _ _ _ _ _ (h1.1 w), hR.2.2.2.1 _ _ _ _ _ _ _ (h2.1 w), hw]
    · exact (hK5 XB XB).2.2 (hM.small a ε r hL _ T XB hT hXB)
    · exact (hK5 A A).2.2 (hM.small a ε r hL _ TA A hTA hTAA)
  have hall := h41b a ε r hL (⊥ : Fld) XB θB hnB hXdet hθdet hkey
  obtain ⟨w, rfl⟩ := over_surj (K := (⊥ : Fld)) hfr v
  obtain ⟨e, he, hd, hq, -⟩ := over_one hD hfr w
  funext x
  obtain ⟨b, hb⟩ := im_surj e hd hq x
  rw [← hXtr w e he b x hb, ← hθtr w e he b x hb, hall]

end ArtinGaloisProofs.InducedCharacterIsobaricSum

open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.InducedDatumApproximation ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGaloisProofs.InducedCharacterIsobaricSum in
theorem ArtinGalois.LocalConstantInductionReductions.nIndChar_holds : ArtinGalois.LocalConstantInductionReductions.NIndChar := by
  intro _ hM hB hQ hO hMF hFG hFS h21 h22 h41a h41b a ε r hL E _ hE χ c θ hn hc hI
  have hR : ArtinGalois.FamilyRanksAndTraces.Ranks := ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc
  have hs : Sph χ.φ := sph_of hc
  obtain ⟨P, hPw⟩ := hE χ hs
  obtain ⟨hd1, -, hd3, -⟩ := hB.dict ℚ E
  have hP : IsSum P := hd3 χ P hPw
  obtain ⟨⟨X, hX⟩, hcomp⟩ := hM.comp a ε r hL ℚ P hP.2
  obtain ⟨hXn, hXdat, hXdet, -⟩ := hcomp X hX
  obtain ⟨-, -, -, -, -, hX6⟩ := hO.1 a ε r hL E E
  have hcs : OfSum r (single χ) c := (hX6 χ c).2 hc
  have hcS : IsSum (single χ) := ⟨fun _ => rfl, fun _ => hs⟩
  obtain ⟨hcn, hcdat, hcdet, -⟩ := (hM.comp a ε r hL E (single χ) fun _ => hs).2 c hcs
  rw [isobaricDatum_single_eq_formDatum] at hcdat
  have hcsm := hM.small a ε r hL E _ c hcS hcs
  obtain ⟨hK1, -, -, -, -, hK6⟩ := hO.2.1 a ε r hL ℚ E
  obtain ⟨hi1, hi2, -, hi4⟩ := hK1 c θ hI
  have hθsm := hi1 hcsm
  have hXsm := hM.small a ε r hL ℚ P X hP hX
  have hθn : θ.n = χ.n * Module.finrank ℚ E := by
    rw [hR.1 ℚ E c θ hI, ← hc.choose, mul_comm]
  have hnear : Par.Near X θ := (hK6 X θ _ _ hXdat (hi4 _ hcdat)).2
    ⟨by rw [hXn, hPw.2.2.1, hθn], (hd1 χ P hs hP).1 hPw⟩
  have hθf : Functional ε r θ := (hFS a ε r hL ℚ E (single χ) (single χ) c c c hcS hcS hcs hcs).2.2 θ hI
  have hXf : Functional ε r X := (hFS a ε r hL ℚ ℚ P P X X X hP hP hX hX).1
  obtain ⟨-, -, -, -, hK5, -⟩ := hO.2.1 a ε r hL ℚ ℚ
  have descentField2 := hFG a ε r hL ℚ X θ hnear hXf hθf ((hK5 X X).2.2 hXsm)
  obtain ⟨-, hre, hco⟩ := h22 a ε r hL ℚ X θ hnear hXdet (hi2 hcdet) descentField2
  refine ⟨P, hP, ofSum_of hL hO.1 h21 hM.small hP hX hθsm ⟨fun v => ?_, ?_, ?_⟩⟩
  · exact tr_bot hL hM hO hQ hMF hFG hFS h21 h41a h41b E χ c θ X P hn hc hI hP hX hnear v
  · funext w hw
    exact hre w hw (hXsm.2.1 w hw) (hθsm.2.1 w hw)
  · funext w hw
    exact hco w hw (hXsm.2.2 w hw) (hθsm.2.2 w hw)
