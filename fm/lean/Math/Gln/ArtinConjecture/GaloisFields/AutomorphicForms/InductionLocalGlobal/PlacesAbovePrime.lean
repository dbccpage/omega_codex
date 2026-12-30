import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.TrivialTwist
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e51
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)

theorem deg_pow {x : LocalCorrespondence.LF} (w : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (w ^ m) = m * LocalCorrespondence.LF.deg w := by
  unfold LocalCorrespondence.LF.deg
  simp [toAdd_pow]

theorem det_rho_ne {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (w : x.W) : (V.ρ w).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (show V.ρ w * V.ρ w⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem n_eq_of_dat {F : Type} [Field F] [NumberField F] (hM : Main) (φ ψ : Fam F) (a b : Dat F)
    (ha : HasDat φ a) (hb : HasDat ψ b) (hab : EqAtAlmostAllPlaces a b) : φ.n = ψ.n := by
  haveI := infinite_places₄ F
  obtain ⟨v, ⟨hva, hvb⟩, hv⟩ := ((ha.and hb).and hab).exists
  obtain ⟨Φ, hΦ⟩ := (hM.llc.2.1.1 (lf v)).2.2
  refine dim_eq_of_trace_pow ((φ.fin v).ρ Φ) ((ψ.fin v).ρ Φ) (det_rho_ne _ _) (det_rho_ne _ _) fun m hm => ?_
  have hd : LocalCorrespondence.LF.deg (Φ ^ m) = -(m : ℤ) := by rw [deg_pow, hΦ]; ring
  have e1 := hva (Φ ^ m) m hd hm
  have e2 := hvb (Φ ^ m) m hd hm
  simp only [WD.tr, map_pow] at e1 e2
  rw [e1, e2, hv m hm]

theorem mult_res_cast {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃ w, e.Im w' w) {a b c d : ℕ}
    (hab : a = b) (hac : a = c) (hbd : b = d) (X₀ : WD x a) (φ₀ : WD x b) (Y : WD y c) (φ₁ : WD y d)
    (M : GL (Fin b) ℂ) (hM : ∀ w, φ₀.ρ w * M.val = M.val * (hab ▸ X₀ : WD x b).ρ w)
    (hY : WD.IsRes e (hac ▸ X₀ : WD x c) Y) (hφ : WD.IsRes e (hbd ▸ φ₀ : WD x d) φ₁) (μ : y.W →* ℂˣ) :
    mult Y μ = mult φ₁ μ := by
  subst hab; subst hac; subst hbd
  obtain ⟨T, hT⟩ := conj_of_res e hs X₀ φ₀ Y φ₁ M hM hY hφ
  exact mult_eq_of_conj Y φ₁ T hT μ

theorem mult_eq_at_places_above_of_induced_iso (hM : Main) (hB : Base) (hO : Ops) (hFG : FunGam) (hFS : FunSum) (h22 : ParameterEqOfGammaFactorEq) (hIC : IndChar)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (E : Fld) [NumberField E] (hE : Inducible E)
    (l : RamanujanSelberg.Pl ℚ) (P : RamanujanSelberg.RealIsobaricSum ℚ) (PE : RamanujanSelberg.RealIsobaricSum E) (φ₀ X₀ : Fam ℚ) (φ₁ X : Fam E)
    (hPs : IsSum P) (hX₀ : OfSum r P X₀) (hPE : IsSum PE) (hAE : EqAtAlmostAllPlaces (isobaricSumDatum PE) (res E (isobaricSumDatum P)))
    (hRes : Res φ₀ φ₁) (hX : OfSum r PE X)
    (hiso : ∃ h : X₀.n = φ₀.n, ∃ M : GL (Fin φ₀.n) ℂ,
      ∀ w, (φ₀.fin l).ρ w * M.val = M.val * (h ▸ X₀.fin l : WD (lf l) φ₀.n).ρ w)
    (u : RamanujanSelberg.Pl E) (hu : u.under (𝓞 ℚ) = l) (μ : (lf u).W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) :
    mult (X.fin u) μ = mult (φ₁.fin u) μ := by
  obtain ⟨Y, hY⟩ := ((hO.1 a ε r hL ℚ E).1 X₀ X₀).2.2.2.2
  have hC0 := (hM.comp a ε r hL ℚ P hPs.2).2 X₀ hX₀
  have hCX := (hM.comp a ε r hL E PE hPE.2).2 X hX
  have hKQE := hO.2.1 a ε r hL ℚ E
  have hKEE := hO.2.1 a ε r hL E E
  have hKQQ := hO.2.1 a ε r hL ℚ ℚ
  have hYk := hKQE.2.1 X₀ Y hY
  have hdY : HasDat Y (res E (isobaricSumDatum P)) := hYk.2.2.2 _ hC0.2.1
  have hdetY : HasAutomorphicDeterminant r Y := hYk.2.1 hC0.2.2.1
  have hPolyX₀ : Poly X₀ := ((hKQQ.2.2.2.2.1 X₀ X₀).2.2) (hM.small a ε r hL ℚ P X₀ hPs hX₀)
  have hPolyY : Poly Y := hYk.2.2.1 hPolyX₀
  have hPolyX : Poly X := ((hKEE.2.2.2.2.1 X X).2.2) (hM.small a ε r hL E PE X hPE hX)
  have hn : X.n = Y.n := n_eq_of_dat hM X Y _ _ hCX.2.1 hdY hAE
  have hSmallSpreadSmallDefect : ArtinGalois.Par.Near X Y := (hKEE.2.2.2.2.2 X Y _ _ hCX.2.1 hdY).2 ⟨hn, hAE⟩
  have hFunX : Functional ε r X := (hFS a ε r hL E E PE PE X X X hPE hPE hX hX).1
  have hConeFunctorHypothesesHold : Functional ε r Y := by
    rintro η ⟨χ, c, hχn, hc, hTen⟩
    obtain ⟨θc, hθc⟩ := (hO.1 a ε r hL ℚ E).2.1 c
    obtain ⟨S, hS, hSθ⟩ := hIC a ε r hL E hE χ c θc hχn hc hθc
    obtain ⟨ζ, hζ⟩ := ((hO.1 a ε r hL ℚ ℚ).1 X₀ θc).1
    have hIη : Ind η ζ := (hO.2.2.1 ℚ E).1 X₀ ζ Y c η θc hY hTen hθc hζ
    have hFunζ : Functional ε r ζ := ((hFS a ε r hL ℚ ℚ P S X₀ θc ζ hPs hS hX₀ hSθ).2.1 hζ).1
    have hFEζ : FamilySelfFunctionalEquation ε ζ := hFunζ ζ (isHeckeTwist_self hM hB.hk hO.1 hL ℚ ζ)
    obtain ⟨-, -, -, g, hg, hχg, -⟩ := hB.nearPar a ε r hL E χ c hc
    have hcg : OfForm r g c := (hB.nearPar a ε r hL E χ c hc).1 g hg hχg
    have hcs : OfSum r (single g) c := ((hO.1 a ε r hL E E).2.2.2.2.2 g c).2 hcg
    have hsg : IsSum (single g) := ⟨fun _ => rfl, fun _ => hg⟩
    have hPolyc : Poly c := ((hKEE.2.2.2.2.1 c c).2.2) (hM.small a ε r hL E (single g) c hsg hcs)
    have hPolyη : Poly η := (hKEE.2.2.1 Y c η hTen).2.1 hPolyY hPolyc
    exact (hM.indFE a ε r hL ℚ E η ζ hIη hPolyη).1.1 hFEζ
  have hGam : GamEq ε r X Y := hFG a ε r hL E X Y hSmallSpreadSmallDefect hFunX hConeFunctorHypothesesHold hPolyX
  have h1 : mult (X.fin u) μ = mult (Y.fin u) μ := ((h22 a ε r hL E X Y hSmallSpreadSmallDefect hCX.2.2.1 hdetY hGam).1 u).2.1 μ hμ
  rw [h1]
  subst hu
  obtain ⟨e, he⟩ := hM.llc.2.1.2.2 ℚ E u
  have hs : ∀ w', ∃ w, e.Im w' w := fun w' => (hM.llc.2.1.2.1 _ _ e w').exists
  obtain ⟨hnY, hYf, -⟩ := hY
  obtain ⟨hnφ, hφf, -⟩ := hRes
  obtain ⟨h, M, hMc⟩ := hiso
  exact mult_res_cast e hs h hnY hnφ (X₀.fin _) (φ₀.fin _) (Y.fin u) (φ₁.fin u) M hMc (hYf u e he) (hφf u e he) μ
end ArtinGaloisProofs.e_e51
