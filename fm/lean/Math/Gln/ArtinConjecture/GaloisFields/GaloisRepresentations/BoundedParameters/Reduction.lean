import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.TensorDualOfInduced
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (WD lf)

theorem bdd_of_mult' (hWa : WDa) (hWb : WDb) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {x : LocalCorrespondence.LF} {n m l : ℕ} (h : n = m) (V : WD x n)
    (D : WD x m) (Y : WD x l) (hsm : SmallF V) (hD : (h ▸ V : WD x m).IsDual D) (hY : V.IsTensorProductWD D Y)
    (hG : ∀ t : ℝ, 0 < t → mult Y (normQuasiCharacter (t : ℂ)) = 0) : Bdd V := by
  subst h; exact bdd_of_mult hWa hWb hR V D Y hsm hD hY hG

theorem main (hM : Main) (hB : Base) (hO : Ops) (hMk : MackeyF) (hFG : FunGam) (hFS : FunSum) (hE22 : ParameterEqOfGammaFactorEq)
    (hWa : WDa) (hWb : WDb) (hWc : WDc) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) : L1c := by
  intro a ε r hL F K _ _ _ _ _ hG σ A ψ X v hWI hψ hX hBd
  have hA : IsSum A := (hB.dict F K).2.2.1 σ A hWI
  have hσ : Sph σ.φ := hWI.1
  have eFF := hO.1 a ε r hL F F
  have eFK := hO.1 a ε r hL F K
  have kFK := hO.2.1 a ε r hL F K
  have kFF := hO.2.1 a ε r hL F F
  have hsm : SmallF (X.fin v) := (hM.small a ε r hL F A X hA hX).1 v
  obtain ⟨X', hX'⟩ := (eFF.1 X X).2.1
  obtain ⟨Y', hY'⟩ := (eFF.1 X X').1
  obtain ⟨Y, fY, dY, pY, tY⟩ := y_part hM hB hO hFS hR hL A X hA hX
  obtain ⟨θ, hθ⟩ := eFK.2.1 ψ
  obtain ⟨Z, fZ, dZ, tZ, mZ⟩ := z_part hM hB hO hMk hFS hR hWa hWb hWc hL σ ψ hσ hψ θ hθ v hBd
  have hsσ : IsSum (single σ) := ⟨fun _ => rfl, fun _ => hσ⟩
  have cψ := (hM.comp a ε r hL K (single σ) hsσ.2).2 ψ (((hO.1 a ε r hL K K).2.2.2.2.2 σ ψ).2 hψ)
  have cX := (hM.comp a ε r hL F A hA.2).2 X hX
  have dθ := (kFK.1 ψ θ hθ).2.2.2 _ cψ.2.1
  have hdatS : isobaricSumDatum (single σ) = cuspFormDatum σ := by
    funext u m
    show (∑ _i : Fin 1, (((RamanujanSelberg.q u ^ (-((0 : ℝ) * m)) : ℝ)) : ℂ) * cuspFormDatum σ u m) = cuspFormDatum σ u m
    simp
  have hAE : EqAtAlmostAllPlaces (isobaricSumDatum A) (ind F (isobaricSumDatum (single σ))) := by rw [hdatS]; exact ((hB.dict F K).1 σ A hσ hA).1 hWI
  obtain ⟨hσn, -⟩ := id hψ
  have hnXθ : X.n = θ.n := by rw [cX.1, hWI.2.2.1, hR.1 F K ψ θ hθ, ← hσn, mul_comm]
  have hNXθ : ArtinGalois.Par.Near X θ := (kFF.2.2.2.2.2 X θ _ _ cX.2.1 dθ).2 ⟨hnXθ, hAE⟩
  have hSmallSpreadSmallDefect : ArtinGalois.Par.Near Y Z := (hNXθ.and tZ).mono fun u h => by rw [h.2, tY u, h.1]
  have hGam := hFG a ε r hL F Y Z hSmallSpreadSmallDefect fY fZ pY
  have hmYZ := fun t : ℝ => ((hE22 a ε r hL F Y Z hSmallSpreadSmallDefect dY dZ hGam).1 v).2.1 (normQuasiCharacter (t : ℂ)) (isOpen_ker_normQuasiCharacter _)
  obtain ⟨hn, hd, -⟩ := id hX'
  have htr : (Y'.fin v).tr = (Y.fin v).tr := by
    rw [hR.2.2.2.1 _ _ _ _ _ _ _ (hY'.1 v), tY v]
    funext w; rw [Pi.mul_apply, tr_dual_cast hR hn (hd v) w]
  exact bdd_of_mult' hWa hWb hR hn (X.fin v) (X'.fin v) (Y'.fin v) hsm (hd v) (hY'.1 v) fun t ht => by
    rw [mult_tr hWa hWb (Y'.fin v) (Y.fin v) htr, hmYZ t, mZ t ht]
end ArtinGaloisProofs.e_l1c
