import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.WeightShiftZero
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial NumberField ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeConverseProof

theorem satake_baseChange_eq_map_pow {π π' : Form} (hx : π.x = 0) (hx' : π'.x = 0) (h : π.IsBC π') :
    ∀ᶠ w' in cofinite, ∀ (w : RamanujanSelberg.Pl π.K) f a, ArtinGalois.Fam.LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w π.f.φ a →
      RamanujanSelberg.Sat w' π'.f.φ (a.map (· ^ f)) := by
  have le : π.K ≤ π'.K := ArtinGaloisProofs.EulerPolynomialBaseChange.le_of_G h.le
  filter_upwards [ArtinGaloisProofs.EulerPolynomialBaseChange.eventually_cofinite_of_almostAll (k := π'.K) (ArtinGaloisProofs.EulerPolynomialBaseChange.ae_pow hx hx' h)] with w' hw' w f a0 hd hs
  obtain ⟨v, rfl⟩ := ArtinSoluble.Main.LayerFamilies.place_surjective₃ (k := π'.K) w'
  obtain ⟨a, b, ha, hb, -, -, hba⟩ := hw' v rfl
  obtain rfl : w = ArtinSoluble.Main.LayerFamilies.pl π.K v := (ArtinSoluble.Main.LayerFamilies.place_lies_over_iff le).1 hd.1
  have hf : f = resDeg π'.G v / resDeg π.G v :=
    Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm _)
      (hd.2.symm.trans (ArtinSoluble.Main.LayerFamilies.ovDeg le v).2)
  obtain ⟨-, e1, -, z1⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt hx (ArtinSoluble.Main.LayerFamilies.satAt π.f.cusp π.sph hs)
  obtain ⟨-, e2, -, z2⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt hx (ArtinSoluble.Main.LayerFamilies.satAt π.f.cusp π.sph ha)
  have e := ArtinGaloisProofs.EulerPolynomialBaseChange.eq_of_ofRoots (e1.symm.trans e2) z1 z2
  subst e hf
  rwa [← hba]

theorem back {K K' : DworkFamily.St.Fld} [NumberField K] [NumberField K'] {N : ℕ} {φ : RamanujanSelberg.G K N → ℂ} (π π' : Form)
    (h : ArtinGalois.ZW.IsOf π φ) (hG : π'.G = DworkFamily.St.Gal K') (hbc : π.IsBC π') :
    ∃ φ' : RamanujanSelberg.G K' N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ φ φ' ∧ ArtinGalois.ZW.IsOf π' φ' := by
  have hx : π.x = 0 := by obtain ⟨-, -, -, -, -, -, rfl⟩ := h; rfl
  obtain ⟨hx', hn⟩ := x_zero hx hbc
  have hK : π'.K = K' :=
    le_antisymm (ArtinGaloisProofs.EulerPolynomialBaseChange.le_of_G (le_of_eq hG.symm)) (ArtinGaloisProofs.EulerPolynomialBaseChange.le_of_G (le_of_eq hG))
  have hc := satake_baseChange_eq_map_pow hx hx' hbc
  obtain ⟨pos, cusp, odd, sph, k, inf, rfl⟩ := h
  obtain ⟨K'', ⟨n', pos', φ', cusp'⟩, x', odd', sph', k', inf'⟩ := π'
  dsimp only at hx' hn hK hc
  subst hK hx' hn
  exact ⟨φ', ⟨cusp, cusp', sph, sph', hc⟩, pos', cusp', odd', sph', k', inf', rfl⟩

end ArtinGaloisProofs.BaseChangeConverseProof

theorem ArtinGalois.ApproximantBaseChange.baseChangeConverseAll_holds : ArtinGalois.ApproximantBaseChange.BaseChangeConverseAll := by
  unfold ArtinGalois.ApproximantBaseChange.BaseChangeConverseAll ArtinGalois.BaseChangeFormConverse.BaseChangeConverse ArtinGalois.ZV.AllSl
  intro _ J D c A 𝔊 φ0 𝓕 a b Sl Bz _ _ _ _ _ χ x Fs _ R
  refine Filter.Eventually.of_forall fun n => ?_
  letI := R.inst n
  intro π π' h hG hbc
  exact ArtinGaloisProofs.BaseChangeConverseProof.back π π' h hG hbc
