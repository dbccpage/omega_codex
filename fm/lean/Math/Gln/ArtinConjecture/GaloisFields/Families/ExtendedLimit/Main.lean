import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.LimitUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

theorem dens (hIw : PIw) (hDen : PDenseW) (hH : ArtinGalois.Fam.F11_one.Hyps) (hZ : 𝓕.IsGoodComponent Z)
    (hC2 : ArtinGalois.Fam.F11_one.C2 𝓕 Z Zn) (h : Z.ext (oW b.c'))
    (hall : ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y h = 0) : h = 0 := by
  by_contra hne
  have hx := hDen hH B D c 𝔊 φ0 𝓕 b Z hZ h hne
  obtain ⟨χ, y, Fs, Y, h1, h2, h3, h4⟩ := hx
  obtain ⟨yn, Yn, hD⟩ := dat_exists hIw hH.2.1 hH.2.2.1 hZ hC2 h1 h2 h3
  exact h4 (hall χ y Fs yn Y Yn hD)

theorem prop_G (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hNorm : TensorIntegrallyClosed) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hN2 : ArtinGalois.FA.NormalDomainTensorNormal)
    (hZ : 𝓕.IsGoodComponent Z) (hSep : ArtinGalois.Fam.F11_one.Sep 𝓕 Z Zn)
    (hdens : ∀ h : Z.ext (oW b.c'), (∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y h = 0) → h = 0)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) {u0 G0 : Z.ext (oW b.c')} (hu0 : u0 ∈ nonZeroDivisors (Z.ext (oW b.c')))
    (hG0 : ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y u0 ≠ 0 → ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y G0)) :
    ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y G0) := by
  intro χ y Fs yn Y Yn hD
  have hG := G_at hIw hAlg hNorm hO hS hN2 hZ hSep hdens f hD.1
  have hG2 := hG.choose_spec
  have hG3 := hG2.choose_spec
  have e : G0 = hG2.choose := G_unique hdens f hu0 hG3.1 hG0 hG3.2.2
  exact hasLim_eq (hG3.2.2 χ y Fs yn Y Yn hD (hG3.2.1 Y hD.2.1)) (congrArg Y e.symm)

theorem uniq_G (hdens : ∀ h : Z.ext (oW b.c'), (∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → Y h = 0) → h = 0)
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) {G0 : Z.ext (oW b.c')}
    (hprop : ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn → ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y G0)) (g : Z.ext (oW b.c'))
    (hg : ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (yn : ∀ n, (Zn n).bar →+* Ql B.p)
      (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p) (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), 𝓕.ZAppr Z χ y Fs →
      Y.comp (Z.eL _) = (cstQ B.p).comp y → (∀ o : b.c'.WW, Y (Z.eR _ (algebraMap b.c'.WW _ o)) = o.1) →
      (∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) ∧
        (Yn n).comp ((Zn n).eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp (yn n) ∧
        ∀ o : b.c'.Br, Yn n ((Zn n).eR _ (algebraMap b.c'.Br _ o)) = o.1) →
      ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y g)) : g = G0 := by
  have h0 : g - G0 = 0 := hdens _ fun χ y Fs yn Y Yn hD => (map_sub Y _ _).trans (sub_eq_zero.2
    ((hg χ y Fs yn Y Yn hD.1 hD.2.1 hD.2.2.1 hD.2.2.2).unique (hprop χ y Fs yn Y Yn hD)))
  exact sub_eq_zero.1 h0

theorem triv_G (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (htriv : (1 : Z.ext (oW b.c')) = 0) :
    ∃! g : Z.ext (oW b.c'), ∀ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (yn : ∀ n, (Zn n).bar →+* Ql B.p)
      (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p) (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), 𝓕.ZAppr Z χ y Fs →
      Y.comp (Z.eL _) = (cstQ B.p).comp y → (∀ o : b.c'.WW, Y (Z.eR _ (algebraMap b.c'.WW _ o)) = o.1) →
      (∀ᶠ n in NatHyperfilter₂, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) ∧
        (Yn n).comp ((Zn n).eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp (yn n) ∧
        ∀ o : b.c'.Br, Yn n ((Zn n).eR _ (algebraMap b.c'.Br _ o)) = o.1) →
      ArtinSoluble.Ultra.HasLim (fun n => Yn n (f n)) (Y g) := by
  refine ⟨0, fun χ y Fs yn Y Yn _ _ _ _ =>
    (one_ne_zero ((map_one Y).symm.trans ((congrArg Y htriv).trans (map_zero Y)))).elim, fun g _ => ?_⟩
  exact (mul_one g).symm.trans ((congrArg (g * ·) htriv).trans (mul_zero g))

theorem extendedLimit_of_separation (hIw : PIw) (hAlg : DerivativeClearsDenominators) (hNorm : TensorIntegrallyClosed) (hDen : PDenseW) (hH : ArtinGalois.Fam.F11_one.Hyps)
    (hZ : 𝓕.IsGoodComponent Z) (hC2 : ArtinGalois.Fam.F11_one.C2 𝓕 Z Zn) (hSep : ArtinGalois.Fam.F11_one.Sep 𝓕 Z Zn) :
    ArtinGalois.Fam.F11_one.HidaLimitSecondClause 𝓕 Z Zn := by
  have hdens := dens hIw hDen hH hZ hC2
  intro f
  by_cases htriv : (1 : Z.ext (oW b.c')) = 0
  · exact triv_G f htriv
  have hex : ∃ (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
      (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p)
      (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]), Dat 𝓕 Z Zn χ y Fs yn Y Yn := by
    by_contra hno
    exact htriv (hdens 1 fun χ y Fs yn Y Yn hD => (hno ⟨χ, y, Fs, yn, Y, Yn, hD⟩).elim)
  obtain ⟨χ0, y0, Fs0, yn0, Y0, Yn0, hD0⟩ := hex
  have hG := G_at hIw hAlg hNorm hH.2.1 hH.2.2.1 hH.2.2.2.2.2.2 hZ hSep hdens f hD0.1
  have hG2 := hG.choose_spec
  have hG3 := hG2.choose_spec
  have hprop := prop_G hIw hAlg hNorm hH.2.1 hH.2.2.1 hH.2.2.2.2.2.2 hZ hSep hdens f hG3.1 hG3.2.2
  exact ⟨hG2.choose, fun χ y Fs yn Y Yn h1 h2 h3 h4 => hprop χ y Fs yn Y Yn ⟨h1, h2, h3, h4⟩,
    uniq_G hdens f hprop⟩

end ArtinGaloisProofs.UnramifiedIwasawaPoints

theorem ArtinGalois.Fam.UnramifiedIwasawaPoints.n_join_holds : ArtinGalois.Fam.UnramifiedIwasawaPoints.N_join := by
  unfold ArtinGalois.Fam.UnramifiedIwasawaPoints.N_join
  intro hIw hAlg hNorm hDen
  unfold ArtinGalois.Fam.F11_one.HidaLimitOverExtendedWeights
  intro _ hH B D c 𝔊 φ0 𝓕 b Z hZ Zn _ hC2 hSep
  exact ArtinGaloisProofs.UnramifiedIwasawaPoints.extendedLimit_of_separation hIw hAlg hNorm hDen hH hZ hC2 hSep
