import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.LimitExistence
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

theorem over_lift {T : Type} [CommRing T] (W : Over b T) (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) :
    ∃ g : W.bar →+* Ql B.p, g.comp W.bB = x := by
  have hbinj : Function.Injective (algebraMap W.Z W.bar) :=
    FaithfulSMul.algebraMap_injective W.Z (integralClosure W.Z (FractionRing W.Z))
  have hint : W.bB.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.Finite.to_isIntegral (RingHom.finite_algebraMap.2 W.fin))
      (Algebra.IsIntegral.isIntegral (R := W.Z) (A := W.bar))
  exact ArtinGaloisProofs.ClassicalPointsDense.exists_lift W.bB (hbinj.comp W.inj) hint x

theorem dat_exists (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hZ : 𝓕.IsGoodComponent Z) (hC2 : ArtinGalois.Fam.F11_one.C2 𝓕 Z Zn)
    {χ : Arith D} {y : Z.bar →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {Y : Z.ext (oW b.c') →+* PadicComplexUltrapower B.p}
    (hA : 𝓕.ZAppr Z χ y Fs) (hY1 : Y.comp (Z.eL _) = (cstQ B.p).comp y)
    (hY2 : ∀ o : b.c'.WW, Y (Z.eR _ (algebraMap b.c'.WW _ o)) = o.1) :
    ∃ (yn : ∀ n, (Zn n).bar →+* Ql B.p) (Yn : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p]),
      Dat 𝓕 Z Zn χ y Fs yn Y Yn := by
  have hx : IsFiniteOrderCharacterPoint (y.comp Z.bB) := isCh_comp_of_approximable hS hZ hA
  have hφ := (hIw hO hS B D b.c').2.1 _ hx
  have hne : ∀ n, Nonempty ((Zn n).bar →+* Ql B.p) := fun n => ⟨(over_lift (Zn n) (y.comp Z.bB)).choose⟩
  let yn : ∀ n, (Zn n).bar →+* Ql B.p := fun n =>
    @Classical.epsilon _ (hne n) fun g => FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) g
  have hYn : ∀ n, ∃ Y' : (Zn n).ext (integersToCompletedUnramified b.c') →+* ℂ_[B.p], FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) →
      Y'.comp ((Zn n).eL _) = (algebraMap (Ql B.p) ℂ_[B.p]).comp (yn n) ∧
      ∀ o : b.c'.Br, Y' ((Zn n).eR _ (algebraMap b.c'.Br _ o)) = o.1 := by
    intro n
    by_cases h : FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n)
    · have hE : IsUnramifiedLinearExtension ((yn n).comp (Zn n).bB) hφ.choose := by
        rw [h.1]; exact hφ.choose_spec
      have hY := exists_Yn (Zn n) (yn n) hφ.choose hE
      refine ⟨hY.choose, fun _ => ⟨hY.choose_spec.1, fun o => ?_⟩⟩
      exact (RingHom.congr_fun hY.choose_spec.2 _).trans (hφ.choose_spec.2 o)
    · have hl := over_lift (Zn n) (y.comp Z.bB)
      have hE : IsUnramifiedLinearExtension (hl.choose.comp (Zn n).bB) hφ.choose := by
        rw [hl.choose_spec]; exact hφ.choose_spec
      exact ⟨(exists_Yn (Zn n) hl.choose hφ.choose hE).choose, fun h' => absurd h' h⟩
  refine ⟨yn, fun n => (hYn n).choose, hA, hY1, hY2, ?_⟩
  filter_upwards [hC2 χ y Fs hA] with n hn
  have hon : FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) (yn n) :=
    @Classical.epsilon_spec _ (fun g => FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) g) ⟨hn.choose, hn.choose_spec.1⟩
  exact ⟨hon, ((hYn n).choose_spec hon).1, ((hYn n).choose_spec hon).2⟩

end ArtinGaloisProofs.UnramifiedIwasawaPoints
