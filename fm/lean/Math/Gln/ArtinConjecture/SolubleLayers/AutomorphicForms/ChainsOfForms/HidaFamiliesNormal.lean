import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaExtension
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.HidaFamilies.Normal
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.HidaFamilies.Dense
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.HidaFamilies.ClassicalPoint
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.HidaFamilies.Forms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.HidaFamilies.CuspidalOpen
noncomputable section
namespace ArtinSoluble.X.ZV.Hida
open NumberField Filter ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.ZW (Reached)
open scoped TensorProduct
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}

theorem fac_dense {E K : Type} [CommRing E] [Field K] (H : ArtinGalois.HidaFactorExtension.HidaFac E) (P : (E →+* K) → Prop)
    (h : ∀ e : E, ¬ IsNilpotent e → ∃ Y : E →+* K, P Y ∧ Y e ≠ 0) (i) (a : H.Λ i)
    (ha : ∀ Y' : H.Λ i →+* K, P ((Y'.comp (Pi.evalRingHom H.Λ i)).comp H.q.toRingHom) → Y' a = 0) : a = 0 := by
  by_contra a0
  obtain ⟨Y, hY, ne⟩ := h (H.q.symm (Pi.single i a)) fun n => a0 (by simpa using ((n.map H.q).map (Pi.evalRingHom H.Λ i)).eq_zero)
  obtain ⟨X, rfl⟩ : ∃ X : (∀ i, H.Λ i) →+* K, X.comp H.q.toRingHom = Y := ⟨Y.comp H.q.symm.toRingHom, by ext; simp⟩
  replace ne : X (Pi.single i a) ≠ 0 := by simpa using ne
  obtain ⟨Y', rfl⟩ : ∃ Y' : H.Λ i →+* K, Y'.comp (Pi.evalRingHom H.Λ i) = X := by
    refine ⟨_, (Pi.evalRingHom H.Λ i).liftOfRightInverse_comp (Pi.single i) (fun x => Pi.single_eq_same i x) ⟨X, fun x hx => ?_⟩⟩
    have : x * Pi.single i a = 0 := by rw [← Pi.single_mul_right, show x i = 0 from hx, zero_mul, Pi.single_zero]
    exact (mul_eq_zero.1 (by rw [← map_mul, this, map_zero] : X x * X (Pi.single i a) = 0)).resolve_right ne
  exact ne (by simpa using ha Y' hY)

theorem bar_ne {A : Type} [CommRing A] [IsDomain A] {a a' : A} (h : a ≠ 0) (h' : a' ≠ 0) (K : Type) [Field K] :
    ∃ x : integralClosure A (FractionRing A), x ≠ 0 ∧ ∀ y : integralClosure A (FractionRing A) →+* K, y x ≠ 0 →
      y.comp (algebraMap A _) a ≠ 0 ∧ y.comp (algebraMap A _) a' ≠ 0 :=
  ⟨algebraMap A _ (a * a'), fun e => mul_ne_zero h h'
    ((IsFractionRing.to_map_eq_zero_iff (K := FractionRing A)).1 (congrArg Subtype.val e)),
    fun y hy => by rw [map_mul, map_mul] at hy; exact mul_ne_zero_iff.1 hy⟩

theorem level (f64 : SimplePointIdealCorollary) (f71 : FormsAreSimplePoints) (api : WeightRingProperties) (tw : BaseChangeTowerProperties) {H : Type} {C : Cx D c H} (h0 : C.FamilyComplexHypotheses) {n : ℕ}
    (Z : ArtinGalois.Fam.Over b (AbstractLevelHeckeAlgebra D c n)) (hZ : IsHida C.loci n Z) {A : F0 D} (R : Reached D A) (r : Reach D.K (R.F R.m n))
    (bf : letI := R.inst n; ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ)
      (ψ : RamanujanSelberg.G (R.F R.m n) D.N → ℂ), IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Fam.IsCuspidalBaseChange₃ φ ψ → ∃ π, ArtinGalois.ZW.IsOf π ψ)
    {χ₀ : Arith D} {φ₀ : RamanujanSelberg.G D.K D.N → ℂ} {y₀ : Z.bar →+* Ql J.p} (ev : EvF n χ₀ φ₀ (y₀.comp Z.bT))
    (bc : letI := R.inst n; ∃ ψ : RamanujanSelberg.G (R.F R.m n) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ φ₀ ψ) (e : Z.ext (integersToCompletedUnramified b.c')) (he : ¬ IsNilpotent e) :
    ∃ Y : Z.ext (integersToCompletedUnramified b.c') →+* ℂ_[J.p], (∃ π, ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R n Z Y π) ∧ Y e ≠ 0 := by
  have := R.inst n
  obtain ⟨ψ₀, bc⟩ := bc
  have k := cusp_open tw r bc ev
  obtain ⟨t, t0, ht⟩ := k
  have k := forms f64 f71 api h0 Z hZ
  obtain ⟨a, a0, ha⟩ := k
  have k := bar_ne a0 (a' := Z.ρ t)
    (fun k => t0 ((congrArg (y₀.comp (algebraMap Z.Z Z.bar)) k).trans (RingHom.map_zero _))) (Ql J.p)
  obtain ⟨h, hh, hy⟩ := k
  have k := dense Z he hh
  obtain ⟨Y, y, yL, yR, yO, fo, Ye, yh⟩ := k
  have k := ha _ (hy y yh).1 yO fo
  obtain ⟨χ, φ, fμ, fm, sp, ev⟩ := k
  have k := ht χ φ _ fm sp ev (hy y yh).2
  obtain ⟨ψ, bc⟩ := k
  have k := bf χ φ ψ fμ fm bc
  obtain ⟨π, hπ⟩ := k
  exact ⟨Y, ⟨π, χ, φ, y, fμ, fm, ev, yL, yR, ψ, bc, hπ⟩, Ye⟩

end Hida
open ArtinGalois.Fam

set_option maxHeartbeats 600000 in
theorem HidaExt_holds [CanP] (up : Up) (ins : AutomorphicInputs) (f103 : AxisOpenLocus) (fs : SliceBasicProperties) : ArtinGalois.FiniteOrderLevelPoints.HidaExt := by
  rintro J D c A 𝔊 φ0 𝓕 a b Sl Bz hs hc hΩ - fit R Z Zn hZ ⟨z, h1, h2⟩ hida onH
  have k := Hida.seed up ins f103 fs Sl hs hΩ R hc fit Z hZ z h1 h2
  obtain ⟨χ, y, Fs, ap, bc⟩ := k
  clear h1 h2 z
  have k := up.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨H, C, hC, h0, -⟩ := k
  refine (hida.and ((onH χ y Fs ap).and (bc.and ((Hida.reach R).and (Hida.eventually_baseChange_form R))))).mono ?_
  rintro n ⟨hida, ⟨yn, ⟨-, ev⟩, -⟩, bc, r, bf⟩
  rw [hC] at hida
  have k := Hida.normal (Zn n)
  obtain ⟨F⟩ := k
  exact ⟨F, Hida.fac_dense F (fun Y => ∃ π, ArtinGalois.FiniteOrderLevelPoints.IsFiniteOrderLevelPoint R n (Zn n) Y π)
    (Hida.level up.f64 up.f71 (weightRingImplication_holds coefficientRingProperties_holds) (towerImplication_holds ins) h0 (Zn n) hida R r bf ev bc)⟩

theorem HidaExtV_holds : ArtinGalois.ZApV.HidaExtV := fun up ins f103 _ fs => HidaExt_holds up ins f103 fs

end ArtinSoluble.X.ZV
