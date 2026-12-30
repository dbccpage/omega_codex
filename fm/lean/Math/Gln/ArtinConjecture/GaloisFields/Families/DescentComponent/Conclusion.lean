import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.ComponentProperties
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem tail [CanP] (hPT : PTwist) (hPO : OldPointSimpleIntegral) (hUp : Up) (hIns : AutomorphicInputs) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hTow : BaseChangeTowerProperties)
    (hT : HeckeBaseChangeHom) (hdesc : DescentsExistUnique) (hform : DescentsToralLevelZero) (h130 : DescendedOldformExists) (h63u : SimplePointUniqueComponent) (hLE : SimplePointLimitEigensystem) (hLS : LiesSub)
    (hSP : SatPow) {B : Base} {D : Datum B} {c : Coef B} (A : F0 D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (hA : Seed A c φ0)
    {K1 K2 : Fld} [NumberField K1] [NumberField K2] {h1 : D.kF ≤ K1} {h12 : K1 ≤ K2} {h2 : K2 ≤ D.K} (l : ℕ)
    (hl : l.Prime) (hcyc : ArtinGalois.Data.CycExt l K1 K2) (hsol : Sol K2 D.K) (hsol1 : Sol K1 D.K)
    (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ) (hφ1 : A.IsDesc K1 φ1) (hφ2 : A.IsDesc K2 φ2) (hbc : IsCuspidalBaseChange₃ φ1 φ2)
    (hcoef : ∀ (w : RamanujanSelberg.Pl K1) a i, (B.p : 𝓞 K1) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep)
    (hroot : ∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K1) = 1 → z ∈ Oof B c.Ep)
    {H : Type} (C : Cx (D.sub K1 h1 (h12.trans h2)) c H) (hC0 : C.FamilyComplexHypotheses)
    {H2 : Type} (C2 : Cx (D.sub K2 (h1.trans h12) h2) c H2) (hcan2 : Canon C2.loci)
    (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c) (x2 : T2.A →+* Ql B.p) (hT2 : T2Data C2.loci φ2 T2 x2)
    (descentField2 : GaloisActsTrivially K1 C2.loci T2)
    (lm : bS (D.sub K1 h1 (h12.trans h2)) c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) (lsurj : Function.Surjective lm)
    (hlm : ∀ s x, IsLimS (D.sub K1 h1 (h12.trans h2)) c s x ↔ lm s = x)
    (lm2 : bS (D.sub K2 (h1.trans h12) h2) c →+* WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c)
    (lsurj2 : Function.Surjective lm2) (hlm2 : ∀ s x, IsLimS (D.sub K2 (h1.trans h12) h2) c s x ↔ lm2 s = x)
    (L : DatumLiesOver (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2)) (hLν : ∀ g, L.ν g = g)
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D.sub K2 (h1.trans h12) h2) c n →+* AbstractLevelHeckeAlgebra (D.sub K1 h1 (h12.trans h2)) c n)
    (τT : bT (D.sub K2 (h1.trans h12) h2) c →+* bT (D.sub K1 h1 (h12.trans h2)) c) (hτ : IsBaseChangeHeckeMap L τ τT)
    (hinj0 : ∀ a, j0 C lm hlm T2 τT a = 0 → a = 0)
    (χ2 : Arith (D.sub K2 (h1.trans h12) h2)) (hχ2 : χ2.IsOrigin) (hpt2 : T2.IsPt χ2 x2 φ2) :
    ∃ (T : Cmp (D.sub K1 h1 (h12.trans h2)) c) (x1 : T.A →+* Ql B.p) (j : T2.A →+* T.A),
    T.IsComp C.loci ∧ (∃ χ, Arith.IsOrigin χ ∧ T.IsPt χ x1 φ1) ∧
    (∀ (T' : Cmp (D.sub K1 h1 (h12.trans h2)) c) (x' : T'.A →+* Ql B.p), T'.IsComp C.loci →
      (∃ χ, Arith.IsOrigin χ ∧ T'.IsPt χ x' φ1) → RingHom.ker T'.π = RingHom.ker T.π) ∧
    (IsLocalRing T.A ∧ Module.Finite (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A ∧
      Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A) ∧
      (∀ (Q : Ideal T.A) [Q.IsPrime], Q = RingHom.ker x1 → Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) Q) ∧
      ∀ t : T.A, (∀ (χ : Arith (D.sub K1 h1 (h12.trans h2))) (x : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
        LimOf χ (x.comp T.π) Fs →
        (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K1, ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x t = 0) →
        t = 0) ∧
    (∀ s : WeightDiamondIwasawaAlgebra D c, j (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A s) =
      algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A s) ∧
    x1.comp j = x2 ∧
    ∀ (w2 : ℕ → RamanujanSelberg.Pl K2) (w : ℕ → RamanujanSelberg.Pl K1) (f : ℕ), Off (D.sub K2 (h1.trans h12) h2) w2 →
      (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w2 n) (w n) f) → PowRoots D.N f (T.H w) ((T2.H w2).map j) := by
  have h61 := hUp.occurringPointsClosed₂
  have hsm : ∀ x, L.sm c x = x := sm_eq_self_of_norm_eq_self (h1 := h1) (h12 := h12) (h2 := h2) L c hLν
  have hιc := iota_algebraMap_eq_mk_JX (h1 := h1) (h12 := h12) (h2 := h2) C lm hlm T2 τT L τ hτ hsm lm2 lsurj2 hlm2
  have hιinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A) := hT2.2.2.2.2.2.1
  obtain ⟨Q, zq, hQm, hQc, hQz, hzx⟩ := exists_z C lm hlm T2 τT hC0 hinj0
    (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A) hιc x2
  haveI : Q.IsPrime := hQm.1.1
  obtain ⟨-, -, -, hchar, -⟩ := hS B (D.sub K1 h1 (h12.trans h2)) c
  obtain ⟨χ0, hμ0, hδ0, -, -⟩ := hchar 1 1 IsOfFinOrder.one IsOfFinOrder.one
  have hχ0 : χ0.IsOrigin := ⟨hμ0, hδ0⟩
  have hov2 : LiesOverCharacter χ2 (x2.comp T2.π) := overS_of_limOf hS hpt2.1.2 (by rw [hχ2.1]; exact IsOfFinOrder.one)
  obtain ⟨hzclos, hzτ, hzocc, hzover⟩ := z_props (h1 := h1) (h12 := h12) (h2 := h2) C lm hlm T2 τT hS h61 hC0 zq x2 hzx
    hιc χ2 hχ2 hov2 χ0 hχ0 lm2 lsurj2 hlm2
  obtain ⟨Θ, Θ', hΘ'Θ, hΘΘ', hΘS, hΘY, χ1, hχ1, hold1⟩ := hPT hUp hIns hO hS hTow hT hdesc hform h130 h63u hLE hLS hSP
    B D c A φ0 hA K1 K2 h1 h12 h2 l hl hcyc hsol φ1 φ2 hφ1 hφ2 hbc hcoef hroot L hLν τ τT hτ C2.loci hcan2 T2 x2 hT2 descentField2
    H C hC0 _ χ0 hχ0 hzover hzocc hzclos hzτ
  obtain ⟨hsimp1, hO1⟩ := hPO hUp hIns hO hS h130 B D c A φ0 hA K1 h1 (h12.trans h2) hsol1 φ1 hφ1 hcoef hroot H C hC0
    χ1 _ hχ1 hold1
  exact core_fin (h1 := h1) (h12 := h12) (h2 := h2) C lm hlm T2 τT Θ Θ' Q zq hUp h63u hS lsurj hC0 hQm hQc hQz x2 hzx
    hιc hιinj L τ hτ hsm lm2 lsurj2 hlm2 hΘΘ' hΘ'Θ hΘS hΘY φ1 χ1 hχ1 hold1 hsimp1 hO1


theorem tail2 [CanP] (hPD : LimitOfDescentsAboveSimpleLimit) (hPT : PTwist) (hPO : OldPointSimpleIntegral) (hPOp : SimplePointsFormNeighbourhood) (hUp : Up) (hIns : AutomorphicInputs) (hO : CoefficientRingProperties)
    (hS : WeightRingProperties) (hTow : BaseChangeTowerProperties) (hT : HeckeBaseChangeHom) (hdesc : DescentsExistUnique) (hform : DescentsToralLevelZero) (h130 : DescendedOldformExists) (h63u : SimplePointUniqueComponent)
    (hLE : SimplePointLimitEigensystem) (hLS : LiesSub) (hSP : SatPow) (h63 : SimplePointEtaleOverBase) {B : Base} {D : Datum B} {c : Coef B} (A : F0 D)
    (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (hA : Seed A c φ0)
    {K1 K2 : Fld} [NumberField K1] [NumberField K2] {h1 : D.kF ≤ K1} {h12 : K1 ≤ K2} {h2 : K2 ≤ D.K} (l : ℕ)
    (hl : l.Prime) (hcyc : ArtinGalois.Data.CycExt l K1 K2) (hsol : Sol K2 D.K) (hsol1 : Sol K1 D.K)
    (hyp456 : (D.sub K2 (h1.trans h12) h2).SatisfiesStandingConditions)
    (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ) (hφ1 : A.IsDesc K1 φ1) (hφ2 : A.IsDesc K2 φ2) (hbc : IsCuspidalBaseChange₃ φ1 φ2)
    (hcoef : ∀ (w : RamanujanSelberg.Pl K1) a i, (B.p : 𝓞 K1) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep)
    (hroot : ∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K1) = 1 → z ∈ Oof B c.Ep)
    {H : Type} (C : Cx (D.sub K1 h1 (h12.trans h2)) c H) (hC0 : C.FamilyComplexHypotheses)
    {H2 : Type} (C2 : Cx (D.sub K2 (h1.trans h12) h2) c H2) (hC20 : C2.FamilyComplexHypotheses) (hcan2 : Canon C2.loci)
    (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c) (x2 : T2.A →+* Ql B.p) (hT2 : T2Data C2.loci φ2 T2 x2)
    (descentField2 : GaloisActsTrivially K1 C2.loci T2)
    (lm : bS (D.sub K1 h1 (h12.trans h2)) c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) (lsurj : Function.Surjective lm)
    (hlm : ∀ s x, IsLimS (D.sub K1 h1 (h12.trans h2)) c s x ↔ lm s = x)
    (lm2 : bS (D.sub K2 (h1.trans h12) h2) c →+* WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c)
    (lsurj2 : Function.Surjective lm2) (hlm2 : ∀ s x, IsLimS (D.sub K2 (h1.trans h12) h2) c s x ↔ lm2 s = x)
    (L : DatumLiesOver (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2)) (hLν : ∀ g, L.ν g = g)
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D.sub K2 (h1.trans h12) h2) c n →+* AbstractLevelHeckeAlgebra (D.sub K1 h1 (h12.trans h2)) c n)
    (τT : bT (D.sub K2 (h1.trans h12) h2) c →+* bT (D.sub K1 h1 (h12.trans h2)) c) (hτ' : IsBaseChangeHeckeMap L τ τT) :
    ∃ (T : Cmp (D.sub K1 h1 (h12.trans h2)) c) (x1 : T.A →+* Ql B.p) (j : T2.A →+* T.A),
    T.IsComp C.loci ∧ (∃ χ, Arith.IsOrigin χ ∧ T.IsPt χ x1 φ1) ∧
    (∀ (T' : Cmp (D.sub K1 h1 (h12.trans h2)) c) (x' : T'.A →+* Ql B.p), T'.IsComp C.loci →
      (∃ χ, Arith.IsOrigin χ ∧ T'.IsPt χ x' φ1) → RingHom.ker T'.π = RingHom.ker T.π) ∧
    (IsLocalRing T.A ∧ Module.Finite (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A ∧
      Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A) ∧
      (∀ (Q : Ideal T.A) [Q.IsPrime], Q = RingHom.ker x1 → Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) Q) ∧
      ∀ t : T.A, (∀ (χ : Arith (D.sub K1 h1 (h12.trans h2))) (x : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
        LimOf χ (x.comp T.π) Fs →
        (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K1, ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x t = 0) →
        t = 0) ∧
    (∀ s : WeightDiamondIwasawaAlgebra D c, j (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A s) =
      algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A s) ∧
    x1.comp j = x2 ∧
    ∀ (w2 : ℕ → RamanujanSelberg.Pl K2) (w : ℕ → RamanujanSelberg.Pl K1) (f : ℕ), Off (D.sub K2 (h1.trans h12) h2) w2 →
      (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w2 n) (w n) f) → PowRoots D.N f (T.H w) ((T2.H w2).map j) := by
  have h61 := hUp.occurringPointsClosed₂
  have hreach : Reach K1 K2 := Relation.ReflTransGen.single ⟨l, hcyc⟩
  have hroot2 := ArtinGaloisProofs.FamilyInductionStep.root_step c K1 K2 h12 h2 hroot
  have hcoef2 := ArtinGaloisProofs.FamilyInductionStep.coef_step hIns hTow hSP c A K1 K2 h1 h12 h2 hreach φ1 φ2 hφ1 hbc hcoef
  obtain ⟨χ2, hχ2, hpt2⟩ := hT2.2.1
  have hsimp2 := (hPO hUp hIns hO hS h130 B D c A φ0 hA K2 (h1.trans h12) h2 hsol φ2 hφ2 hcoef2 hroot2 H2 C2 hC20
    χ2 (x2.comp T2.π) hχ2 hpt2.1).1
  obtain ⟨g, hg, hgs⟩ := hPOp hUp hO hS h63 h63u B _ c φ2 C2.loci hyp456 hcan2 T2 x2 hT2 H2 C2 rfl hC20 hsimp2
  have hPD' := hPD hUp hIns hO hS hTow hT hdesc hform h130 h63u hLE hLS hSP B D c A φ0 hA K1 K2 h1 h12 h2 l hl hcyc hsol
    φ1 φ2 hφ1 hφ2 hbc L hLν τ τT hτ' C2.loci hcan2 T2 x2 hT2 descentField2 H2 C2 rfl hC20
  have hden2 : ∀ a : T2.A, (∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (x' : T2.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
      LimOf χ (x'.comp T2.π) Fs →
      (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl (D.sub K2 (h1.trans h12) h2).K,
        ¬ (D.sub K2 (h1.trans h12) h2).LiesAbovePlaceSet₂ ((D.sub K2 (h1.trans h12) h2).P ∪ (D.sub K2 (h1.trans h12) h2).AuxiliaryPlaceSet₂ n) w →
        UnrAt w (Fs n)) → x' a = 0) → a = 0 := hT2.2.2.2.2.2.2.2
  have hdesc' : ∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (x' : T2.A →+* Ql B.p), IsOfFinOrder χ.μ →
      C2.Simple (D.sub K2 (h1.trans h12) h2).β (x'.comp T2.π) → IsUnramifiedLimitOfForms _ χ (x'.comp T2.π) →
      ∃ (χ1 : Arith (D.sub K1 h1 (h12.trans h2))) (y : bT (D.sub K1 h1 (h12.trans h2)) c →+* Ql B.p),
        IsOfFinOrder χ1.μ ∧ IsUnramifiedLimitOfForms _ χ1 y ∧ y.comp τT = x'.comp T2.π := hPD'
  have hinj0 := j0_inj C lm hlm T2 τT hS h61 hC0 x2 (fun x' => C2.Simple (D.sub K2 (h1.trans h12) h2).β (x'.comp T2.π))
    hden2 ⟨g, hg, hgs⟩ hdesc'
  exact tail (h1 := h1) (h12 := h12) (h2 := h2) hPT hPO hUp hIns hO hS hTow hT hdesc hform h130 h63u hLE hLS hSP A φ0 hA
    l hl hcyc hsol hsol1 φ1 φ2 hφ1 hφ2 hbc hcoef hroot C hC0 C2 hcan2 T2 x2 hT2 descentField2 lm lsurj hlm lm2 lsurj2 hlm2 L hLν
    τ τT hτ' hinj0 χ2 hχ2 hpt2

end ArtinGaloisProofs.DescentMinimalPrime
