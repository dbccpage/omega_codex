import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.MinimalPrime
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem in_step {B : Base} {D : Datum B} {K1 K2 : Fld} [NumberField K1] [NumberField K2] {h1 : D.kF ≤ K1}
    {h12 : K1 ≤ K2} {h2 : K2 ≤ D.K} (w2 : ℕ → RamanujanSelberg.Pl K2) (w : ℕ → RamanujanSelberg.Pl K1) (f : ℕ) (n : ℕ)
    (hn2 : ¬ (D.sub K2 (h1.trans h12) h2).LiesAbovePlaceSet₂ (↑(D.sub K2 (h1.trans h12) h2).S0 ∪ (D.sub K2 (h1.trans h12) h2).AuxiliaryPlaceSet₂ n) (w2 n))
    (hov : LiesOverWithResidueDegree (w2 n) (w n) f) :
    ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ (↑(D.sub K1 h1 (h12.trans h2)).S0 ∪ (D.sub K1 h1 (h12.trans h2)).AuxiliaryPlaceSet₂ n) (w n) := by
  rintro ⟨v, hv, hwv⟩
  apply hn2
  obtain ⟨P, hPm, hP2, hP1⟩ := hov.1
  exact ⟨v, hv, P, hPm, hP2, ArtinGaloisProofs.F13_zero.under_eq_of_over (D.sub K1 h1 (h12.trans h2)).hFK hwv P hPm hP1⟩


section Fin
variable {B : Base} {D : Datum B} {c : Coef B} {K1 K2 : Fld} [NumberField K1] [NumberField K2] {h1 : D.kF ≤ K1}
  {h12 : K1 ≤ K2} {h2 : K2 ≤ D.K} {H : Type} (C : Cx (D.sub K1 h1 (h12.trans h2)) c H)
  (lm : bS (D.sub K1 h1 (h12.trans h2)) c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c)
  (hlm : ∀ s x, IsLimS (D.sub K1 h1 (h12.trans h2)) c s x ↔ lm s = x)
  (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c)
  (τT : bT (D.sub K2 (h1.trans h12) h2) c →+* bT (D.sub K1 h1 (h12.trans h2)) c)
  (Θ Θ' : bT (D.sub K1 h1 (h12.trans h2)) c →+* bT (D.sub K1 h1 (h12.trans h2)) c)
  (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))
  (zq : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT →+* Ql B.p)

theorem core_fin [CanP] (hUp : Up) (h63u : SimplePointUniqueComponent) (hS : WeightRingProperties) (lsurj : Function.Surjective lm) (hC0 : C.FamilyComplexHypotheses)
    [Q.IsPrime] (hQm : Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))
    (hQc : Q.comap (j0 C lm hlm T2 τT) = ⊥) (hQz : Q ≤ RingHom.ker zq) (x2 : T2.A →+* Ql B.p)
    (hzx : zq.comp (j0 C lm hlm T2 τT) = x2)
    (hιc : ∀ a : WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c, j0 C lm hlm T2 τT (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A a) =
      Ideal.Quotient.mk (DescentLimitClosureIdeal C lm hlm T2 τT) (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a))
    (hιinj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A))
    (L : DatumLiesOver (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2))
    (τ : ∀ n, AbstractLevelHeckeAlgebra (D.sub K2 (h1.trans h12) h2) c n →+* AbstractLevelHeckeAlgebra (D.sub K1 h1 (h12.trans h2)) c n) (hτ : IsBaseChangeHeckeMap L τ τT)
    (hsm : ∀ x, L.sm c x = x) (lm2 : bS (D.sub K2 (h1.trans h12) h2) c →+* WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c)
    (lsurj2 : Function.Surjective lm2) (hlm2 : ∀ s x, IsLimS (D.sub K2 (h1.trans h12) h2) c s x ↔ lm2 s = x)
    (hΘΘ' : ∀ t, Θ (Θ' t) = t) (hΘ'Θ : ∀ t, Θ' (Θ t) = t) (hΘS : Θ.comp (levelwiseAlgebraMap _ c) = levelwiseAlgebraMap _ c)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT ∧ y.comp Θ' ∈ LimitsOfDescents T2 τT ∧ (y.comp Θ).comp τT = y.comp τT)
    (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (χ1 : Arith (D.sub K1 h1 (h12.trans h2))) (hχ1 : χ1.IsOrigin)
    (hold1 : IsOldFormLimitPoint χ1 (((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ) φ1)
    (hsimp1 : C.Simple (D.sub K1 h1 (h12.trans h2)).β (((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ))
    (hO1 : ∀ t, (((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ) t ∈ Oof B c.Ep) :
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
  have hΘY1 : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT := fun y hy => (hΘY y hy).1
  obtain ⟨ψ1, hψ1, hψQ, hmin, hinj, t63, t63'⟩ := core_pre (h1 := h1) (h12 := h12) (h2 := h2) C lm hlm T2 τT Θ Q zq
    hUp h63u hS lsurj hC0 hQc hQz hιc hιinj hΘS hΘY1 hsimp1
  haveI := isPrime_Qf C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY1
  let T := ArtinGaloisProofs.FamilyInductionStep.domainQuotient C lm hlm lsurj (DescentComponentPrime C lm hlm T2 τT Θ Q)
  have hψQ' : ∀ a ∈ DescentComponentPrime C lm hlm T2 τT Θ Q, ψ1 a = 0 := fun a ha => hψQ ha
  let x1 : T.A →+* Ql B.p := Ideal.Quotient.lift (DescentComponentPrime C lm hlm T2 τT Θ Q) ψ1 hψQ'
  have hlift : ∀ u, x1 (Ideal.Quotient.mk (DescentComponentPrime C lm hlm T2 τT Θ Q) u) = ψ1 u :=
    fun u => Ideal.Quotient.lift_mk (DescentComponentPrime C lm hlm T2 τT Θ Q) ψ1 hψQ'
  have hx1 : x1.comp T.π = ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ :=
    RingHom.ext fun t => (hlift _).trans (RingHom.congr_fun hψ1 t)
  refine ⟨T, x1, jm C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY1,
    ArtinGaloisProofs.FamilyInductionStep.domainQuotient_isComponent C lm hlm h61 hC0 lsurj _ hmin, ⟨χ1, hχ1, by rw [hx1]; exact hold1, fun a => ?_⟩, ?_,
    ⟨t63.2.1, t63.2.2, hinj, ?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := T.surj a
    rw [← RingHom.comp_apply x1, hx1]; exact hO1 t
  · rintro T' x' hT' ⟨χ', hχ', hpt'⟩
    have e : χ' = χ1 := ArtinGaloisProofs.FamilyInductionBase.origin_unique c hS hχ' hχ1
    subst e
    refine ArtinGaloisProofs.FamilyInductionStep.ker_eq_ker_domainQuotient C lm hlm h61 hC0 lsurj _ ψ1 t63.1 T' hT' x' ?_
    rw [ArtinGaloisProofs.FamilyInductionBase.isOldFormLimitPoint_unique hS hpt'.1 hold1, ← hψ1]
    rfl
  · exact ArtinGaloisProofs.FamilyInductionStep.etale2 D c K1 h1 (h12.trans h2) H C lm lsurj hlm _ ψ1 t63.1 t63' x1
      hlift
  · exact fun u hu => limits_dense_descentComponentPrime C lm hlm T2 τT Θ Θ' Q lsurj hS h61 hC0 hΘY1 (fun y hy => (hΘY y hy).2.1) hΘΘ' hΘ'Θ
      hQm u hu
  · intro s
    obtain ⟨s', hs'⟩ := lsurj2 s
    have hl2 : IsLimS _ c s' s := (hlm2 s' s).2 hs'
    obtain ⟨s1, hs1, hl1⟩ := hτ.2.1 s' s hl2
    have e2 : lm s1 = s := ((hlm s1 _).1 hl1).trans (hsm s)
    rw [← T2.compat s' s hl2]
    refine (jm_pi_eq_mk_pi0 C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY1 (levelwiseAlgebraMap _ c s')).trans ?_
    rw [hs1, pi0_levelwiseAlgebraMap]
    exact congrArg (fun a => Ideal.Quotient.mk (DescentComponentPrime C lm hlm T2 τT Θ Q)
      (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) a)) e2
  · exact componentPoint_comp_jm C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY1 (fun y hy => (hΘY y hy).2.2) zq x2 hzx ψ1 hψ1 x1
      hlift
  · intro w2 w f hoff hov
    have hjπ : (jm C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY1).comp T2.π = T.π.comp τT :=
      RingHom.ext fun t => jm_pi_eq_mk_pi0 C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY1 t
    have e : (T2.H w2).map (jm C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY1) = ((LimitHeckePolynomial₂ _ c w2).map τT).map T.π := by
      rw [Cmp.H, Polynomial.map_map, hjπ, Polynomial.map_map]
      rfl
    refine e.symm ▸ powRoots_gen T2 τT T.π (fun t ht => ?_) L τ hτ rfl w2 w f hoff hov
      (fun n hn2 hnov => in_step (h1 := h1) (h12 := h12) (h2 := h2) w2 w f n hn2 hnov)
    show Ideal.Quotient.mk _ (pi0 C lm hlm t) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pi0_mem_descentComponentPrime C lm hlm T2 τT Θ Q lsurj hS h61 hC0 hΘY1]
    exact mem_Qb_of_forall_eq_zero C lm hlm T2 τT Θ Q hS h61 hC0 hΘY1 t ht

end Fin
end ArtinGaloisProofs.DescentMinimalPrime
