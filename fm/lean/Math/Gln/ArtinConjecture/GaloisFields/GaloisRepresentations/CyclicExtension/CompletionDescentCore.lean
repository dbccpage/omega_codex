import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.DiagonalPrime
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FrameExistence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.OneVariableSubstitution
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.r14_t
open ArtinGalois.ReciprocityTheoremAssembly

theorem core (hE : CompletedLocalRingNormal) (hF : HatFinite) (hs : ArtinGalois.FA.TwistedTraceHypothesesSpecialPrime) (h12 : ArtinGalois.FA.TwistedTraceLemmaSpecialPrime)
    {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsO p O] {m m' f : ℕ} [NeZero f]
    {T' T : Type} [CommRing T'] [CommRing T] [Algebra (MvPowerSeries (Fin m') O) T']
    [Algebra (MvPowerSeries (Fin m) O) T]
    (hT' : Cover O m' T') (hT : Cover O m T)
    (sm : MvPowerSeries (Fin m') O →ₐ[O] MvPowerSeries (Fin m) O) (b : T' →+* T)
    (hb : ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (sm a))
    (γ : T' ≃+* T') (hinv : ∀ a, b (γ a) = b a)
    (e : MvPowerSeries (Fin m') O ≃ₐ[O] ArtinGalois.FA.B0 O m f) (he1 : ∀ a, ArtinGalois.FA.diag O m f (e a) = sm a)
    (he2 : ∀ a, γ (algebraMap _ T' a) = algebraMap _ T' (e.symm (ArtinGalois.FA.cyclicVariableShift O m f (e a))))
    (P : Ideal T) [P.IsPrime] (P' : Ideal T') [P'.IsPrime] (hP : P' = P.comap b)
    (J : Set (Fin m))
    (hund : und P O m = (maximalIdeal O).map MvPowerSeries.C ⊔ Ideal.span (MvPowerSeries.X '' J))
    (het : ∀ (Q : Ideal T') [Q.IsPrime], Q.comap (algebraMap (MvPowerSeries (Fin m') O) T') = RingHom.ker sm →
      Q ≤ P' → Algebra.IsEtaleAt (MvPowerSeries (Fin m') O) Q)
    (γh : Hat P' →+* Hat P') (hγ : IsHatMap γ.toRingHom P' P' γh)
    (σ' : Hat (und P' O m') →+* Hat P') (hσ' : IsHatMap (algebraMap _ _) _ _ σ')
    (sh : Hat (und P' O m') →+* Hat (und P O m)) (hsh : IsHatMap sm.toRingHom _ _ sh)
    (Φ : Frame O m P) (j : ℕ) (a : Fin j → Hat P') (ha : ∀ l, γh (a l) = a l) (c : Hat P')
    (ix : Fin j → Fin m) :
    {y : Hat P' →+* Φ.𝕂 | y.comp σ' = (Φ.e.comp Φ.σ).comp sh ∧ y.comp γh = y}.Finite ∧ ∃ s,
      ∑ᶠ y ∈ {y : Hat P' →+* Φ.𝕂 | y.comp σ' = (Φ.e.comp Φ.σ).comp sh ∧ y.comp γh = y},
        y c * Φ.wedge (fun l => y (a l)) ix = (f : Φ.𝕂) ^ j * Φ.e (Φ.σ s) := by
  subst hP
  haveI : IsNoetherianRing T' := by
    have := hT'.2.2.2.1; exact Algebra.FiniteType.isNoetherianRing (MvPowerSeries (Fin m') O) T'
  haveI : IsNoetherianRing T := by
    have := hT.2.2.2.1; exact Algebra.FiniteType.isNoetherianRing (MvPowerSeries (Fin m) O) T
  have h𝔮' : und (P.comap b) O m' = (und P O m).comap sm.toRingHom := by
    ext x; simp [und, Ideal.mem_comap, hb]
  set q : Ideal (ArtinGalois.FA.B0 O m f) := (und P O m).comap (ArtinGalois.FA.diag O m f).toRingHom with hqdef
  have hq' : und (P.comap b) O m' = q.comap e.toRingEquiv.toRingHom := by
    rw [h𝔮']; ext x; simp [q, Ideal.mem_comap, he1]
  obtain ⟨ι, hι, hιs⟩ := hat_equiv e.toRingEquiv _ q hq'
  have hker : RingHom.ker (ArtinGalois.FA.diag O m f) ≤ q := by
    intro x hx
    simp only [q, Ideal.mem_comap, RingHom.mem_ker] at hx ⊢
    simp [hx]
  have hspq : ArtinGalois.FA.SpQ O m f q := spq m f _ J hund
  obtain ⟨-, -, hdom, -, ⟨γB, hγB, -⟩, -⟩ := hs p O m f q hker hspq
  have hdiag : sm.toRingHom.comp e.toRingEquiv.symm.toRingHom = (ArtinGalois.FA.diag O m f).toRingHom :=
    RingHom.ext fun x => by
      show sm (e.symm x) = ArtinGalois.FA.diag O m f x
      rw [← he1]; simp
  have hψ0 := hat_comp _ _ _ _ _ ι.symm.toRingHom sh hιs hsh
  rw [hdiag] at hψ0
  set ψ : Hat q →+* Hat (und P O m) := sh.comp ι.symm.toRingHom with hψdef
  have hψ : IsHatMap (ArtinGalois.FA.diag O m f).toRingHom q (und P O m) ψ := hψ0
  have hψs : Function.Surjective ψ := hat_surj hF _ (diag_surj O m f) q (und P O m) ψ hψ
  have hIB : ArtinGalois.FA.LocalizedDiagonalIdeal₂ O m f q = (RingHom.ker (ArtinGalois.FA.diag O m f).toRingHom).map (toHat q) := rfl
  have hIBle : ArtinGalois.FA.LocalizedDiagonalIdeal₂ O m f q ≤ RingHom.ker ψ := by
    rw [hIB, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [RingHom.mem_ker] at hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hψ.2 x, hx, map_zero]
  have hkerψ : RingHom.ker ψ ≤ ArtinGalois.FA.LocalizedDiagonalIdeal₂ O m f q :=
    quot_ker hF (ArtinGalois.FA.diag O m f).toRingHom (diag_surj O m f) (und P O m) ψ hψ (ArtinGalois.FA.LocalizedDiagonalIdeal₂ O m f q) hIB hdom
  let ψbar : ArtinGalois.FA.LocalizedBaseQuotient O m f q →+* Hat (und P O m) :=
    Ideal.Quotient.lift (ArtinGalois.FA.LocalizedDiagonalIdeal₂ O m f q) ψ (fun x hx => hIBle hx)
  have hψbar_inj : Function.Injective ψbar := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hkerψ hz
  have hψbar_surj : Function.Surjective ψbar := by
    intro w
    obtain ⟨x, rfl⟩ := hψs w
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have hpP : (p : T) ∈ P := by
    have h1 : MvPowerSeries.C (p : O) ∈ und P O m := by
      rw [hund]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (ArtinGaloisProofs.ReflectProductPolynomial.p_mem_max p O))
    have h2 : algebraMap _ T (MvPowerSeries.C (p : O)) ∈ P := h1
    rwa [map_natCast, map_natCast] at h2
  obtain ⟨σ0, -, hσu, hσinj, -⟩ := ArtinGaloisProofs.CompleteFrameUniqueness.sigma_factsC hE ArtinGalois.ReciprocityTheoremAssembly.hatBasic_holds hF P hT hpP
  have hσ : Φ.σ = σ0 := hσu _ Φ.hσ
  letI : Algebra (ArtinGalois.FA.LocalizedBaseQuotient O m f q) Φ.𝕂 := ((Φ.e.comp Φ.σ).comp ψbar).toAlgebra
  have hinjK : Function.Injective ((Φ.e.comp Φ.σ).comp ψbar) :=
    Φ.inj.comp ((hσ ▸ hσinj).comp hψbar_inj)
  haveI : FaithfulSMul (ArtinGalois.FA.LocalizedBaseQuotient O m f q) Φ.𝕂 := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjK
  haveI : Algebra.IsAlgebraic (ArtinGalois.FA.LocalizedBaseQuotient O m f q) Φ.𝕂 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q0, hq0, hq0x⟩ := Φ.alg x
    let π : ArtinGalois.FA.LocalizedBaseQuotient O m f q →+* (Φ.e.comp Φ.σ).range := ((Φ.e.comp Φ.σ).rangeRestrict).comp ψbar
    have hπ : Function.Surjective π := (RingHom.rangeRestrict_surjective _).comp hψbar_surj
    obtain ⟨q1, rfl⟩ := Polynomial.map_surjective π hπ q0
    refine ⟨q1, fun h => hq0 (by rw [h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hq0x
    rw [Polynomial.aeval_def]
    exact hq0x
  have hD1 : ∀ i (z : ArtinGalois.FA.LocalizedBaseQuotient O m f q), Φ.D i (algebraMap _ Φ.𝕂 z) ∈ (algebraMap (ArtinGalois.FA.LocalizedBaseQuotient O m f q) Φ.𝕂).range := by
    intro i z
    obtain ⟨w, hw⟩ := Φ.pres i _ ⟨ψbar z, rfl⟩
    obtain ⟨z', rfl⟩ := hψbar_surj w
    exact ⟨z', hw⟩
  have hval : ∀ x, algebraMap (ArtinGalois.FA.LocalizedBaseQuotient O m f q) Φ.𝕂 (Ideal.Quotient.mk _ (ArtinGalois.FA.toB O m f q x)) =
      Φ.e (Φ.σ (toHat _ (ArtinGalois.FA.diag O m f x))) := by
    intro x
    show Φ.e (Φ.σ (ψbar (Ideal.Quotient.mk _ _))) = _
    exact congrArg Φ.e (congrArg Φ.σ (hψ.2 x))
  have hD2 : ∀ i (x x' : ArtinGalois.FA.B0 O m f), ArtinGalois.FA.diag O m f x' = CompatibilityTheory.MvPowerSeries.pderiv O i (ArtinGalois.FA.diag O m f x) →
      Φ.D i (algebraMap (ArtinGalois.FA.LocalizedBaseQuotient O m f q) Φ.𝕂 (Ideal.Quotient.mk _ (ArtinGalois.FA.toB O m f q x))) =
        algebraMap (ArtinGalois.FA.LocalizedBaseQuotient O m f q) Φ.𝕂 (Ideal.Quotient.mk _ (ArtinGalois.FA.toB O m f q x')) := by
    intro i x x' hx
    rw [hval, hval, Φ.ext, hx]
  haveI : Module.Finite (MvPowerSeries (Fin m') O) T' := hT'.2.2.2.1
  haveI : IsNoetherianRing (Localization.AtPrime (P.comap b)) :=
    IsLocalization.isNoetherianRing (P.comap b).primeCompl _ inferInstance
  letI : Algebra (ArtinGalois.FA.BB O m f q) (Hat (P.comap b)) := (σ'.comp ι.symm.toRingHom).toAlgebra
  have hσfin : σ'.Finite := ((hF (MvPowerSeries (Fin m') O) T' (und (P.comap b) O m')).1 (P.comap b) σ' hσ').1
  haveI : Module.Finite (ArtinGalois.FA.BB O m f q) (Hat (P.comap b)) :=
    RingHom.Finite.comp hσfin (RingHom.Finite.of_surjective _ ι.symm.surjective)
  have hPγ : P.comap b = (P.comap b).comap γ.symm.toRingHom := by
    ext x
    have hx := hinv (γ.symm x)
    rw [RingEquiv.apply_symm_apply] at hx
    show b x ∈ P ↔ b (γ.symm x) ∈ P
    rw [hx]
  obtain ⟨G, hG⟩ := hat_exists γ.symm.toRingHom _ _ hPγ
  have h1 : γh.comp G = RingHom.id _ := by
    have := hat_comp _ _ _ _ _ G γh hG hγ
    rw [show γ.toRingHom.comp γ.symm.toRingHom = RingHom.id _ from RingHom.ext (by simp)] at this
    exact hat_ext _ _ _ _ _ this (hat_id _)
  have h2 : G.comp γh = RingHom.id _ := by
    have := hat_comp _ _ _ _ _ γh G hγ hG
    rw [show γ.symm.toRingHom.comp γ.toRingHom = RingHom.id _ from RingHom.ext (by simp)] at this
    exact hat_ext _ _ _ _ _ this (hat_id _)
  let γA : Hat (P.comap b) ≃+* Hat (P.comap b) := RingEquiv.ofRingHom γh G h1 h2
  have hγA : ∀ x, γA (algebraMap (ArtinGalois.FA.BB O m f q) (Hat (P.comap b)) x) =
      algebraMap (ArtinGalois.FA.BB O m f q) (Hat (P.comap b)) (γB x) := by
    have key : γh.comp (σ'.comp ι.symm.toRingHom) = (σ'.comp ι.symm.toRingHom).comp γB.toRingHom := by
      haveI := hγ.1
      haveI := hσ'.1
      haveI := hιs.1
      haveI : IsLocalHom γB.toRingHom := ⟨fun x hx => by have := hx.map γB.symm; simpa using this⟩
      refine ArtinGaloisProofs.LocalCompletionUniversal.ext_hom q _ _ fun x => ?_
      simp only [RingHom.comp_apply]
      have hx : γB.toRingHom (toHat q x) = toHat q (ArtinGalois.FA.cyclicVariableShift O m f x) := hγB x
      rw [hx, hιs.2, hιs.2, hσ'.2, hσ'.2, hγ.2]
      simp [he2]
    intro x
    exact RingHom.congr_fun key x
  have hIBc : ∀ y, toHat q y ∈ ArtinGalois.FA.LocalizedDiagonalIdeal₂ O m f q ↔ ArtinGalois.FA.diag O m f y = 0 := by
    intro y
    constructor
    · intro hy
      have h0 := hIBle hy
      rw [RingHom.mem_ker, hψ.2] at h0
      exact ArtinGaloisProofs.LocalCompletionUniversal.injective (und P O m) (h0.trans (map_zero _).symm)
    · intro hy
      rw [hIB]
      exact Ideal.mem_map_of_mem _ hy
  have hEt : ∀ (Q : Ideal (Hat (P.comap b))) [Q.IsPrime],
      Q.comap (algebraMap (ArtinGalois.FA.BB O m f q) (Hat (P.comap b))) = ArtinGalois.FA.LocalizedDiagonalIdeal₂ O m f q →
      Algebra.IsEtaleAt (ArtinGalois.FA.BB O m f q) Q := by
    intro Q _ hQ
    have hminPrimeLe : Q.comap (toHat (P.comap b)) ≤ P.comap b := by
      intro x hx
      by_contra hn
      have hu := (ArtinGaloisProofs.LocalCompletionUniversal.unit_iff _ x).2 hn
      exact (Ideal.IsPrime.ne_top ‹Q.IsPrime›) (Ideal.eq_top_of_isUnit_mem Q hx hu)
    have hQ0c : (Q.comap (toHat (P.comap b))).comap (algebraMap (MvPowerSeries (Fin m') O) T') =
        RingHom.ker sm := by
      ext x
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      have e1 : toHat (P.comap b) (algebraMap _ T' x) =
          algebraMap (ArtinGalois.FA.BB O m f q) (Hat (P.comap b)) (toHat q (e x)) := by
        show _ = σ' (ι.symm.toRingHom (toHat q (e x)))
        rw [hιs.2, hσ'.2]
        simp
      rw [e1, ← Ideal.mem_comap, hQ, hIBc, he1]
    have h3 := het _ hQ0c hminPrimeLe
    have h4 := ((hF (MvPowerSeries (Fin m') O) T' (und (P.comap b) O m')).1 (P.comap b) σ' hσ').2.2.2 Q h3
    exact @etale_equiv _ _ _ _ _ _ ι.symm σ'.toAlgebra Q _ h4
  obtain ⟨hfin, z, hz⟩ := h12 p O m f q hker hspq γB hγB Φ.𝕂 Φ.D hD1 hD2 (Hat (P.comap b)) γA hγA hEt j a ha c ix
  have hset : {y : Hat (P.comap b) →+* Φ.𝕂 | (∀ x, y (algebraMap (ArtinGalois.FA.BB O m f q) _ x) =
      algebraMap (ArtinGalois.FA.LocalizedBaseQuotient O m f q) Φ.𝕂 (Ideal.Quotient.mk _ x)) ∧ ∀ x, y (γA x) = y x} =
      {y | y.comp σ' = (Φ.e.comp Φ.σ).comp sh ∧ y.comp γh = y} := by
    ext y
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨k1, k2⟩
      refine ⟨RingHom.ext fun w => ?_, RingHom.ext k2⟩
      obtain ⟨x, rfl⟩ := ι.symm.surjective w
      exact k1 x
    · rintro ⟨k1, k2⟩
      exact ⟨fun x => RingHom.congr_fun k1 (ι.symm x), fun x => RingHom.congr_fun k2 x⟩
  rw [hset] at hfin hz
  exact ⟨hfin, ψbar z, hz⟩

end ArtinGaloisProofs.r14_t
