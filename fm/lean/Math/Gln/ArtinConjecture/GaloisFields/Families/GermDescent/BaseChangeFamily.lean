import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.PowerRelationAtPlace
import Gln.ArtinConjecture.GaloisFields.Statements.Germs.GermData

set_option autoImplicit false

open Polynomial Filter ArtinGalois.Fam ArtinGalois.BImp
open scoped NumberField Classical

noncomputable section

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

theorem exists_place_asIdeal_eq_under₂ {K : DworkFamily.St.Fld} [NumberField K] (P : Ideal DworkFamily.St.Zb) [hP : P.IsMaximal] :
    ∃ w : RamanujanSelberg.Pl K, w.asIdeal = P.under (𝓞 K) :=
  ⟨⟨P.under (𝓞 K), (Ideal.IsMaximal.under (𝓞 K) P).isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField (Ideal.IsMaximal.under (𝓞 K) P) (NumberField.RingOfIntegers.not_isField K)⟩, rfl⟩

theorem qN_eq_absNorm₃ {K : DworkFamily.St.Fld} [NumberField K] (P : Ideal DworkFamily.St.Zb) (w : RamanujanSelberg.Pl K) (hw : w.asIdeal = P.under (𝓞 K)) :
    DworkFamily.St.qN K P = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hw]
  rfl

theorem p_not_mem {K : DworkFamily.St.Fld} [NumberField K] (P : Ideal DworkFamily.St.Zb) (w : RamanujanSelberg.Pl K) (hw : w.asIdeal = P.under (𝓞 K))
    (p : ℕ) (hp : (p : DworkFamily.St.Zb) ∉ P) : (p : 𝓞 K) ∉ w.asIdeal := by
  rw [hw, Ideal.under, Ideal.mem_comap, map_natCast]
  exact hp

theorem toE_injective₄ {p : ℕ} [Fact p.Prime] (E : LocalLiftingRing.Cf p) : Function.Injective (toE E) := fun a b hab =>
  Subtype.ext (by have := congrArg Subtype.val hab; exact this)

theorem mvPowerSeries_map_toE_injective {p : ℕ} [Fact p.Prime] (E : LocalLiftingRing.Cf p) (ι : Type) :
    Function.Injective (MvPowerSeries.map (σ := ι) (toE E)) := fun a b hab => by
  ext n
  have := congrArg (MvPowerSeries.coeff n) hab
  simp only [MvPowerSeries.coeff_map] at this
  exact congrArg Subtype.val (toE_injective₄ E this)

def integralSeriesEquiv {p : ℕ} [Fact p.Prime] (E : LocalLiftingRing.Cf p) (ι : Type) :
    MvPowerSeries ι (LocalLiftingRing.OE E) ≃+* (MvPowerSeries.map (σ := ι) (toE E)).range :=
  RingEquiv.ofBijective (MvPowerSeries.map (σ := ι) (toE E)).rangeRestrict
    ⟨fun a b hab => mvPowerSeries_map_toE_injective E ι (congrArg Subtype.val hab), (MvPowerSeries.map (toE E)).rangeRestrict_surjective⟩

def liftToIntegralSeries {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p} {ι R : Type} [CommRing R] (F : R →+* MvPowerSeries ι E)
    (hF : ∀ x, ∃ u, F x = MvPowerSeries.map (toE E) u) : R →+* MvPowerSeries ι (LocalLiftingRing.OE E) :=
  (integralSeriesEquiv E ι).symm.toRingHom.comp
    (F.codRestrict _ fun x => by obtain ⟨u, hu⟩ := hF x; exact RingHom.mem_range.2 ⟨u, hu.symm⟩)

theorem map_liftToIntegralSeries {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p} {ι R : Type} [CommRing R] (F : R →+* MvPowerSeries ι E)
    (hF : ∀ x, ∃ u, F x = MvPowerSeries.map (toE E) u) (x : R) :
    F x = MvPowerSeries.map (toE E) (liftToIntegralSeries F hF x) := by
  have h := (integralSeriesEquiv E ι).apply_symm_apply
    ((F.codRestrict _ fun x => by obtain ⟨u, hu⟩ := hF x; exact RingHom.mem_range.2 ⟨u, hu.symm⟩) x)
  exact (congrArg Subtype.val h).symm

def H1 (U : ArtinGalois.JG.At) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (h : U.Gr.D.kF ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (h' : K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Gr.D.K)
    (T : Cmp (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) (P : Ideal DworkFamily.St.Zb) : T.A[X] :=
  if hw : ∃ w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F), w.asIdeal = P.under (𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) then
    reflect U.Gr.D.N (T.H fun _ => hw.choose) else 1

def ClosedPointRootsOn (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (h : U.Gr.D.kF ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (h' : K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Gr.D.K)
    (T : Cmp (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) (g1 : T.A →+* Germ U.Gr.D U.c) : Prop :=
  ∀ (P : Ideal DworkFamily.St.Zb) (f : ℕ), P.IsMaximal → (U.B.p : DworkFamily.St.Zb) ∉ P →
      DworkFamily.St.qN (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt) P = DworkFamily.St.qN (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) P ^ f →
      ∀ φ, DworkFamily.St.IsFrob (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt) P φ →
      IsRootPowerPolynomial f (((H1 U K0 h h' T P).map ((ArtinGalois.JG.GermOf U V).pt0.comp (V.j.comp g1))).map
          (algebraMap U.S.E (DworkFamily.St.Ql U.B.p)))
        (Finset.univ.val.map fun a => X - C ((U.Δ.d8.ψ ((U.Δ.d8.s a)⁻¹ * φ⁻¹ * U.Δ.d8.s a)).val 0 0 :
          DworkFamily.St.Ql U.B.p)).prod

def IsobaricPointsOn (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (h : U.Gr.D.kF ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (h' : K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Gr.D.K)
    (T : Cmp (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) (g1 : T.A →+* Germ U.Gr.D U.c) : Prop :=
  ∀ y : T.A →+* DworkFamily.St.Ql U.B.p,
      y.comp (algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A) =
        (algebraMap U.S.E (DworkFamily.St.Ql U.B.p)).comp ((ArtinGalois.JG.GermOf U V).pt0.comp ((V.j.comp g1).comp
          (algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A))) →
      ∃ Sm : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F),
      ∀ (P : Ideal DworkFamily.St.Zb) (v : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)), P.IsMaximal → (U.B.p : DworkFamily.St.Zb) ∉ P →
        v.asIdeal = P.under (𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) → ∃ a, ArtinGalois.Aut.IsobaricHasSatakeParameter Sm v a ∧
          (H1 U K0 h h' T P).map y = ((a.map fun z => X - C z).prod).map U.Δ.d3.ι.symm.toRingHom

theorem hecke_compatibility_of_base_change_family (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (h : U.Gr.D.kF ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (h' : K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Gr.D.K)
    (T : Cmp (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) [IsLocalRing T.A]
    (hfin : Module.Finite (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A)
    (e : U.Gr.fam.A →+* T.A)
    (he : ∀ s : WeightDiamondIwasawaAlgebra U.Gr.D U.c, e (algebraMap _ _ s) = algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) _ s)
    (hpow : ∀ (w' : ℕ → RamanujanSelberg.Pl U.Gr.D.K) (w : ℕ → RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) (f : ℕ), Off U.Gr.D w' →
      (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) f) → PowRoots U.Gr.D.N f (T.H w) ((U.Gr.fam.H w').map e))
    (g1 : T.A →+* Germ U.Gr.D U.c) (hg1e : ToGerm U.Gr.fam.x0 (g1.comp e))
    (intg : ∀ s : WeightDiamondIwasawaAlgebra U.Gr.D U.c, ∃ u, V.j (V.g (algebraMap (WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT s)) =
      MvPowerSeries.map (toE U.S.E) u)
    (F2b : ClosedPointRootsOn U V K0 h h' T g1) (F2c : IsobaricPointsOn U V K0 h h' T g1) :
    ImpF2 U.Δ.d8 U.Δ.d9 U.S.E (ArtinGalois.JG.GermOf U V) K0 := by
  have : IsDomain (MvPowerSeries U.Δ.d11.gs U.S.E) := NoZeroDivisors.to_isDomain _
  have horig : U.Gr.fam.χ0.IsOrigin :=
    (((U.hF.f10_1 U.B U.Gr.D U.Gr.A U.c U.Gr.φ0 U.Gr.seed).2 _ U.Gr.fam.can).2 U.Gr.fam).1
  have huniq : g1.comp e = V.g.comp (algebraMap U.Gr.fam.A U.Gr.fam.TT) := by
    obtain ⟨x, hx0, hxg⟩ := V.toGerm
    have hg : ToGerm U.Gr.fam.x0 (V.g.comp (algebraMap U.Gr.fam.A U.Gr.fam.TT)) :=
      ⟨fun o => hxg.1 o, fun w => hxg.2.1 w, fun i => hxg.2.2.1 i, fun t => by
        rw [RingHom.comp_apply, hxg.2.2.2, ← RingHom.comp_apply, hx0]⟩
    have h9 := U.hF.f9_2b U.B U.Gr.D U.c U.Gr.𝔊 U.Gr.φ0 U.Gr.fam horig
    exact h9.1.unique hg1e hg
  have hsO : ∀ x : WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c,
      V.j (g1 (algebraMap _ T.A x)) = V.j (V.g (algebraMap (WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT x)) := by
    intro x
    rw [← he x, ← RingHom.comp_apply g1 e, huniq]
    rfl
  have hint : ∀ x, ∃ u, ((V.j.comp g1).comp (algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A)) x =
      MvPowerSeries.map (toE U.S.E) u := fun x => by
    obtain ⟨u, hu⟩ := intg x
    exact ⟨u, (hsO x).trans hu⟩
  refine ⟨⟨T.A, WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c, inferInstance, inferInstance, inferInstance,
    inferInstance, algebraMap _ T.A, (V.j.comp g1).comp (algebraMap _ T.A), liftToIntegralSeries ((V.j.comp g1).comp (algebraMap _ T.A)) hint,
    (ArtinGalois.JG.GermOf U V).pt0.comp ((V.j.comp g1).comp (algebraMap _ T.A)), V.j.comp g1, H1 U K0 h h' T,
    ?_, rfl, rfl, ?_, ?_, F2b, F2c⟩⟩
  · rw [show (algebraMap (WeightDiamondIwasawaAlgebra (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) h h') U.c) T.A).toAlgebra = T.alg from
      Algebra.algebra_ext _ _ fun _ => rfl]
    exact hfin
  · intro x
    exact map_liftToIntegralSeries _ hint x
  · intro P f hPm hpP hq
    have := hPm
    have h1 : ∃ w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F), w.asIdeal = P.under (𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) :=
      exists_place_asIdeal_eq_under₂ P
    have hK : ∃ w : RamanujanSelberg.Pl U.Gr.D.K, w.asIdeal = P.under (𝓞 U.Gr.D.K) := exists_place_asIdeal_eq_under₂ P
    have eH : (ArtinGalois.JG.GermOf U V).H P = ((U.Gr.fam.FamilyHeckePolynomial fun _ => hK.choose).map (V.j.comp V.g)).reverse := dif_pos hK
    have eH1 : H1 U K0 h h' T P = reflect U.Gr.D.N (T.H fun _ => h1.choose) := dif_pos h1
    rw [eH, eH1]
    have hoff : Off U.Gr.D fun _ => hK.choose :=
      ArtinGaloisProofs.FamilyInductionBase.off_const U.Gr.seed.2.1 hK.choose (p_not_mem P _ hK.choose_spec U.B.p hpP)
    rw [← U.hK, qN_eq_absNorm₃ P _ hK.choose_spec, qN_eq_absNorm₃ P _ h1.choose_spec] at hq
    have hf : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h0 | h0
      · rw [h0, pow_zero] at hq
        have := ArtinGaloisProofs.FamilyInductionBase.one_lt_norm hK.choose
        omega
      · exact h0
    have hov : ∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree ((fun _ => hK.choose) n) ((fun _ => h1.choose) n) f :=
      Eventually.of_forall fun _ => ⟨⟨P, hPm, hK.choose_spec.symm, h1.choose_spec.symm⟩, hq⟩
    have het : (V.j.comp g1).comp e = (V.j.comp V.g).comp (algebraMap U.Gr.fam.A U.Gr.fam.TT) := by
      rw [RingHom.comp_assoc, huniq, RingHom.comp_assoc]
    exact exists_charpoly_pow_at_place U.Gr.fam T e (V.j.comp V.g) (V.j.comp g1) het (fun _ => h1.choose) hK.choose hoff f hf
      (hpow _ _ f hoff hov)

end ArtinGaloisProofs.ReflectedHeckePolynomial
