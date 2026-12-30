import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.GoodLocus
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble
open scoped TensorProduct
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceBasicProperties
open ArtinGalois.Fam

theorem adjoin_range_finite {R R' T S : Type} [CommRing R] [CommRing R'] [CommRing T] [CommRing S] [Algebra R T]
    [Algebra R' S] [Module.Finite R T] (ρ : T →+* S) (f : R →+* R')
    (h : ∀ r, ρ (algebraMap R T r) = algebraMap R' S (f r)) :
    Module.Finite R' (Algebra.adjoin R' (Set.range ρ)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := T)
  refine Module.Finite.iff_fg.2 (?_ : (Subalgebra.toSubmodule (Algebra.adjoin R' (Set.range ρ))).FG)
  have e : Subalgebra.toSubmodule (Algebra.adjoin R' (Set.range ρ)) = Submodule.span R' (ρ '' ↑s) := by
    rw [Algebra.adjoin_eq_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      have hc : Submonoid.closure (Set.range ρ) ≤ MonoidHom.mrange (ρ : T →* S) :=
        Submonoid.closure_le.2 (le_of_eq rfl)
      intro x hx
      obtain ⟨t, rfl⟩ := hc hx
      show ρ t ∈ Submodule.span R' (ρ '' ↑s)
      have ht : t ∈ Submodule.span R (s : Set T) := hs ▸ Submodule.mem_top
      clear hx
      induction ht using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul, h, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hx
    · refine Submodule.span_mono ?_
      rintro _ ⟨t, -, rfl⟩
      exact Submonoid.subset_closure ⟨t, rfl⟩
  rw [e]
  exact Submodule.fg_span ((s.finite_toSet).image _)

theorem exists_bar_hom {Z Λ : Type} [CommRing Z] [IsDomain Z] [CommRing Λ] [IsDomain Λ] [IsIntegrallyClosed Λ]
    (i : Z →+* Λ) (hi : Function.Injective i) :
    ∃ ψ : (integralClosure Z (FractionRing Z)) →+* Λ, ∀ z, ψ (algebraMap Z _ z) = i z := by
  let i' : Z →+* FractionRing Λ := (algebraMap Λ (FractionRing Λ)).comp i
  have hi' : Function.Injective i' := (IsFractionRing.injective Λ (FractionRing Λ)).comp hi
  let g : FractionRing Z →+* FractionRing Λ := IsFractionRing.lift hi'
  have hg : ∀ z, g (algebraMap Z _ z) = i' z := fun z => IsFractionRing.lift_algebraMap hi' z
  have hr : ∀ x : integralClosure Z (FractionRing Z), ∃ y : Λ, algebraMap Λ (FractionRing Λ) y = g x := by
    intro x
    refine IsIntegrallyClosed.isIntegral_iff.1 ?_
    obtain ⟨q, hq, hq'⟩ := x.2
    refine ⟨q.map i, hq.map i, ?_⟩
    have h1 : Polynomial.eval₂ (g.comp (algebraMap Z (FractionRing Z))) (g x) q = 0 := by
      rw [← Polynomial.hom_eval₂, hq', map_zero]
    rwa [show g.comp (algebraMap Z (FractionRing Z)) = (algebraMap Λ (FractionRing Λ)).comp i from RingHom.ext hg,
      ← Polynomial.eval₂_map] at h1
  choose ψ hψ using hr
  have inj := IsFractionRing.injective Λ (FractionRing Λ)
  refine ⟨{ toFun := ψ, map_one' := ?_, map_mul' := fun x y => ?_, map_zero' := ?_, map_add' := fun x y => ?_ }, fun z => ?_⟩
  · apply inj; rw [hψ, map_one]; exact map_one g
  · apply inj; rw [hψ, map_mul, hψ, hψ]; exact map_mul g _ _
  · apply inj; rw [hψ, map_zero]; exact map_zero g
  · apply inj; rw [hψ, map_add, hψ, hψ]; exact map_add g _ _
  · apply inj
    show algebraMap Λ _ (ψ _) = _
    rw [hψ]; exact hg z

theorem mem_range_of_integral {R T K L : Type} [CommRing R] [CommRing T] [Field K] [IsAlgClosed K] [Field L]
    [Algebra R T] [Module.Finite R T] (κ : K →+* L) (fS : R →+* K) (y : T →+* L)
    (h : ∀ r, y (algebraMap R T r) = κ (fS r)) (t : T) : ∃ k, κ k = y t := by
  let a : Algebra K L := κ.toAlgebra
  have : Algebra.IsIntegral R T := Algebra.IsIntegral.of_finite R T
  obtain ⟨q, hq, hq'⟩ := Algebra.IsIntegral.isIntegral (R := R) t
  have hi : IsIntegral K (y t) := ⟨q.map fS, hq.map fS, by
    rw [Polynomial.eval₂_map, show (algebraMap K L).comp fS = y.comp (algebraMap R T) from (RingHom.ext h).symm,
      ← Polynomial.hom_eval₂, hq', map_zero]⟩
  exact minpoly.mem_range_of_degree_eq_one K (y t)
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi))

variable {B : Base} {D : Datum B} {c : Coef B} [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0}
variable {A : F0 D} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}

theorem extend_slice (hUp : Up) (hF : FamilyThroughAnchorTheorems) (S : Slice a b) (Λ' : Type) [CommRing Λ'] [IsDomain Λ']
    [IsIntegrallyClosed Λ'] [Algebra S.Λ Λ'] [Module.Finite S.Λ Λ'] (P' : Ideal Λ')
    (hinj : Function.Injective (algebraMap S.Λ Λ')) (hP : P'.IsPrime) (hPP : P'.comap (algebraMap S.Λ Λ') = S.P) :
    ∃ (S' : Slice a b) (e : S'.Λ ≃+* Λ'), (∀ t, e (S'.s t) = algebraMap _ _ (S.s t)) ∧
      (∀ u, e (algebraMap (A.IW b.c') S'.Λ u) = algebraMap _ Λ' (algebraMap (A.IW b.c') S.Λ u)) ∧ P'.comap e = S'.P := by
  obtain ⟨-, J, hJ⟩ := good_locus hUp hF 𝓕
  let _ : Algebra (A.IW b.c') Λ' := ((algebraMap S.Λ Λ').comp (algebraMap (A.IW b.c') S.Λ)).toAlgebra
  have : IsScalarTower (A.IW b.c') S.Λ Λ' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (A.IW b.c') S.Λ := S.fin
  refine ⟨{ Λ := Λ', inj := hinj.comp S.inj, fin := Module.Finite.trans S.Λ Λ',
            s := (algebraMap S.Λ Λ').comp S.s,
            sO := fun o o' h => congrArg (algebraMap S.Λ Λ') (S.sO o o' h),
            sG := fun w e => congrArg (algebraMap S.Λ Λ') (S.sG w e),
            good := ?_, P := P', prime := hP, ov := ?_ }, RingEquiv.refl Λ', fun _ => rfl, fun _ => rfl, rfl⟩
  · obtain ⟨r, hr, hr'⟩ := (hJ (FractionRing S.Λ)
      ((((algebraMap S.Λ (FractionRing S.Λ)).comp (S.s.comp 𝓕.toW))).comp (algebraMap 𝓕.A 𝓕.TT))).1 S.good
    exact (hJ (FractionRing Λ')
      ((((algebraMap Λ' (FractionRing Λ')).comp (((algebraMap S.Λ Λ').comp S.s).comp 𝓕.toW))).comp
        (algebraMap 𝓕.A 𝓕.TT))).2 ⟨r, hr, fun h0 => hr' (by
          have h1 := (map_eq_zero_iff _ (IsFractionRing.injective Λ' (FractionRing Λ'))).1 h0
          have h2 := (map_eq_zero_iff _ hinj).1 h1
          exact (congrArg (algebraMap S.Λ (FractionRing S.Λ)) h2).trans (map_zero _))⟩
  · rw [← Ideal.comap_comap, hPP]; exact S.ov

def rho (S : Slice a b) : 𝓕.A →+* S.Λ := (S.s.comp 𝓕.toW).comp (algebraMap 𝓕.A 𝓕.TT)

theorem rho_eq (hO : CoefficientRingProperties) (hS : WeightRingProperties) (S : Slice a b) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (r : WeightDiamondIwasawaAlgebra D c) :
    rho S (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A r) = base S (f r) :=
  base_eq hO hS S f hf r

theorem exists_image (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hj : Function.Injective a.j) (S : Slice a b) :
    ∃ (Z : Over b 𝓕.A) (i : Z.Z →+* S.Λ), Function.Injective i ∧
      (∀ u, i (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z u) = base S u) ∧ ∀ t, i (Z.ρ t) = rho S t := by
  refine ((hS B D c).2.2.2.2.2.1 b).exists.elim fun f hf => ?_
  let _ : Algebra (WeightIwasawaAlgebra D b.c') S.Λ := (base S).toAlgebra
  have : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.A := 𝓕.fin
  let Zs := Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range (rho S))
  let ρZ : 𝓕.A →+* Zs := (rho S).codRestrict Zs.toSubring fun t => Algebra.subset_adjoin ⟨t, rfl⟩
  have hgen : Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range ρZ) = ⊤ := by
    apply Subalgebra.map_injective (f := Zs.val) Subtype.val_injective
    rw [Algebra.map_top, Subalgebra.range_val, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  exact ⟨{ Z := Zs, ρ := ρZ, inj := fun x y h => base_injective hS hj S (congrArg Subtype.val h),
           fin := adjoin_range_finite (rho S) f (rho_eq hO hS S f hf), gen := hgen },
    Zs.val.toRingHom, Subtype.val_injective, fun _ => rfl, fun _ => rfl⟩

theorem exists_ext_hom (S : Slice a b) (Z : Over b 𝓕.A) (i : Z.Z →+* S.Λ) (hi : Function.Injective i)
    (hib : ∀ u, i (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z u) = base S u) (hiρ : ∀ t, i (Z.ρ t) = rho S t) :
    ∃ z : Z.ext (oW b.c') →+* S.Λ,
      (∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = S.s (𝓕.toW (algebraMap _ _ t))) ∧
      ∀ u, z (Z.eR _ u) = algebraMap (A.IW b.c') _ (iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u) :=
  (exists_bar_hom i hi).elim fun ψ hψ =>
    (ArtinGaloisProofs.F8_zero.existsUnique_lift (R := WeightIwasawaAlgebra D b.c') (T := Via Z.bB)
      (S := Via (S := WeightIwasawaAlgebra D b.c') (Iwasawa.mapCoeff (WeightGroup D) (oW b.c'))) ψ
      ((algebraMap (A.IW b.c') S.Λ).comp (iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1))
      (RingHom.ext fun u => ((hψ (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z u)).trans (hib u)).trans
        (congrArg (algebraMap (A.IW b.c') S.Λ) (iwasawaAlgebraMap_mapCoeff (oW b.c') a.j a.hj.1 u)).symm)).exists.elim
      fun z hz => ⟨z, fun t => (RingHom.congr_fun hz.1 (Z.bT t)).trans ((hψ (Z.ρ t)).trans (hiρ t)),
        fun u => RingHom.congr_fun hz.2 u⟩

theorem image_isFamily (hUp : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (S : Slice a b) (Z : Over b 𝓕.A)
    (i : Z.Z →+* S.Λ) (hi : Function.Injective i)
    (hib : ∀ u, i (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z u) = base S u) (hiρ : ∀ t, i (Z.ρ t) = rho S t) : 𝓕.IsGoodComponent Z :=
  ⟨fun f hf r => hi ((hiρ _).trans ((rho_eq hO hS S f hf r).trans (hib _).symm)),
    (good_locus hUp hF 𝓕).2.elim fun _ hJ =>
      ((hJ (FractionRing S.Λ) ((algebraMap S.Λ (FractionRing S.Λ)).comp (rho S))).1 S.good).elim fun r hr =>
        (hJ (FractionRing Z.Z) ((algebraMap Z.Z (FractionRing Z.Z)).comp Z.ρ)).2 ⟨r, hr.1, fun h0 => hr.2
          ((congrArg (algebraMap S.Λ (FractionRing S.Λ))
            ((hiρ r).symm.trans ((congrArg i ((map_eq_zero_iff _
              (IsFractionRing.injective Z.Z (FractionRing Z.Z))).1 h0)).trans (map_zero i)))).trans (map_zero _))⟩⟩

theorem exists_family (hUp : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (hj : Function.Injective a.j) (S : Slice a b) :
    ∃ (Z : Over b 𝓕.A) (z : Z.ext (oW b.c') →+* S.Λ), 𝓕.IsGoodComponent Z ∧
      (∀ t : 𝓕.A, z (Z.eL _ (Z.bT t)) = S.s (𝓕.toW (algebraMap _ _ t))) ∧
      ∀ u, z (Z.eR _ u) = algebraMap (A.IW b.c') _ (iwasawaAlgebraMap (RingHom.id _) a.j a.hj.1 u) :=
  (exists_image hO hS hj S).elim fun Z h => h.elim fun i hi =>
    (exists_ext_hom S Z i hi.1 hi.2.1 hi.2.2).elim fun z hz =>
      ⟨Z, z, image_isFamily hUp hO hS hF S Z i hi.1 hi.2.1 hi.2.2, hz⟩

theorem exists_hyper (hUp : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (S : Slice a b) :
    ∃ h : S.Λ, h ≠ 0 ∧ ∀ X : S.Λ →+* PadicComplexUltrapower B.p, S.IsFiniteOrderSlicePoint X → X h ≠ 0 → 𝓕.ClW (X.comp S.s) := by
  obtain ⟨hfin, J, hJ⟩ := good_locus hUp hF 𝓕
  have : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := hfin
  obtain ⟨r, hr, hr'⟩ := (hJ (FractionRing S.Λ)
    ((((algebraMap S.Λ (FractionRing S.Λ)).comp (S.s.comp 𝓕.toW))).comp (algebraMap 𝓕.A 𝓕.TT))).1 S.good
  refine ⟨S.s (𝓕.toW (algebraMap 𝓕.A 𝓕.TT r)),
    fun h0 => hr' ((congrArg (algebraMap S.Λ (FractionRing S.Λ)) h0).trans (map_zero _)), fun X hX hne => ?_⟩
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c).1
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ((WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin n → ℤ_[B.p])) :=
    ⟨_, ArtinGaloisProofs.F8_zero.exists_torusEquiv eW⟩
  have : IsFiniteZpModule B.p (WeightGroup D × Dg D) := ArtinGaloisProofs.F8_zero.zpFinite e
  obtain ⟨_, _, -, -, hPW, hPO⟩ := coefficientRings_properties hO c
  let F : SrW D c →+* PadicComplexUltrapower B.p := (X.comp S.s).comp 𝓕.sW
  have hle := (hO B c).2 b.c' b.le
  have hFA : ∀ w : c.WW, F (algebraMap c.WW _ w) = w.1 := fun w =>
    (congrArg X (S.sO w ⟨w.1, hle w.2⟩ rfl)).trans (hX.1 ⟨w.1, hle w.2⟩)
  obtain ⟨M, hM, hM'⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  have hFG : ∀ g, IsOfFinOrder (F (Iwasawa.of c.WW g)) := by
    intro g
    show IsOfFinOrder (X (S.s (𝓕.sW (Iwasawa.of c.WW (g.1, g.2)))))
    rw [S.sG g.1 g.2, map_mul, map_mul]
    refine (hX.2 (a.j g.1)).mul (isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, ?_⟩)
    have hd : (b.δ g.2 : b.c'.O) ^ M = 1 := by
      rw [← Units.val_pow_eq_pow_val, show b.δ g.2 ^ M = 1 from DFunLike.congr_fun hM' g.2, Units.val_one]
    rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, hd, map_one, map_one, map_one, map_one]
  obtain ⟨θ, hθ, hθF⟩ := ArtinGaloisProofs.F8_zero.exists_fin_char (cstQ B.p) e F hFG
  obtain ⟨χ, hμ, fS, hfS, hfθ⟩ := ArtinGaloisProofs.F8_zero.exists_char_point (c := c) hS θ hθ
  have hk := ArtinGaloisProofs.F8_zero.char_key e θ hθ (oW c) (cstQ B.p) (Oof B c.Ep).subtype (ArtinGalois.Fam.WW (Oof B c.Ep)).subtype
    (fun o => coe_oW c o) fS hfS.1 hfθ F hFA fun g => (hθF g).symm
  let y : 𝓕.TT →+* PadicComplexUltrapower B.p := (X.comp S.s).comp 𝓕.toW
  have hy : ∀ r, y (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT r) = cstQ B.p (fS r) := fun r =>
    (congrArg (X.comp S.s) (ArtinGaloisProofs.F8_zero.one_tmul_mapCoeff 𝓕 r).symm).trans (RingHom.congr_fun hk.1 r)
  choose x hx using mem_range_of_integral (cstQ B.p) fS y hy
  have inj := (cstQ B.p).injective
  let x' : 𝓕.TT →+* Ql B.p :=
    { toFun := x
      map_one' := inj (by rw [hx, map_one, map_one])
      map_mul' := fun u v => inj (by rw [hx, map_mul, map_mul, hx, hx])
      map_zero' := inj (by rw [hx, map_zero, map_zero])
      map_add' := fun u v => inj (by rw [hx, map_add, map_add, hx, hx]) }
  have hxS : x'.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = fS :=
    RingHom.ext fun r => inj ((hx _).trans (hy r))
  refine ⟨χ, x', ⟨(hJ (Ql B.p) (x'.comp (algebraMap 𝓕.A 𝓕.TT))).2 ⟨r, hr, fun h0 => hne ?_⟩, hμ, hxS ▸ hfS⟩,
    fun t => (hx t).symm, fun w => hFA w⟩
  exact (hx _).symm.trans ((congrArg (cstQ B.p) h0).trans (map_zero _))

end ArtinGaloisProofs.SliceBasicProperties
