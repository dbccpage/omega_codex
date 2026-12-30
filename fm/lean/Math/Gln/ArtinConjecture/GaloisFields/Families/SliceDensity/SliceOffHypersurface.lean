import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.BaseMap
import Gln.ArtinConjecture.GaloisFields.Families.SliceDensity.GoingDown
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinGalois.Fam ArtinGaloisProofs.F8R_O
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceExistenceAndDensity

theorem eval_mapCoeff {p : ℕ} [Fact p.Prime] {A A' K K' G : Type} [CommRing A] [CommRing A'] [CommRing K] [CommRing K']
    [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p A] (i : A →+* A') (k : K →+* K') (θ : G →* Kˣ)
    (U : OpenSubgroup G) (hU : ∀ g ∈ U, θ g = 1) (F : Iwasawa A' G →+* K') (F0 : Iwasawa A G →+* K)
    (hA : ∀ a, F (algebraMap A' _ (i a)) = k (F0 (algebraMap A _ a)))
    (hG : ∀ g, F (Iwasawa.of A' g) = k (θ g : K)) (hG0 : ∀ g, F0 (Iwasawa.of A g) = (θ g : K))
    (x : Iwasawa A G) : F (Iwasawa.mapCoeff G i x) = k (F0 x) := by
  refine (RingHom.congr_fun (ArtinGaloisProofs.F8_zero.ringHom_ext_open (p := p) U (F := k.comp F0)
    (F' := F.comp (Iwasawa.mapCoeff G i)) (fun g hg => ?_) (fun a => ?_) fun g => ?_) x).symm
  · rw [RingHom.comp_apply, hG0, hU g hg, Units.val_one, map_one]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Iwasawa.mapCoeff_algebraMap, hA]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Iwasawa.mapCoeff_of, hG, hG0]

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0}

theorem exists_good_h (hUp : Up) (hF : FamilyThroughAnchorTheorems) (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ ∃ h : WeightDiamondIwasawaAlgebra D c, h ≠ 0 ∧
      ∀ (L : Type) [Field L] (x : 𝓕.TT →+* L), x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT h) ≠ 0 → 𝓕.Good x := by
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, -, -, -, -, hfinT, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, ⟨a, haJ, ha0⟩, hJ, -⟩, -⟩ := hP
  obtain ⟨h, hh0, ah, hah⟩ := ArtinGaloisProofs.F8_zero.exists_mul_eq (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)
    (RingHom.finite_algebraMap.2 𝓕.fin) a fun ha => ha0 ((congrArg x0 ha).trans (map_zero x0))
  refine ⟨hfinT, h, fun hz => hh0 (by rw [hz, map_zero]), fun L _ x hx => ?_⟩
  exact (hJ L (x.comp (algebraMap 𝓕.A 𝓕.TT))).2 ⟨a, haJ, fun hxa => hx (by
    show x (algebraMap 𝓕.A 𝓕.TT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A h)) = 0
    rw [← hah, map_mul, map_mul, show x (algebraMap 𝓕.A 𝓕.TT a) = 0 from hxa, zero_mul])⟩

theorem sW_injective (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hD : FinOrderCharsZariskiDense) (𝓕 : FamilyThroughAnchor 𝔊 φ0) [Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT] {h : WeightDiamondIwasawaAlgebra D c}
    (hh : h ≠ 0) (hgood : ∀ x : 𝓕.TT →+* Ql B.p, x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT h) ≠ 0 → 𝓕.Good x) :
    Function.Injective 𝓕.sW := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => by_contra fun hs0 => ?_
  obtain ⟨hp, -, hpW⟩ := pcO hO c
  obtain ⟨-, _, _, hcW, -⟩ := WW_isAdicComplete_and_isUnit_iff hO c
  have := hcW
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c).1
  obtain ⟨e⟩ := ArtinGaloisProofs.F8_zero.exists_torusEquiv (r := D.r) eW
  have := ArtinGaloisProofs.F8_zero.zpFinite e
  have : IsDomain (SrW D c) := (ArtinSoluble.Iwasawa.coords c.WW e).toRingEquiv.toMulEquiv.isDomain _
  have hq : s * Iwasawa.mapCoeff _ (oW c) h ≠ 0 := mul_ne_zero hs0
    fun hz => hh (Iwasawa.mapCoeff_injective (ArtinGaloisProofs.F8_zero.coefficientToUltrapower_injective c) (hz.trans (map_zero _).symm))
  let P := Iwasawa.pushEquiv (A := c.WW) e
  obtain ⟨ev, hev⟩ := (hD B c (m + D.r)).2 (P _) ((map_ne_zero_iff _ P.injective).2 hq)
  have hFG : ∀ g, IsOfFinOrder ((ev.comp P.toRingEquiv.toRingHom) (Iwasawa.of c.WW g)) := fun g => by
    have : P (Iwasawa.of c.WW g) = Iwasawa.of c.WW (e g) := Iwasawa.push_of _ g
    show IsOfFinOrder (ev (P _))
    rw [this]; exact hev.2.1 _
  obtain ⟨X, -, hX⟩ := ArtinGaloisProofs.F8_zero.exists_point 𝓕 e hS (ArtinGaloisProofs.F8_zero.exists_lift_TT 𝓕 (ArtinGaloisProofs.F8_zero.TT_inj 𝓕)
    inferInstance) h hgood s (ev.comp P.toRingEquiv.toRingHom) (fun w => (congrArg ev (P.commutes w)).trans (hev.1 w))
    hFG hev.2.2
  exact hX (by rw [hs, map_zero])

theorem toW_algebraMap₂ (𝓕 : FamilyThroughAnchor 𝔊 φ0) (x : WeightDiamondIwasawaAlgebra D c) :
    𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT x) = 𝓕.sW (Iwasawa.mapCoeff _ (oW c) x) :=
  Algebra.TensorProduct.algebraMap_apply'  (R := WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT) (B := SrW D c) x

omit [CanP] in
theorem IW_normal_noetherian_domain_charZero (hO : CoefficientRingProperties) (A : F0 D) (c : Coef B) :
    IsDomain (A.IW c) ∧ IsNoetherianRing (A.IW c) ∧ IsIntegrallyClosed (A.IW c) ∧ CharZero (A.IW c) := by
  obtain ⟨hp, _, _, hc, -⟩ := WW_isAdicComplete_and_isUnit_iff hO c
  have := hc
  have := charZero_wittVectorRing c
  have := ArtinGaloisProofs.F8_zero.zpFinite (ContinuousMulEquiv.refl A.Wax)
  let E := (Iwasawa.coords c.WW (ContinuousMulEquiv.refl A.Wax)).toRingEquiv
  have : IsIntegrallyClosed (MvPowerSeries (Fin A.dW) c.WW) := ArtinSoluble.CA.isIntegrallyClosed_mvPowerSeries _
  have : CharZero (MvPowerSeries (Fin A.dW) c.WW) :=
    charZero_of_injective_ringHom (MvPowerSeries.C_injective (R := c.WW) (σ := Fin A.dW))
  exact ⟨E.toMulEquiv.isDomain _, isNoetherianRing_of_ringEquiv _ E.symm, IsIntegrallyClosed.of_equiv E.symm,
    charZero_of_injective_ringHom (f := E.symm.toRingHom) E.symm.injective⟩

omit [CanP] in
theorem SrW_isDomain_and_isIntegrallyClosed (hO : CoefficientRingProperties) (hS : WeightRingProperties) (D : Datum B) (c : Coef B) :
    IsDomain (SrW D c) ∧ IsIntegrallyClosed (SrW D c) := by
  obtain ⟨hp, _, _, hc, -⟩ := WW_isAdicComplete_and_isUnit_iff hO c
  have := hc
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c).1
  obtain ⟨e⟩ := ArtinGaloisProofs.F8_zero.exists_torusEquiv (r := D.r) eW
  have := ArtinGaloisProofs.F8_zero.zpFinite e
  let E := (Iwasawa.coords c.WW e).toRingEquiv
  have : IsIntegrallyClosed (MvPowerSeries (Fin (m + D.r)) c.WW) := ArtinSoluble.CA.isIntegrallyClosed_mvPowerSeries _
  exact ⟨E.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv E.symm⟩

theorem isPrime_PW (hO : CoefficientRingProperties) (a : Axis A 𝓕) : a.ExtendedHeckeIdeal.IsPrime := by
  obtain ⟨hp, _, _, hc, -⟩ := WW_isAdicComplete_and_isUnit_iff hO c
  have := hc
  have := charZero_wittVectorRing c
  have := ArtinGaloisProofs.F8_zero.zpFinite (ContinuousMulEquiv.refl A.Wax)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible c.WW
  let r := IsLocalRing.residue c.WW
  let κ := IsLocalRing.ResidueField c.WW
  have hp0 : (B.p : κ) ∈ (⊥ : Ideal κ) := by
    rw [Ideal.mem_bot, ← map_natCast r]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal B.p c.WW)
  have : PComplete B.p κ := PComplete.of_mem ⊥ hp0
  have : IsDomain (Iwasawa κ A.Wax) :=
    (Iwasawa.coords κ (ContinuousMulEquiv.refl A.Wax)).toRingEquiv.toMulEquiv.isDomain _
  have e : (Ideal.span {(B.p : A.IW c)}).radical = RingHom.ker (Iwasawa.mapCoeff A.Wax r) := by
    refine le_antisymm ((RingHom.ker_isPrime (Iwasawa.mapCoeff A.Wax r)).isRadical.radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ?_)) ?_
    · rw [RingHom.mem_ker, map_natCast, ← map_natCast (algebraMap κ (Iwasawa κ A.Wax)), Ideal.mem_bot.1 hp0, map_zero]
    · rw [Iwasawa.ker_mapCoeff (p := B.p) _ (IsNoetherian.noetherian _)]
      refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      have hx' : x ∈ IsLocalRing.maximalIdeal c.WW := (IsLocalRing.residue_eq_zero_iff _).1 hx
      obtain ⟨n, hn⟩ := max_le_radical B.fp.out (PComplete.mem_maximalIdeal B.p c.WW) hx'
      refine ⟨n, ?_⟩
      rw [Ideal.mem_span_singleton] at hn ⊢
      rw [← map_pow]
      simpa using map_dvd (algebraMap c.WW (A.IW c)) hn
  unfold Axis.ExtendedHeckeIdeal
  rw [e]
  have := RingHom.ker_isPrime (Iwasawa.mapCoeff A.Wax r)
  exact Ideal.IsPrime.comap _

theorem exists_slice (hO : CoefficientRingProperties) (hS : WeightRingProperties) (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c) [IsDomain 𝓕.HeckeRingScalarExtension]
    (hι : Function.Injective 𝓕.sW) (hfin : (𝓕.sW).Finite) {h : WeightDiamondIwasawaAlgebra D c}
    (hgood : ∀ (L : Type) [Field L] (x : 𝓕.TT →+* L), x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT h) ≠ 0 → 𝓕.Good x)
    (φ : SrW D c →+* A.IW b.c') (hφ : φ.Finite)
    (hφA : ∀ (o : c.WW) (o' : b.c'.WW), o.1 = o'.1 → φ (algebraMap c.WW _ o) = algebraMap b.c'.WW _ o')
    (hφG : ∀ (w : WeightGroup D) (e : Dg D), φ (Iwasawa.of c.WW (w, e)) =
      Iwasawa.of _ (a.j w) * algebraMap b.c'.WW _ (oW b.c' (b.δ e : b.c'.O)))
    (hker : ∀ x, φ x = 0 → 𝓕.sW x ∈ a.ExtendedHeckeIdeal) (hne : φ (Iwasawa.mapCoeff _ (oW c) h) ≠ 0) :
    Nonempty (Slice a b) := by
  obtain ⟨hd, hn, hi, hz⟩ := IW_normal_noetherian_domain_charZero hO A b.c'
  obtain ⟨hSd, hSi⟩ := SrW_isDomain_and_isIntegrallyClosed hO hS D c
  have := isPrime_PW hO a
  obtain ⟨Λ, _, _, hΛ, alg, hinj, hΛf, s, hs, Q, hQ, hQP⟩ :=
    exists_normal 𝓕.sW hι hfin φ hφ a.ExtendedHeckeIdeal fun x hx => hker x hx
  refine ⟨{ Λ := Λ, inj := hinj, fin := hΛf, s := s, P := Q, ov := hQP,
            sO := fun o o' ho => (hs _).trans (congrArg _ (hφA o o' ho)),
            sG := fun w e => (hs _).trans (congrArg _ (hφG w e)), good := hgood _ _ ?_ }⟩
  show algebraMap Λ (FractionRing Λ) (s (𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT h))) ≠ 0
  rw [toW_algebraMap₂, hs]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Λ (FractionRing Λ))).2 ((map_ne_zero_iff _ hinj).2 hne)

end ArtinGaloisProofs.SliceExistenceAndDensity
