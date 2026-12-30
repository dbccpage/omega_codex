import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble
open scoped TensorProduct
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.SliceBasicProperties
open ArtinGalois.Fam

theorem mapCoeff_id {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] (x : Iwasawa O G) :
    Iwasawa.mapCoeff G (RingHom.id O) x = x :=
  Iwasawa.ext_coeff fun U g => by rw [Iwasawa.coeff_proj_mapCoeff]; rfl

theorem iwasawaAlgebraMap_alg {O O' G G' : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [CommGroup G']
    [TopologicalSpace G'] (f : O →+* O') (φ : G →* G') (hφ : Continuous φ) (a : O) :
    iwasawaAlgebraMap f φ hφ (algebraMap O _ a) = algebraMap O' _ (f a) := by
  show Iwasawa.push O' _ (Iwasawa.mapCoeff G f _) = _
  rw [Iwasawa.mapCoeff_algebraMap]; exact AlgHom.commutes _ _

theorem iwasawaAlgebraMap_of₄ {O O' G G' : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [CommGroup G']
    [TopologicalSpace G'] (f : O →+* O') (φ : G →* G') (hφ : Continuous φ) (g : G) :
    iwasawaAlgebraMap f φ hφ (Iwasawa.of O g) = Iwasawa.of O' (φ g) := by
  show Iwasawa.push O' _ (Iwasawa.mapCoeff G f _) = _
  rw [Iwasawa.mapCoeff_of, Iwasawa.push_of]; rfl

theorem iwasawaAlgebraMap_mapCoeff {O O' G G' : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [CommGroup G']
    [TopologicalSpace G'] (f : O →+* O') (φ : G →* G') (hφ : Continuous φ) (x : Iwasawa O G) :
    iwasawaAlgebraMap (RingHom.id O') φ hφ (Iwasawa.mapCoeff G f x) = iwasawaAlgebraMap f φ hφ x := by
  show Iwasawa.push O' _ (Iwasawa.mapCoeff G (RingHom.id O') _) = _
  rw [mapCoeff_id]; rfl

variable {B : Base} {D : Datum B} {c : Coef B} [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0}
variable {A : F0 D} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}

theorem inW_algebraMap₂ (c : Coef B) (o : c.O) : inW D c (algebraMap c.O (WeightIwasawaAlgebra D c) o) = algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o := by
  exact iwasawaAlgebraMap_alg (RingHom.id c.O) (MonoidHom.inl (WeightGroup D) (Dg D)) _ o

theorem inW_of (c : Coef B) (w : WeightGroup D) :
    inW D c (Iwasawa.of c.O w : WeightIwasawaAlgebra D c) = Iwasawa.of c.O ((w, 1) : WeightGroup D × Dg D) := by
  exact iwasawaAlgebraMap_of₄ (RingHom.id c.O) (MonoidHom.inl (WeightGroup D) (Dg D)) _ w

theorem good_locus (hUp : Up) (hF : FamilyThroughAnchorTheorems) (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ ∃ J : Ideal 𝓕.A,
      ∀ (L : Type) [Field L] (y : 𝓕.A →+* L), 𝔊.good L (y.comp 𝓕.π) ↔ ∃ r ∈ J, y r ≠ 0 := by
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, -, -, -, -, hfin, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, -, hJ, -⟩, -⟩ := hP
  exact ⟨hfin, J, hJ⟩

theorem coefficientRings_properties (hO : CoefficientRingProperties) (c : Coef B) :
    ∃ (_ : IsDomain c.WW) (_ : IsDiscreteValuationRing c.WW), IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW ∧
      (B.p : c.WW) ∈ IsLocalRing.maximalIdeal c.WW ∧ PComplete B.p c.WW ∧ PComplete B.p c.O := by
  obtain ⟨⟨_, _, hcO, hfO, huO, -, ⟨d, v, hcW, hmW, -, huW⟩⟩, -⟩ := hO B c
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.O) c.O := hcO
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW := hcW
  have hp : (B.p : c.O) ∈ IsLocalRing.maximalIdeal c.O := (IsLocalRing.mem_maximalIdeal _).2
    fun hu => (ArtinGaloisProofs.F8_zero.norm_p_lt c).ne ((huO _).1 hu)
  have hpW : (B.p : c.WW) ∈ IsLocalRing.maximalIdeal c.WW := by
    rw [← hmW, show (B.p : c.WW) = oW c (B.p : c.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ hp
  exact ⟨d, v, hcW, hpW, PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) hpW,
    PComplete.of_mem (IsLocalRing.maximalIdeal c.O) hp⟩

def base (S : Slice a b) : WeightIwasawaAlgebra D b.c' →+* S.Λ :=
  (algebraMap (A.IW b.c') S.Λ).comp (iwasawaAlgebraMap (oW b.c') a.j a.hj.1)

theorem base_alg (S : Slice a b) (o : b.c'.O) :
    base S (algebraMap _ _ o) = algebraMap (A.IW b.c') S.Λ (algebraMap b.c'.WW _ (oW b.c' o)) :=
  congrArg (algebraMap (A.IW b.c') S.Λ) (iwasawaAlgebraMap_alg _ _ _ _)

theorem base_of (S : Slice a b) (w : WeightGroup D) :
    base S (Iwasawa.of _ w) = algebraMap (A.IW b.c') S.Λ (Iwasawa.of _ (a.j w)) :=
  congrArg (algebraMap (A.IW b.c') S.Λ) (iwasawaAlgebraMap_of₄ _ _ _ _)

theorem base_injective (hS : WeightRingProperties) (hj : Function.Injective a.j) (S : Slice a b) : Function.Injective (base S) := by
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c).1
  have : IsFiniteZpModule B.p (WeightGroup D) := ArtinGaloisProofs.F8_zero.zpFinite eW
  exact S.inj.comp ((Iwasawa.push_injective (φ := (⟨a.j, a.hj.1⟩ : WeightGroup D →ₜ* A.Wax)) hj).comp
    (Iwasawa.mapCoeff_injective (ArtinGaloisProofs.F8_zero.coefficientToUltrapower_injective b.c')))

theorem sW_algebraMap_eq_toW (𝓕 : FamilyThroughAnchor 𝔊 φ0) (o : c.O) :
    𝓕.sW (algebraMap c.WW _ (oW c o)) = 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (algebraMap c.O _ o)) :=
  (congrArg 𝓕.sW (Iwasawa.mapCoeff_algebraMap (oW c) o).symm).trans (ArtinGaloisProofs.F8_zero.one_tmul_mapCoeff 𝓕 _)

theorem val_codRestrict {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (T : Subring S) (h : ∀ x, f x ∈ T) (x : R) :
    ((f.codRestrict T h x : T) : S) = f x := rfl

theorem val_inclusion {R : Type} [CommRing R] {T T' : Subring R} (h : T ≤ T') (x : T) :
    (x : R) = (Subring.inclusion h x : R) := rfl

theorem coe_oW (c : Coef B) (o : c.O) : ((oW c o : c.WW) : PadicComplexUltrapower B.p) = cstQ B.p (o : Ql B.p) := by
  unfold oW
  exact (val_codRestrict _ _ _ o).trans (RingHom.comp_apply _ _ o)

theorem coe_oW_inc (b : FiniteOrderDiamondBase D c) (o : c.O) :
    ((oW c o : c.WW) : PadicComplexUltrapower B.p) = ((oW b.c' (Coef.inc b.le o) : b.c'.WW) : PadicComplexUltrapower B.p) := by
  rw [coe_oW, coe_oW]
  refine congrArg (cstQ B.p) ?_
  unfold Coef.inc
  exact val_inclusion _ o

theorem left_alg (S : Slice a b) (o : c.O) :
    S.s (𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (algebraMap c.O _ o))) =
      algebraMap (A.IW b.c') S.Λ (algebraMap b.c'.WW _ (oW b.c' (Coef.inc b.le o))) :=
  (congrArg S.s (sW_algebraMap_eq_toW 𝓕 o).symm).trans (S.sO (oW c o) (oW b.c' (Coef.inc b.le o)) (coe_oW_inc b o))

theorem left_of (S : Slice a b) (w : WeightGroup D) (u : Dg D) :
    S.s (𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (Iwasawa.of c.O ((w, u) : WeightGroup D × Dg D)))) =
      algebraMap (A.IW b.c') S.Λ (Iwasawa.of _ (a.j w)) *
        algebraMap (A.IW b.c') S.Λ (algebraMap b.c'.WW _ (oW b.c' (b.δ u : b.c'.O))) :=
  (congrArg S.s (ArtinGaloisProofs.F8_zero.ultrapowerStructureMap_of 𝓕 (w, u)).symm).trans ((S.sG w u).trans (map_mul _ _ _))

theorem right_alg (S : Slice a b) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (o : c.O) :
    base S (f (algebraMap c.O _ o)) =
      algebraMap (A.IW b.c') S.Λ (algebraMap b.c'.WW _ (oW b.c' (Coef.inc b.le o))) :=
  have e : f (algebraMap c.O _ o) = algebraMap b.c'.O (WeightIwasawaAlgebra D b.c') (Coef.inc b.le o) :=
    (congrArg f (inW_algebraMap₂ c o).symm).trans ((RingHom.congr_fun hf.1 _).trans (Iwasawa.mapCoeff_algebraMap _ _))
  (congrArg (base S) e).trans (base_alg S _)

theorem right_of (S : Slice a b) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (w : WeightGroup D) (u : Dg D) :
    base S (f (Iwasawa.of c.O ((w, u) : WeightGroup D × Dg D))) =
      algebraMap (A.IW b.c') S.Λ (Iwasawa.of _ (a.j w)) *
        algebraMap (A.IW b.c') S.Λ (algebraMap b.c'.WW _ (oW b.c' (b.δ u : b.c'.O))) := by
  have e1 : Iwasawa.of c.O ((w, u) : WeightGroup D × Dg D) =
      inW D c (Iwasawa.of c.O w) * Iwasawa.of c.O ((1, u) : WeightGroup D × Dg D) := by
    rw [inW_of, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have e2 : f (inW D c (Iwasawa.of c.O w)) = Iwasawa.of b.c'.O w :=
    (RingHom.congr_fun hf.1 _).trans (Iwasawa.mapCoeff_of _ _)
  exact (congrArg (base S) ((congrArg f e1).trans ((map_mul f _ _).trans (congrArg₂ (· * ·) e2 (hf.2 u))))).trans
    ((map_mul (base S) _ _).trans (congrArg₂ (· * ·) (base_of S w) (base_alg S _)))

theorem base_eq (hO : CoefficientRingProperties) (hS : WeightRingProperties) (S : Slice a b) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (r : WeightDiamondIwasawaAlgebra D c) :
    S.s (𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT r)) = base S (f r) := by
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c).1
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ((WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin n → ℤ_[B.p])) :=
    ⟨_, ArtinGaloisProofs.F8_zero.exists_torusEquiv eW⟩
  have : IsFiniteZpModule B.p (WeightGroup D × Dg D) := ArtinGaloisProofs.F8_zero.zpFinite e
  obtain ⟨_, _, -, -, -, hPO⟩ := coefficientRings_properties hO c
  obtain ⟨_, _, hcW, hpW, hPW, -⟩ := coefficientRings_properties hO b.c'
  have : IsAdicComplete (IsLocalRing.maximalIdeal b.c'.WW) b.c'.WW := hcW
  let J : Ideal S.Λ := (IsLocalRing.maximalIdeal (A.IW b.c')).map (algebraMap (A.IW b.c') S.Λ)
  have : Module.Finite (A.IW b.c') S.Λ := S.fin
  have : IsNoetherianRing S.Λ := IsNoetherianRing.of_finite (A.IW b.c') S.Λ
  have hJ : J ≠ ⊤ := by
    have : Algebra.IsIntegral (A.IW b.c') S.Λ := Algebra.IsIntegral.of_finite _ _
    obtain ⟨Q, -, hQ, hQP⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := S.Λ)
      (IsLocalRing.maximalIdeal (A.IW b.c')) ⊥
      (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 S.inj]; exact bot_le)
    exact ne_top_of_le_ne_top hQ.ne_top (Ideal.map_le_iff_le_comap.2 hQP.ge)
  have : IsHausdorff J S.Λ := IsHausdorff.of_isDomain J hJ
  have hpJ : (B.p : S.Λ) ∈ J := by
    rw [show (B.p : S.Λ) = algebraMap (A.IW b.c') S.Λ (B.p : A.IW b.c') from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ (PComplete.mem_maximalIdeal B.p _)
  let F : WeightDiamondIwasawaAlgebra D c →+* S.Λ := (S.s.comp 𝓕.toW).comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)
  let χ1 : A.Wax →* S.Λˣ :=
    (Units.map (algebraMap (A.IW b.c') S.Λ).toMonoidHom).comp (Iwasawa.univChar b.c'.WW A.Wax)
  let χ2 : Dg D →* S.Λˣ :=
    (Units.map ((algebraMap (A.IW b.c') S.Λ).comp ((algebraMap b.c'.WW (A.IW b.c')).comp (oW b.c'))).toMonoidHom).comp b.δ
  have h1 : Iwasawa.AdicCont J χ1 := by
    refine Iwasawa.AdicCont.of_sub_one_mem hpJ fun g => ?_
    show algebraMap (A.IW b.c') S.Λ (Iwasawa.of _ g) - 1 ∈ J
    rw [← map_one (algebraMap (A.IW b.c') S.Λ), ← map_sub]
    refine Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_)
    rw [Iwasawa.isUnit_iff, map_sub, Iwasawa.aug_of, map_one, sub_self] at hu
    exact not_isUnit_zero hu
  obtain ⟨M, hM, hM'⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  have h2 : Iwasawa.AdicCont J χ2 := Iwasawa.AdicCont.of_isOpen_ker J
    (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow (ContinuousMulEquiv.refl (Dg D)) hM χ2 (MonoidHom.ext fun g => by
      show (Units.map _ (b.δ g)) ^ M = 1
      rw [← map_pow, show b.δ g ^ M = 1 from DFunLike.congr_fun hM' g, map_one]))
  have hc : Iwasawa.AdicCont J ((Units.map F.toMonoidHom).comp (Iwasawa.univChar c.O (WeightGroup D × Dg D))) := by
    convert (h1.comp (⟨a.j.comp (MonoidHom.fst (WeightGroup D) (Dg D)), a.hj.1.comp continuous_fst⟩ :
        WeightGroup D × Dg D →ₜ* A.Wax)).mul
      (h2.comp (⟨MonoidHom.snd (WeightGroup D) (Dg D), continuous_snd⟩ : WeightGroup D × Dg D →ₜ* Dg D)) using 1
    refine MonoidHom.ext fun g => Units.ext ?_
    show F (Iwasawa.of c.O g) = algebraMap (A.IW b.c') S.Λ (Iwasawa.of _ (a.j g.1)) *
      algebraMap (A.IW b.c') S.Λ (algebraMap b.c'.WW _ (oW b.c' (b.δ g.2 : b.c'.O)))
    exact left_of S g.1 g.2
  exact RingHom.congr_fun (Iwasawa.ringHom_ext J hc (F' := (base S).comp f)
    (fun o => (left_alg S o).trans (right_alg S f hf o).symm)
    (fun g => (left_of S g.1 g.2).trans (right_of S f hf g.1 g.2).symm)) r

end ArtinGaloisProofs.SliceBasicProperties
