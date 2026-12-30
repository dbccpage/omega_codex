import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.FiniteOrderCharacters
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_74
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem exists_ext {A Z : Type} [CommRing A] [CommRing Z] [IsDomain Z] [Algebra A Z] [Algebra.IsIntegral A Z]
    (hinj : Function.Injective (algebraMap A Z)) {K : Type} [Field K] [IsAlgClosed K] (φ : A →+* K) :
    ∃ y : Z →+* K, y.comp (algebraMap A Z) = φ := by
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨P, -, hP, hPc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal Z) (fun x hx => by
    rw [Ideal.mem_comap, Ideal.mem_bot, map_eq_zero_iff _ hinj] at hx
    simp [hx])
  haveI := hP
  letI : Algebra (A ⧸ P.under A) K := (Ideal.Quotient.lift (P.under A) φ fun a ha => by
    rw [Ideal.under_def, hPc] at ha; exact RingHom.mem_ker.1 ha).toAlgebra
  have hK : Function.Injective (algebraMap (A ⧸ P.under A) K) := by
    rw [RingHom.algebraMap_toAlgebra]
    refine RingHom.lift_injective_of_ker_le_ideal _ _ ?_
    rw [Ideal.under_def, hPc]
  haveI : FaithfulSMul (A ⧸ P.under A) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hK
  haveI : FaithfulSMul (A ⧸ P.under A) (Z ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.algebraMap_quotient_injective
  haveI : Module.IsTorsionFree (A ⧸ P.under A) (Z ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  haveI : Module.IsTorsionFree (A ⧸ P.under A) K := Module.isTorsionFree_iff_algebraMap_injective.2 hK
  haveI : Algebra.IsIntegral (A ⧸ P.under A) (Z ⧸ P) := inferInstance
  haveI : Algebra.IsAlgebraic (A ⧸ P.under A) (Z ⧸ P) := inferInstance
  let y' : (Z ⧸ P) →ₐ[A ⧸ P.under A] K := IsAlgClosed.lift
  exact ⟨y'.toRingHom.comp (Ideal.Quotient.mk P), RingHom.ext fun a =>
    (y'.commutes (Ideal.Quotient.mk _ a)).trans (Ideal.Quotient.lift_mk _ _ _)⟩

theorem sum_single_mul {G R S : Type} [Fintype G] [Semiring R] [Semiring S] (F : R →+* S) (u : G → S) (d : G) (s : R) :
    ∑ e, F (MonoidAlgebra.coeff (MonoidAlgebra.single d s) e) * u e = F s * u d := by
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ he; simp [he, Ne.symm he]
  · simp

theorem liftS_single {n : ℕ} (d : DiamondGroupModPow D n) (s : WeightIwasawaAlgebra D c) :
    liftLevelToIwasawa D c (n := n) (show LevelWeightDiamondAlgebra D c n from MonoidAlgebra.single d s) = inW D c s * ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift d) := by
  unfold liftLevelToIwasawa
  exact sum_single_mul (inW D c) (fun e : DiamondGroupModPow D n => ArtinSoluble.Iwasawa.of c.O ((1 : WeightGroup D), diamondRepresentativeLift e)) d s

theorem liftS_algebraMap₂ {n : ℕ} (s : WeightIwasawaAlgebra D c) :
    liftLevelToIwasawa D c (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) s) = inW D c s * ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift (1 : DiamondGroupModPow D n)) :=
  liftS_single 1 s

theorem liftS_of {n : ℕ} (d : DiamondGroupModPow D n) : liftLevelToIwasawa D c (LevelWeightDiamondAlgebra.of D c d) = ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift d) := by
  rw [show LevelWeightDiamondAlgebra.of D c d = (show LevelWeightDiamondAlgebra D c n from MonoidAlgebra.single d (1 : WeightIwasawaAlgebra D c)) from rfl, liftS_single, map_one, one_mul]

theorem liftD_one {n : ℕ} : diamondRepresentativeLift (1 : DiamondGroupModPow D n) = 1 := by
  refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
  show (((0 : ZMod (B.p ^ n)).val : ℕ) : ℤ_[B.p]) = 0
  simp

theorem iwasawa_of_one_liftD_one {n : ℕ} : ArtinSoluble.Iwasawa.of c.O ((1 : WeightGroup D), diamondRepresentativeLift (1 : DiamondGroupModPow D n)) = 1 := by
  rw [liftD_one]; exact map_one _

set_option maxHeartbeats 800000 in
theorem exists_point {H : Type} {C : Cx D c H} {J : Ideal (bT D c)} {n : ℕ} {b : Bse D c} (hb : b.Lvl n)
    (Z : b.GoodFamilyComponent C J) (hinj : Function.Injective (algebraMap b.A Z.Z)) (hfin : Module.Finite b.A Z.Z) {a : Z.Z} (ha : a ≠ 0) :
    ∃ (χ : Arith D) (y : Z.Z →+* Ql B.p), IsOfFinOrder χ.μ ∧ AboveN n χ ((y.comp Z.π).comp b.incl) ∧ y a ≠ 0 := by
  obtain ⟨bd, e, f, ⟨hfW, hfD⟩, hδ, hs⟩ := hb
  haveI := hfin
  haveI : IsDomain b.A := hinj.isDomain
  obtain ⟨x, hxa, hx0⟩ : ∃ x, x ∈ (Ideal.span {a}).comap (algebraMap b.A Z.Z) ∧ x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact ha (Ideal.span_singleton_eq_bot.1 (Ideal.eq_bot_of_comap_eq_bot
      (eq_bot_iff.2 fun x hx => Ideal.mem_bot.2 (hne x hx))))
  obtain ⟨U, hU⟩ : ∃ U, ArtinSoluble.Iwasawa.proj U (e x) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hx0 (e.injective ((ArtinSoluble.Iwasawa.ext fun U => by rw [hne U, map_zero]).trans (map_zero e).symm))
  haveI : Finite (WeightGroup D ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let i : bd.c'.O →+* Ql B.p := (Oof B bd.c'.Ep).subtype
  obtain ⟨μ, hμ, hfin', hev⟩ := exists_char i (Subring.subtype_injective _) U hU
  let δ : Dg D →* (Ql B.p)ˣ := (Units.map i.toMonoidHom).comp bd.δ
  obtain ⟨χ, hχμ, hχδ⟩ := exists_arith n μ U hμ hfin' δ (by
      obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 bd.fin
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, MonoidHom.ext fun x => ?_⟩
      show Units.map _ (bd.δ x) ^ m = 1
      rw [← map_pow, ← MonoidHom.pow_apply, hm1, MonoidHom.one_apply, map_one])
    fun x => by show Units.map _ (bd.δ _) = 1; rw [hδ x, map_one]
  let φ : WeightIwasawaAlgebra D bd.c' →+* Ql B.p := (ArtinSoluble.Iwasawa.evalLevel i μ U hμ).comp (ArtinSoluble.Iwasawa.proj U).toRingHom
  have hφalg : ∀ o, φ (algebraMap bd.c'.O _ o) = i o := fun o => by
    show ArtinSoluble.Iwasawa.evalLevel i μ U hμ (ArtinSoluble.Iwasawa.proj U _) = _
    rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single]; simp
  obtain ⟨y, hy⟩ := exists_ext hinj (φ.comp e.toRingHom)
  have hyA : ∀ z, y (algebraMap b.A Z.Z z) = φ (e z) := fun z => RingHom.congr_fun hy z
  refine ⟨χ, y, hχμ ▸ hfin', ?_, fun h0 => hev ?_⟩
  · let y1 : bT D c →+* Ql B.p := (y.comp Z.π).comp b.incl
    have hb1 : ∀ s : bS D c, y1 (levelwiseAlgebraMap D c s) = φ (f (liftLevelToIwasawa D c (s n))) := fun s => by
      rw [← hs, ← hyA, ← Z.hπ]
      exact congrArg (fun z => y (Z.π z)) ((Algebra.TensorProduct.algebraMap_apply ..).trans
        ((Algebra.TensorProduct.tmul_one_eq_one_tmul ..))).symm
    have hsingle : ∀ s : LevelWeightDiamondAlgebra D c n, y1 (Pi.single n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) = φ (f (liftLevelToIwasawa D c s)) := by
      intro s
      rw [show (Pi.single n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) : bT D c) = levelwiseAlgebraMap D c (Pi.single n s) from
        funext fun m => (Pi.apply_single (fun m => algebraMap (LevelWeightDiamondAlgebra D c m) (AbstractLevelHeckeAlgebra D c m)) (fun m => map_zero _) n s m).symm]
      exact (hb1 _).trans (congrArg (fun z => φ (f (liftLevelToIwasawa D c z))) (Pi.single_eq_same n s))
    have h1 : y1 (Pi.single n 1) = 1 := by
      rw [← map_one (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)), hsingle, ← map_one (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)), liftS_algebraMap₂,
        map_one, one_mul, iwasawa_of_one_liftD_one, map_one, map_one]
    have hfW' : ∀ z, f (inW D c z) = _ := fun z => RingHom.congr_fun hfW z
    let f₁ : AbstractLevelHeckeAlgebra D c n →+* Ql B.p :=
      { toFun := fun t => y1 (Pi.single n t)
        map_one' := h1
        map_mul' := fun u v => (congrArg y1 (Pi.single_mul (α := fun m => AbstractLevelHeckeAlgebra D c m) n u v)).trans (map_mul y1 _ _)
        map_zero' := (congrArg y1 (Pi.single_zero (M := fun m => AbstractLevelHeckeAlgebra D c m) n)).trans (map_zero y1)
        map_add' := fun u v => (congrArg y1 (Pi.single_add (f := fun m => AbstractLevelHeckeAlgebra D c m) n u v)).trans (map_add y1 _ _) }
    refine ⟨f₁, RingHom.ext fun t => ?_, ⟨fun o => ?_, fun g => ?_, fun k => ?_⟩, fun d => ?_⟩
    · show y1 t = y1 (Pi.single n (t n))
      refine (((mul_one _).symm.trans (congrArg (y1 t * ·) h1.symm)).trans (map_mul y1 _ _).symm).trans
        (congrArg y1 (funext fun m => ?_))
      rcases eq_or_ne m n with rfl | hm
      · exact (congrArg (t m * ·) (Pi.single_eq_same m 1)).trans ((mul_one _).trans (Pi.single_eq_same m (t m)).symm)
      · exact (congrArg (t m * ·) (Pi.single_eq_of_ne hm 1)).trans ((mul_zero _).trans (Pi.single_eq_of_ne hm (t n)).symm)
    · show y1 (Pi.single n (algebraMap _ _ (algebraMap _ _ (algebraMap c.O (WeightIwasawaAlgebra D c) o)))) = _
      rw [hsingle, liftS_algebraMap₂, iwasawa_of_one_liftD_one, mul_one, hfW', ArtinSoluble.Iwasawa.mapCoeff_algebraMap, hφalg]
      rfl
    · show y1 (Pi.single n (algebraMap _ _ (algebraMap _ _ (ArtinSoluble.Iwasawa.of c.O g)))) = _
      rw [hsingle, liftS_algebraMap₂, iwasawa_of_one_liftD_one, mul_one, hfW', ArtinSoluble.Iwasawa.mapCoeff_of, hχμ]
      show ArtinSoluble.Iwasawa.evalLevel i μ U hμ (ArtinSoluble.Iwasawa.proj U _) = _
      rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul]
    · refine ⟨U, fun z hz => ?_⟩
      show ‖y1 (Pi.single n (algebraMap _ _ (algebraMap _ _ z)))‖ ≤ _
      rw [hsingle, liftS_algebraMap₂, iwasawa_of_one_liftD_one, mul_one, hfW']
      have h0 : ∀ v : WeightIwasawaAlgebra D bd.c', ArtinSoluble.Iwasawa.proj U v = 0 → φ v = 0 := fun v hv =>
        (congrArg (ArtinSoluble.Iwasawa.evalLevel i μ U hμ) hv).trans (map_zero _)
      rw [h0 _ ((ArtinSoluble.Iwasawa.proj_mapCoeff _ U z).trans ((congrArg _ hz).trans (map_zero _))), norm_zero]
      positivity
    · show y1 (Pi.single n (algebraMap _ _ (LevelWeightDiamondAlgebra.of D c d))) = _
      rw [hsingle, liftS_of, hfD, hφalg, hχδ]
      rfl
  · show φ (e x) = 0
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hxa)
    rw [← hyA, hw, map_mul, h0, zero_mul]

end ArtinGaloisProofs.f7_74
end
