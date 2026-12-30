import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.IwasawaCoefficientMap
set_option autoImplicit false
open Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientEnlargement₂
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000
variable {B : Base} (D : Datum B) {c c' : Coef B} (h : c.Ep ≤ c'.Ep)

theorem extW_comp_coefficientMap {χ : Arith D} {f : WeightIwasawaAlgebra D c' →+* Ql B.p} (hf : IsIwasawaCharacterExtension χ f) : IsIwasawaCharacterExtension χ (f.comp (cSW D h)) := by
  refine ⟨fun o => ?_, fun g => ?_, fun k => ?_⟩
  · rw [RingHom.comp_apply, cSW, ArtinSoluble.Iwasawa.mapCoeff_algebraMap]
    exact hf.1 (Coef.inc h o)
  · rw [RingHom.comp_apply, cSW, gl, ArtinSoluble.Iwasawa.mapCoeff_of]
    exact hf.2.1 g
  · obtain ⟨U, hU⟩ := hf.2.2 k
    refine ⟨U, fun x hx => hU _ ?_⟩
    rw [cSW, ArtinSoluble.Iwasawa.proj_mapCoeff, hx, map_zero]

theorem evS {χ : Arith D} {n : ℕ} {f : LevelWeightDiamondAlgebra D c' n →+* Ql B.p} (hf : EvS χ n f) : EvS χ n (f.comp (groupAlgebraCoefficientMap D h n)) := by
  refine ⟨?_, fun d => ?_⟩
  · have : (f.comp (groupAlgebraCoefficientMap D h n)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)) =
        (f.comp (algebraMap (WeightIwasawaAlgebra D c') (LevelWeightDiamondAlgebra D c' n))).comp (cSW D h) :=
      RingHom.ext fun a => by simp only [RingHom.comp_apply, cSn_alg]
    rw [this]
    exact extW_comp_coefficientMap D h hf.1
  · rw [RingHom.comp_apply, cSn_of]
    exact hf.2 d

theorem evF {χ : Arith D} {n : ℕ} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c' n →+* Ql B.p} (hf : EvF n χ φ f) :
    EvF n χ φ (f.comp (quotientAlgebraCoefficientMap D h n)) := by
  refine ⟨?_, fun w i a h1 h2 ha => ?_⟩
  · have : (f.comp (quotientAlgebraCoefficientMap D h n)).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) =
        (f.comp (algebraMap (LevelWeightDiamondAlgebra D c' n) (AbstractLevelHeckeAlgebra D c' n))).comp (groupAlgebraCoefficientMap D h n) :=
      RingHom.ext fun a => by simp only [RingHom.comp_apply, cTn_alg]
    rw [this]
    exact evS D h hf.1
  · rw [RingHom.comp_apply, cTn_T]
    exact hf.2 w i a h1 h2 ha

theorem limOf {χ : Arith D} {y : bT D c' →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hy : LimOf χ y Fs) :
    LimOf χ (y.comp (ι D h)) Fs := by
  obtain ⟨f, hf, hl⟩ := hy
  exact ⟨fun n => (f n).comp (quotientAlgebraCoefficientMap D h n), hf.mono fun n hn => ⟨hn.1, evF D h hn.2⟩, fun t => hl (ι D h t)⟩

theorem mapCoeff_inW (a : WeightIwasawaAlgebra D c) : ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc h) (inW D c a) = inW D c' (cSW D h a) := by
  simp only [inW, iwasawaAlgebraMap, cSW, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ArtinSoluble.Iwasawa.mapCoeff_id, ArtinSoluble.Iwasawa.push_mapCoeff]

theorem liftS_groupAlgebraCoefficientMap {n : ℕ} (s : LevelWeightDiamondAlgebra D c n) :
    liftLevelToIwasawa D c' (groupAlgebraCoefficientMap D h n s) = ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc h) (liftLevelToIwasawa D c s) := by
  simp only [liftLevelToIwasawa, map_sum, map_mul, mapCoeff_inW, ArtinSoluble.Iwasawa.mapCoeff_of]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2

section gen
variable {O O' : Type} [CommRing O] [CommRing O'] {G : Type} [CommGroup G] [TopologicalSpace G]

theorem span_map (f : O →+* O') (p k : ℕ) (M : Type) [CommGroup M] (z : MonoidAlgebra O M)
    (hz : z ∈ Ideal.span {((p : MonoidAlgebra O M)) ^ k}) :
    MonoidAlgebra.mapRingHom M f z ∈ Ideal.span {((p : MonoidAlgebra O' M)) ^ k} := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  refine Ideal.mem_span_singleton'.2 ⟨MonoidAlgebra.mapRingHom M f d, ?_⟩
  rw [map_mul, map_pow, map_natCast]

theorem iwLim_gen (f : O →+* O') (p : ℕ) {xs : ℕ → ArtinSoluble.Iwasawa O G} {x : ArtinSoluble.Iwasawa O G} (hx : IsIwasawaUltralimit p xs x) :
    IsIwasawaUltralimit p (fun n => ArtinSoluble.Iwasawa.mapCoeff G f (xs n)) (ArtinSoluble.Iwasawa.mapCoeff G f x) := by
  intro U k
  refine (hx U k).mono fun n hn => ?_
  rw [← map_sub, ArtinSoluble.Iwasawa.proj_mapCoeff]
  exact span_map f p k _ _ hn
end gen

theorem isLimS {s : bS D c} {x : WeightDiamondIwasawaAlgebra D c} (hx : IsLimS D c s x) :
    IsLimS D c' (cbS D h s) (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc h) x) := by
  have e : (fun n => liftLevelToIwasawa D c' ((show ∀ n, LevelWeightDiamondAlgebra D c' n from cbS D h s) n)) =
      fun n => ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc h) (liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) :=
    funext fun n => by rw [limitCoefficientMap_apply]; exact liftS_groupAlgebraCoefficientMap D h _
  show IsIwasawaUltralimit B.p (fun n => liftLevelToIwasawa D c' ((show ∀ n, LevelWeightDiamondAlgebra D c' n from cbS D h s) n)) _
  rw [e]
  exact iwLim_gen (Coef.inc h) B.p hx

end ArtinGaloisProofs.CoefficientEnlargement₂
