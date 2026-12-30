import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.Hypotheses
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoherentFamilySystem
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP]

theorem intermediateField_le_of_integers_le {B : Base} {E E' : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p)} (h : ArtinGalois.Fam.Oof B E ≤ ArtinGalois.Fam.Oof B E') :
    E ≤ E' := by
  intro x hx
  have key : ∀ y ∈ E, (Valued.v : Valuation (DworkFamily.St.Ql B.p) NNReal) y ≤ 1 → y ∈ E' := fun y hy hv =>
    (Subring.mem_inf.1 (h (Subring.mem_inf.2 ⟨hy, (Valuation.mem_valuationSubring_iff _ _).2 hv⟩))).1
  by_cases hv : (Valued.v : Valuation (DworkFamily.St.Ql B.p) NNReal) x ≤ 1
  · exact key x hx hv
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hv
    have := key x⁻¹ (inv_mem hx) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hv)))
    simpa using inv_mem this

theorem sm_algebraMap₂ {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) (o : c.O) :
    L.sm c (algebraMap c.O _ o) = algebraMap c.O _ o := by
  simp only [ArtinGalois.Fam.DatumLiesOver.sm, ArtinGalois.Fam.iwasawaAlgebraMap, RingHom.comp_apply, Iwasawa.mapCoeff_algebraMap, RingHom.id_apply]
  exact AlgHom.commutes _ _

theorem coordC {B : Base} {G : Type} [CommGroup G] [TopologicalSpace G] {c : Coef B} {k : PadicCoefficientRing₂ B.p} {m : ℕ}
    {b : PadicIntPower B.p m → G} {e : WeightAlgebra k m ≃+* Iwasawa c.O G} (he : IsCoord c k b e) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (o : k.O) :
    e (algebraMap k.O _ o) = algebraMap c.O _ ⟨o.1, hk ▸ o.2⟩ := by
  rw [← MvPowerSeries.c_eq_algebraMap]
  exact he.1 o _ rfl

section
variable {B : Base} {Δ : FamilySystemData B} {D₀ : Datum B} {I : Type} (H : Hy B Δ) (sk : Sk Δ D₀ I)

def systemBaseChangeAlgHom {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) :
    WeightAlgebra (systemCoefficients H k) (mw H sk i') →ₐ[(systemCoefficients H k).O] WeightAlgebra (systemCoefficients H k) (mw H sk i) where
  toRingHom := ((ew H sk i k).symm.toRingHom.comp ((Classical.choice h).sm k.1)).comp (ew H sk i' k).toRingHom
  commutes' o := by
    show (ew H sk i k).symm ((Classical.choice h).sm k.1 ((ew H sk i' k) (algebraMap _ _ o))) = _
    rw [coordC (hew H sk i' k) (hkw H k), sm_algebraMap₂, ← coordC (hew H sk i k) (hkw H k), RingEquiv.symm_apply_apply]

theorem systemStructureMap_spec {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) (s) :
    ew H sk i k (systemBaseChangeAlgHom H sk h k s) = (Classical.choice h).sm k.1 (ew H sk i' k s) :=
  RingEquiv.apply_symm_apply _ _

def isSystemBaseChange {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) (j : BasePointIndex sk i k)
    (β : HeckeBaseChangeHom₃ (SystemFamily H sk i' k none) (SystemFamily H sk i k j) (systemBaseChangeAlgHom H sk h k)) : Prop :=
  (lw H sk i k j).BCs (lw H sk i' k none) ((Classical.choice h).sm k.1) (smW (Classical.choice h) k.1) β.b β.bW ∧
    (lw H sk i k j).Pts (lw H sk i' k none) β.b

def isEulerFactor (i : I) (k : CoefficientRingIndex Δ) (j : BasePointIndex sk i k) (z : Place B.p) (η : (SystemSetting H sk i).GK →* (systemCoefficients H k).Oˣ)
    (Hp : (SystemFamily H sk i k j).T[X]) : Prop :=
  ∀ g ∈ (SystemSetting H sk i).K, ∀ (v : QPlace) (w₀ : RamanujanSelberg.Pl (sk.D i).K) (η' : DworkFamily.St.Gal (sk.D i).K →* ℂˣ),
    z = g • Place.ofQ B.p v → Lies v.ideal w₀ → (∀ (x : (SystemSetting H sk i).GK) hx, B.iC (η x : (systemCoefficients H k).O).1 = η' ⟨toAbsoluteGalois B.p x, hx⟩) →
    Interp (levelOfBasePoint H sk j).𝓕 w₀ η' (Hp.map (lw H sk i k j).eT.toRingHom)

def heckeBaseChangeExists {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) :=
  H.bc H.F B Δ (sk.D i) (sk.D i') (sk.A i) (sk.A i') (Classical.choice h) k.1 (sk.φ i) (sk.φ i') (𝔊w H sk i k)
    (𝔊w H sk i' k) (𝓕w H sk i k) (𝓕w H sk i' k) (sk.gr i) (sk.gr i') (hsd sk i k) (hsd sk i' k)

def systemBaseChangeHom {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) : (𝓕w H sk i' k).TT →+* (𝓕w H sk i k).TT :=
  Classical.choose (heckeBaseChangeExists H sk h k)
theorem bcMap_systemBaseChangeHom {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) :
    ArtinGalois.Fam.IsFamilyBaseChangeMap (𝓕w H sk i' k) (𝓕w H sk i k) (Classical.choice h) (systemBaseChangeHom H sk h k) :=
  (Classical.choose_spec (heckeBaseChangeExists H sk h k)).1
def baseChangeMapExists {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) :=
  H.baseChangeMapOnModels₂ H.F H.S B Δ (sk.D i) (sk.D i') (sk.A i) (sk.A i') k.1 (seedLevel H sk i k) (sk.φ i') (𝔊w H sk i' k)
    (𝓕w H sk i' k) (SystemSetting H sk i) (SystemSetting H sk i') (systemCoefficients H k) (mw H sk i) (mw H sk i') (systemBasis H sk i) (systemBasis H sk i') (ew H sk i k)
    (ew H sk i' k) (SystemFamily H sk i k none) (SystemFamily H sk i' k none) (lw H sk i k none) (lw H sk i' k none) (Classical.choice h)
    (systemBaseChangeAlgHom H sk h k) (sk.gr i) (sk.gr i') (fits_setting H sk i) (fits_setting H sk i') (hsd sk i' k) (hkw H k) (hew H sk i k)
    (hew H sk i' k) (systemStructureMap_spec H sk h k) (systemBaseChangeHom H sk h k) (bcMap_systemBaseChangeHom H sk h k).1
def bcw {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) :
    HeckeBaseChangeHom₃ (SystemFamily H sk i' k none) (SystemFamily H sk i k none) (systemBaseChangeAlgHom H sk h k) := Classical.choose (baseChangeMapExists H sk h k)
theorem systemBaseChange_spec {i' i : I} (h : Nonempty (DatumLiesOver (sk.D i) (sk.D i'))) (k : CoefficientRingIndex Δ) :
    ((lw H sk i k none).eT.toRingHom.comp (bcw H sk h k).b).comp (lw H sk i' k none).eT.symm.toRingHom = systemBaseChangeHom H sk h k ∧
    (lw H sk i k none).BCs (lw H sk i' k none) ((Classical.choice h).sm k.1) (smW (Classical.choice h) k.1)
      (bcw H sk h k).b (bcw H sk h k).bW :=
  Classical.choose_spec (baseChangeMapExists H sk h k)

theorem hcle {k k' : CoefficientRingIndex Δ} (h : (systemCoefficients H k).O ≤ (systemCoefficients H k').O) : k.1.Ep ≤ k'.1.Ep :=
  intermediateField_le_of_integers_le (by rw [← hkw H k, ← hkw H k']; exact h)
def enlargementExists (i : I) {k k' : CoefficientRingIndex Δ} (h : (systemCoefficients H k).O ≤ (systemCoefficients H k').O) :=
  H.enl H.F B (sk.D i) (sk.A i) k.1 k'.1 (hcle H h) (sk.φ i) (𝔊w H sk i k) (𝔊w H sk i k') (𝓕w H sk i k)
    (𝓕w H sk i k') (hsd sk i k) (hsd sk i k')
def fw (i : I) {k k' : CoefficientRingIndex Δ} (h : (systemCoefficients H k).O ≤ (systemCoefficients H k').O) : (𝓕w H sk i k).TT →+* (𝓕w H sk i k').TT :=
  Classical.choose (enlargementExists H sk i h)
def systemEnlargement_spec (i : I) {k k' : CoefficientRingIndex Δ} (h : (systemCoefficients H k).O ≤ (systemCoefficients H k').O) :=
  Classical.choose_spec (enlargementExists H sk i h)
def systemEnlargement (i : I) {k k' : CoefficientRingIndex Δ} (h : (systemCoefficients H k).O ≤ (systemCoefficients H k').O) : (SystemFamily H sk i k none).T →+* (SystemFamily H sk i k' none).T :=
  ((lw H sk i k' none).eT.symm.toRingHom.comp (fw H sk i h)).comp (lw H sk i k none).eT.toRingHom
end
end ArtinGaloisProofs.CoherentFamilySystem
