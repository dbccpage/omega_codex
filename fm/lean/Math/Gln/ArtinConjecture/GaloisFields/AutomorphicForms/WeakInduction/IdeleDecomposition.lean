import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.RationalPrimeValuation
set_option autoImplicit false
open NumberField IsDedekindDomain
open ArtinGaloisProofs.HeckeCharacterOfForm
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
variable {F : Type} [Field F] [NumberField F]
def πF (w : RamanujanSelberg.Pl F) : RamanujanSelberg.Ad F →+* w.adicCompletion F :=
  (RestrictedProduct.evalRingHom _ w).comp (RingHom.snd _ _)
def πI (w : InfinitePlace F) : RamanujanSelberg.Ad F →+* w.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) w).comp (RingHom.fst _ _)

theorem ad_ext {x y : RamanujanSelberg.Ad F} (h1 : ∀ w, πI w x = πI w y) (h2 : ∀ w, πF w x = πF w y) : x = y :=
  Prod.ext (funext h1) (by apply RestrictedProduct.ext; exact h2)

theorem piF_uF_eq_dite (v w : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) :
    πF w (uF v x : RamanujanSelberg.Ad F) = if h : w = v then h ▸ (x : v.adicCompletion F) else 1 := by
  rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
  show 1 + RestrictedProduct.single (fun u : RamanujanSelberg.Pl F => u.adicCompletionIntegers F) v ((x : v.adicCompletion F) - 1) w = _
  by_cases h : w = v
  · subst h; rw [RestrictedProduct.single_eq_same, dif_pos rfl]; ring
  · rw [RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), dif_neg h, add_zero]

theorem piI_uF_eq_one (v : RamanujanSelberg.Pl F) (w : InfinitePlace F) (x : (v.adicCompletion F)ˣ) : πI w (uF v x : RamanujanSelberg.Ad F) = 1 := by
  rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
  show (1 : w.Completion) + 0 = 1
  rw [add_zero]

theorem inR_fin (w : RamanujanSelberg.Pl F) (y : R F) : πF w (inR y) = (y w : w.adicCompletion F) := rfl
theorem inR_inf (w : InfinitePlace F) (y : R F) : πI w (inR y) = 1 := rfl

def realPlaceIdele (w : InfinitePlace F) (hw : w.IsReal) (x : ℝˣ) : (RamanujanSelberg.Ad F)ˣ :=
  Matrix.GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) (RamanujanSelberg.blockScalarDiagonal 1 x))

theorem piF_jI_eq_one (w : InfinitePlace F) (hw : w.IsReal) (x : ℝˣ) (u : RamanujanSelberg.Pl F) : πF u (realPlaceIdele w hw x : RamanujanSelberg.Ad F) = 1 := by
  rw [realPlaceIdele, RamanujanSelberg.infinitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
  show (1 : u.adicCompletion F) + 0 = 1
  rw [add_zero]

theorem piI_jI_eq_ringEquivReal_symm (w : InfinitePlace F) (hw : w.IsReal) (x : ℝˣ) :
    πI w (realPlaceIdele w hw x : RamanujanSelberg.Ad F) = (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm x := by
  rw [realPlaceIdele, RamanujanSelberg.infinitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]
  show 1 + Pi.single (M := fun w : InfinitePlace F => w.Completion) w
    ((InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm ((x : ℝ) - 1)) w = _
  rw [Pi.single_eq_same, map_sub, map_one]; ring

theorem decomp (p : ℕ) (hp : p.Prime) (v : RamanujanSelberg.Pl ℚ) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) (u : (v.adicCompletion ℚ)ˣ)
    (hu : (u : v.adicCompletion ℚ) = algebraMap ℚ _ p) (hp0 : (p : ℚ) ≠ 0) (hpR : (p : ℝ) ≠ 0) :
    ∃ y : (R ℚ)ˣ, Units.map (algebraMap ℚ (RamanujanSelberg.Ad ℚ)).toMonoidHom (Units.mk0 (p : ℚ) hp0) =
      realPlaceIdele Rat.infinitePlace Rat.isReal_infinitePlace (Units.mk0 (p : ℝ) hpR) * uF v u * Units.map inR y := by
  have hne : ∀ w : RamanujanSelberg.Pl ℚ, algebraMap ℚ (w.adicCompletion ℚ) p ≠ 0 := fun w => by simp [hp.ne_zero]
  have hw : ∀ w : RamanujanSelberg.Pl ℚ, w ≠ v → ∃ yw : (w.adicCompletionIntegers ℚ)ˣ,
      Units.map ((w.adicCompletionIntegers ℚ).subtype : _ →* _) yw = Units.mk0 _ (hne w) := fun w h =>
    ArtinGaloisProofs.e_markers.val_unit w _ (val_p_ne hp hv h)
  choose yw hyw using hw
  let f : ∀ w : RamanujanSelberg.Pl ℚ, (w.adicCompletionIntegers ℚ)ˣ := fun w => if h : w = v then 1 else yw w h
  refine ⟨MulEquiv.piUnits.symm f, Units.ext (ad_ext (fun w => ?_) (fun w => ?_))⟩
  · have hw : w = Rat.infinitePlace := Subsingleton.elim _ _
    subst hw
    simp only [Units.val_mul, map_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
      piI_uF_eq_one, inR_inf, mul_one, piI_jI_eq_ringEquivReal_symm]
    simp
  · simp only [Units.val_mul, map_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
      piF_jI_eq_one, one_mul, piF_uF_eq_dite, inR_fin]
    by_cases h : w = v
    · subst h
      simp [f, hu]
    · rw [dif_neg h]
      have e := congrArg (fun z : (w.adicCompletion ℚ)ˣ => (z : w.adicCompletion ℚ)) (hyw w h)
      simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mk0] at e
      have e' : (((yw w h : (w.adicCompletionIntegers ℚ)ˣ) : w.adicCompletionIntegers ℚ) : w.adicCompletion ℚ) =
          algebraMap ℚ _ p := e
      simp [f, dif_neg h, e']

theorem chi_p (χ : (RamanujanSelberg.Ad ℚ)ˣ →* Circle) (hχ : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ) (hall : ∀ y : (R ℚ)ˣ, χ (Units.map inR y) = 1)
    (p : ℕ) (hp : p.Prime) (v : RamanujanSelberg.Pl ℚ) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) (u : (v.adicCompletion ℚ)ˣ)
    (hu : (u : v.adicCompletion ℚ) = algebraMap ℚ _ p) (hpR : (p : ℝ) ≠ 0) :
    χ (realPlaceIdele Rat.infinitePlace Rat.isReal_infinitePlace (Units.mk0 (p : ℝ) hpR)) * χ (uF v u) = 1 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨y, hy⟩ := decomp p hp v hv u hu hp0 hpR
  have h1 := hχ.2 (Units.mk0 (p : ℚ) hp0)
  rw [hy, map_mul, map_mul, hall y, mul_one] at h1
  exact h1

end ArtinGaloisProofs.WeakInductionTransitivity
