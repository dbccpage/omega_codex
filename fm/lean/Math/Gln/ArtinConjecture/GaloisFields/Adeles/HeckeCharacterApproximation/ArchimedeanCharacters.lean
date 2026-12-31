import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.LocalComponents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterApproximation₂
open ArtinGaloisProofs.HeckeCharacterOfForm
set_option linter.unusedSectionVars false

theorem norm_complexCharacter_eq_one₂ (k : ℤ) {u : ℂ} (hu : u.re = 0) {x : ℂ} (hx : x ≠ 0) : ‖ArchimedeanLanglandsParameter.complexQuasiCharacter k u x‖ = 1 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  unfold ArchimedeanLanglandsParameter.complexQuasiCharacter
  rw [norm_mul, norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le, div_self hn.ne', _root_.one_zpow, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hn]
  simp [hu]

theorem realCharacter_eq_complexCharacter (e : ℕ) (u : ℂ) (x : ℝ) : ArchimedeanLanglandsParameter.realQuasiCharacter e u x = ArchimedeanLanglandsParameter.complexQuasiCharacter e (u / 2) x := AutomorphicRepresentationsGL.Loc.realChar_eq_complexChar e u x

def cR (e : ℕ) (t : ℝ) : ℝˣ →* Circle where
  toFun x := ⟨AutomorphicRepresentationsGL.Loc.realCharHom e (t * I) x, mem_sphere_zero_iff_norm.2 (by
    rw [AutomorphicRepresentationsGL.Loc.realCharHom_apply, show AutomorphicRepresentationsGL.chR e (t * I) (x : ℝ) = ArchimedeanLanglandsParameter.realQuasiCharacter e (t * I) x from rfl, realCharacter_eq_complexCharacter]
    exact norm_complexCharacter_eq_one₂ _ (by simp) (by simpa using x.ne_zero))⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by simp only [Units.val_mul, map_mul]; rfl)

def cC (k : ℤ) (t : ℝ) : ℂˣ →* Circle where
  toFun x := ⟨AutomorphicRepresentationsGL.Loc.complexCharHom k (t * I) x, mem_sphere_zero_iff_norm.2 (norm_complexCharacter_eq_one₂ k (by simp) x.ne_zero)⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by simp only [Units.val_mul, map_mul]; rfl)

theorem coe_realUnitaryCharacter (e : ℕ) (t : ℝ) (x : ℝˣ) : (cR e t x : ℂ) = ArchimedeanLanglandsParameter.realQuasiCharacter e (t * I) x := AutomorphicRepresentationsGL.Loc.realCharHom_apply _ _ _

theorem cC_apply (k : ℤ) (t : ℝ) (x : ℂˣ) : (cC k t x : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) x := rfl

theorem continuous_realUnitaryCharacter (e : ℕ) (t : ℝ) : Continuous (cR e t) :=
  (((AutomorphicRepresentationsGL.Loc.contDiffOn_realCharHom e (t * I)).continuousOn.comp_continuous Units.continuous_val fun x => x.ne_zero)).subtype_mk _

theorem cC_cont (k : ℤ) (t : ℝ) : Continuous (cC k t) :=
  (((AutomorphicRepresentationsGL.Loc.contDiffOn_complexCharHom k (t * I)).continuousOn.comp_continuous Units.continuous_val fun x => x.ne_zero)).subtype_mk _

variable {F : Type} [Field F] [NumberField F]

abbrev eR {w : InfinitePlace F} (hw : w.IsReal) : w.Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hw
abbrev eC {w : InfinitePlace F} (hw : w.IsComplex) : w.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex hw

theorem continuous_realCompletionEquiv {w : InfinitePlace F} (hw : w.IsReal) : Continuous (eR hw) :=
  (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).continuous
theorem continuous_realCompletionEquiv_symm {w : InfinitePlace F} (hw : w.IsReal) : Continuous (eR hw).symm :=
  (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous
theorem continuous_complexCompletionEquiv₂ {w : InfinitePlace F} (hw : w.IsComplex) : Continuous (eC hw) :=
  (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).continuous
theorem continuous_eC_symm {w : InfinitePlace F} (hw : w.IsComplex) : Continuous (eC hw).symm :=
  (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous

section par
variable (e : ∀ w : InfinitePlace F, w.IsReal → Bool) (k : ∀ w : InfinitePlace F, w.IsComplex → ℤ)
  (t : InfinitePlace F → ℝ)

def gI (w : InfinitePlace F) : (w.Completion)ˣ →* Circle :=
  if hw : w.IsReal then (cR (e w hw).toNat (t w)).comp (Units.map (eR hw : w.Completion →* ℝ))
  else (cC (k w (InfinitePlace.not_isReal_iff_isComplex.1 hw)) (t w)).comp (Units.map (eC (InfinitePlace.not_isReal_iff_isComplex.1 hw) : w.Completion →* ℂ))

theorem continuous_infinitePlaceCharacter (w : InfinitePlace F) : Continuous (gI e k t w) := by
  unfold gI
  split_ifs with hw
  · exact (continuous_realUnitaryCharacter _ _).comp (Continuous.units_map _ (continuous_realCompletionEquiv hw))
  · exact (cC_cont _ _).comp (Continuous.units_map _ (continuous_complexCompletionEquiv₂ _))

theorem infinitePlaceCharacter_of_isReal (w : InfinitePlace F) (hw : w.IsReal) (y : (w.Completion)ˣ) :
    gI e k t w y = cR (e w hw).toNat (t w) (Units.map (eR hw : w.Completion →* ℝ) y) := by
  unfold gI; rw [dif_pos hw]; rfl

theorem infinitePlaceCharacter_of_isComplex (w : InfinitePlace F) (hw : w.IsComplex) (y : (w.Completion)ˣ) :
    gI e k t w y = cC (k w hw) (t w) (Units.map (eC hw : w.Completion →* ℂ) y) := by
  unfold gI; rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)]; rfl

def ξB (T : Finset (RamanujanSelberg.Pl F)) (ξ : ∀ u : RamanujanSelberg.Pl F, (u.adicCompletion F)ˣ →* Circle) : (RamanujanSelberg.Ad F)ˣ →* Circle :=
  (∏ u ∈ T, (ξ u).comp (pF u)) * ∏ w, (gI e k t w).comp (pI w)

theorem ξB_apply (T : Finset (RamanujanSelberg.Pl F)) (ξ : ∀ u : RamanujanSelberg.Pl F, (u.adicCompletion F)ˣ →* Circle) (y : (RamanujanSelberg.Ad F)ˣ) :
    ξB e k t T ξ y = (∏ u ∈ T, ξ u (pF u y)) * ∏ w, gI e k t w (pI w y) := by
  simp only [ξB, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]

theorem ξB_cont (T : Finset (RamanujanSelberg.Pl F)) (ξ : ∀ u : RamanujanSelberg.Pl F, (u.adicCompletion F)ˣ →* Circle) (hξ : ∀ u, Continuous (ξ u)) :
    Continuous (ξB e k t T ξ) := by
  have h : ⇑(ξB e k t T ξ) = fun y => (∏ u ∈ T, ξ u (pF u y)) * ∏ w, gI e k t w (pI w y) :=
    funext (ξB_apply e k t T ξ)
  rw [h]
  exact (continuous_finsetProd _ fun u _ => (hξ u).comp (continuous_finiteComponent₄ u)).mul
    (continuous_finsetProd _ fun w _ => (continuous_infinitePlaceCharacter e k t w).comp (continuous_infiniteComponent w))

theorem productCharacter_finiteLocalIdele (T : Finset (RamanujanSelberg.Pl F)) (ξ : ∀ u : RamanujanSelberg.Pl F, (u.adicCompletion F)ˣ →* Circle) {v : RamanujanSelberg.Pl F} (hv : v ∈ T)
    (x : (v.adicCompletion F)ˣ) : ξB e k t T ξ (uF v x) = ξ v x := by
  rw [ξB_apply, Finset.prod_eq_single_of_mem v hv fun u _ hu => by rw [pF_uF_of_ne _ _ _ hu, map_one],
    Finset.prod_eq_one fun w _ => by rw [infiniteComponent_finiteLocalIdele, map_one], mul_one, pF_uF_eq_self]

theorem productCharacter_infiniteLocalIdele {𝕜 : Type} [RCLike 𝕜] (T : Finset (RamanujanSelberg.Pl F)) (ξ : ∀ u : RamanujanSelberg.Pl F, (u.adicCompletion F)ˣ →* Circle)
    (w : InfinitePlace F) (ε : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) :
    ξB e k t T ξ (uI w ε x) = gI e k t w (pI w (uI w ε x)) := by
  rw [ξB_apply, Finset.prod_eq_single_of_mem w (Finset.mem_univ _) fun w' _ hw' => by rw [infiniteComponent_infiniteLocalIdele_of_ne _ _ _ _ hw', map_one],
    Finset.prod_eq_one fun u _ => by rw [pF_uI_eq_one, map_one], one_mul]

theorem ξB_real (T : Finset (RamanujanSelberg.Pl F)) (ξ : ∀ u : RamanujanSelberg.Pl F, (u.adicCompletion F)ˣ →* Circle)
    (w : InfinitePlace F) (hw : w.IsReal) (x : ℝˣ) :
    (ξB e k t T ξ (uI w (eR hw) x) : ℂ) = ArchimedeanLanglandsParameter.realQuasiCharacter (e w hw).toNat (t w * I) x := by
  rw [productCharacter_infiniteLocalIdele, infinitePlaceCharacter_of_isReal e k t w hw, coe_realUnitaryCharacter]
  congr 2
  exact Units.ext (infiniteComponent_infiniteLocalIdele_self w (eR hw) x)

theorem productCharacter_infiniteLocalIdele_of_isComplex (T : Finset (RamanujanSelberg.Pl F)) (ξ : ∀ u : RamanujanSelberg.Pl F, (u.adicCompletion F)ˣ →* Circle)
    (w : InfinitePlace F) (hw : w.IsComplex) (x : ℂˣ) :
    (ξB e k t T ξ (uI w (eC hw) x) : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter (k w hw) (t w * I) x := by
  rw [productCharacter_infiniteLocalIdele, infinitePlaceCharacter_of_isComplex e k t w hw, cC_apply]
  congr 2
  exact Units.ext (infiniteComponent_infiniteLocalIdele_self w (eC hw) x)

end par

end ArtinGaloisProofs.HeckeCharacterApproximation₂
