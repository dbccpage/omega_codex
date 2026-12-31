import Gln.Functoriality.Statements.CentreFiniteness.PlaceInclusions
open NumberField Matrix MvPolynomial
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped ContDiff Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.Z.P
open AutomorphicRepresentation
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem no_real_complex {C : Type} [Ring C] (a : C ≃+* ℝ) (b : C ≃+* ℂ) : False := by
  have h : a (b.symm Complex.I) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_neg, map_one, map_one]
  nlinarith [sq_nonneg (a (b.symm Complex.I))]
theorem real_unique {C : Type} [Ring C] (a b : C ≃+* ℝ) : a = b := by
  have h : ((a.symm.trans b : ℝ ≃+* ℝ) : ℝ →+* ℝ) = RingHom.id ℝ := Subsingleton.elim _ _
  refine RingEquiv.ext fun x => ?_
  have t : b (a.symm (a x)) = a x := DFunLike.congr_fun h (a x)
  rw [a.symm_apply_apply] at t
  exact t.symm
theorem conj_cases (w : ComplexPlace₄ F) (E : w.1.Completion ≃+* ℂ) (cE' : Continuous E) :
    E = ringEquivComplexOfIsComplex w.2 ∨ E = (ringEquivComplexOfIsComplex w.2).trans starRingAut := by
  set E0 := ringEquivComplexOfIsComplex w.2 with hE0
  have c0 : Continuous E0.symm := (IsometryEquiv.mk E0.toEquiv (isometry_extensionEmbedding w.1)).symm.continuous
  have cf : Continuous ((E0.symm.trans E : ℂ ≃+* ℂ) : ℂ →+* ℂ) := cE'.comp c0
  rcases Complex.ringHom_eq_id_or_conj_of_continuous cf with h | h
  · left
    refine RingEquiv.ext fun x => ?_
    have t := DFunLike.congr_fun h (E0 x)
    simpa using t
  · right
    refine RingEquiv.ext fun x => ?_
    have t := DFunLike.congr_fun h (E0 x)
    simpa using t
theorem cC (w : ComplexPlace₄ F) : Continuous (ringEquivComplexOfIsComplex w.2) := (isometry_extensionEmbedding _).continuous
def CompletionToAdeles {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) : 𝕜 →ₙ+* RamanujanSelberg.Ad F where
  toFun := fun x => (Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm x), 0)
  map_zero' := Prod.ext (by simp; rfl) rfl
  map_add' := fun x y => Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm
  map_mul' := fun x y => Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm
def Sg (w : InfinitePlace F) (c : w.Completion) : InfiniteAdeleRing F :=
  Pi.single (M := fun w : InfinitePlace F => w.Completion) w c
theorem Sg_apply_self (w : InfinitePlace F) (c : w.Completion) : Sg w c w = c := Pi.single_eq_same _ _
theorem Sg_apply_of_ne {w v : InfinitePlace F} (c : w.Completion) (h : v ≠ w) : Sg w c v = 0 := Pi.single_eq_of_ne h c
theorem jInf_eq {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (ι : 𝕜 →ₙ+* InfiniteAdeleSpace F)
    (H : ∀ s, MixedSpaceRingEquiv (Sg w (e.symm s)) = ι s)
    (x : GL (Fin n) 𝕜) : RamanujanSelberg.infinitePlaceEmbedding w e x = jArch (RamanujanSelberg.emb ι x) := by
  have k : ∀ y, (kap F) (ι y) = (CompletionToAdeles w e) y := fun y => Prod.ext ((MixedSpaceRingEquiv.symm_apply_eq).2 (H y).symm) rfl
  exact (emb_emb (kap F) ι (CompletionToAdeles w e) k x).symm
theorem single_real_place_eq (w : RealPlace₂ F) (s : ℝ) : MixedSpaceRingEquiv (Sg w.1 ((ringEquivRealOfIsReal w.2).symm s)) = iR w s := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · rw [toMixedSpace_fst]
    by_cases c : v = w
    · subst c
      rw [Sg_apply_self, RingEquiv.apply_symm_apply]
      simp [realPlaceInclusion_apply₂]
    · have c' : v.1 ≠ w.1 := fun q => c (Subtype.ext q)
      rw [Sg_apply_of_ne _ c']
      simp [realPlaceInclusion_apply₂, c]
  · have c' : v.1 ≠ w.1 := fun q => not_isReal_iff_isComplex.2 v.2 (q ▸ w.2)
    rw [toMixedSpace_snd, Sg_apply_of_ne _ c']
    simp [realPlaceInclusion_apply₂]
theorem single_complex_place_eq (w : ComplexPlace₄ F) (s : ℂ) : MixedSpaceRingEquiv (Sg w.1 ((ringEquivComplexOfIsComplex w.2).symm s)) = iC w s := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · have c' : v.1 ≠ w.1 := fun q => not_isReal_iff_isComplex.2 w.2 (q ▸ v.2)
    rw [toMixedSpace_fst, Sg_apply_of_ne _ c']
    simp [iC_eq_zero_single]
  · rw [toMixedSpace_snd]
    by_cases c : v = w
    · subst c
      rw [Sg_apply_self, RingEquiv.apply_symm_apply]
      simp [iC_eq_zero_single]
    · have c' : v.1 ≠ w.1 := fun q => c (Subtype.ext q)
      rw [Sg_apply_of_ne _ c']
      simp [iC_eq_zero_single, c]
theorem single_complex_conj_place_eq (w : ComplexPlace₄ F) (s : ℂ) : MixedSpaceRingEquiv (Sg w.1 (((ringEquivComplexOfIsComplex w.2).trans starRingAut).symm s)) = iJ w s := by
  have e : ((ringEquivComplexOfIsComplex w.2).trans starRingAut).symm s =
      (ringEquivComplexOfIsComplex w.2).symm (starRingEnd ℂ s) := rfl
  rw [e, single_complex_place_eq]
  rfl
theorem lie_eq (h0 : LieDerivInCoordinates) {𝕜 : Type} [RCLike 𝕜] (ι : 𝕜 →ₙ+* InfiniteAdeleSpace F) (hι : ∀ (r : ℝ) x, ι (r • x) = r • ι x)
    (hc : Continuous ι) (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n) (hj : ∀ x, j x = jArch (RamanujanSelberg.emb ι x))
    (f : AdelicFunction F n) (hf : IsSmoothAtInfinity f) (X : Matrix (Fin n) (Fin n) 𝕜) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.lie j X f g = D (X.map ι) f g := by
  obtain ⟨Φ, c, e⟩ := hf g
  obtain ⟨ho, hD⟩ := h0 F n
  have d1 := hD f g Φ c e (X.map ι) 1
  rw [map_one, mul_one, Units.val_one, one_mul] at d1
  have mem : ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) : Fin n → Fin n → InfiniteAdeleSpace F) ∈ {x : Fin n → Fin n → InfiniteAdeleSpace F | IsUnit (Matrix.of x).det} := by
    show IsUnit (Matrix.det (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)))
    simp
  have dΦ : DifferentiableAt ℝ Φ ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) : Fin n → Fin n → InfiniteAdeleSpace F) :=
    (c.contDiffAt (ho.mem_nhds mem)).differentiableAt (by simp)
  have cv := curve_deriv ι hι hc X
  have k := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) dΦ.hasFDerivAt cv (by simp; rfl)
  have ee : (fun t : ℝ => f (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) =
      Φ ∘ fun t : ℝ => ((1 + (NormedSpace.exp ((t : 𝕜) • X) - 1).map ι : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) :
      Fin n → Fin n → InfiniteAdeleSpace F) := by
    funext t
    rw [hj, e]
    rfl
  rw [d1]
  show deriv (fun t : ℝ => f (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) 0 = _
  rw [ee]
  exact k.deriv
end AutomorphicRepComparison.Z.P
