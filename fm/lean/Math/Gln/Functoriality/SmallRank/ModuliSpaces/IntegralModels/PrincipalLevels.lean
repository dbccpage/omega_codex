import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ComplexStructures
section
open NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
def principalLevel₄ {k : Type} [Field k] [NumberField k] (D : Dat k) (n t : ℕ) (hn : 3 ≤ n) (ht : 4 ≤ t) : Lev D where
  n := n
  t := t
  r := 0
  m := 1
  x := Fin.elim0
  hn := hn
  ht := ht
  hm := Nat.one_pos
  hx := fun s => Fin.elim0 s
def WeakLefschetzDataAtPrincipalLevels : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F → ∀ (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F)
  (sQ : 𝓞 c.k →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ), σ.comp sQ = c.sC → ∀ p : ℕ, p.Prime →
  ∃ t : ℕ, ∃ ht : 4 ≤ t, ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (hn : 10 ≤ n), m ∣ n →
    SmoothModelData (2 * Module.finrank ℚ F) p c.D (principalLevel₄ c.D n t (by omega) ht) sQ σ
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.SG
namespace LocalizationAwayDedekind
theorem dim_eq (F : Type) [Field F] [NumberField F] [IsCMField F] :
    2 * Module.finrank ℚ F = UniformisedCompactification.domainDim F := by
  rw [UniformisedCompactification.domainDim, IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero]
  ring
variable {A : Type} [CommRing A] [IsDedekindDomain A] {L : Type} [Field L]
theorem away_dedekind {N : A} (hN : N ≠ 0) : IsDedekindDomain (Localization.Away N) :=
  have := Localization.Away.isDomain hN
  IsLocalization.isDedekindDomain A (powers_le_nonZeroDivisors_of_noZeroDivisors hN) _
theorem away_fintype (N : A) (h : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A)) :
    @Algebra.FiniteType ℤ (Localization.Away N) _ _ (Ring.toIntAlgebra _) :=
  letI := Ring.toIntAlgebra A
  letI := Ring.toIntAlgebra (Localization.Away N)
  Algebra.FiniteType.trans (S := A) h inferInstance
def awayLift (χ : A →+* L) (hχ : Function.Injective χ) {N : A} (hN : N ≠ 0) : Localization.Away N →+* L :=
  IsLocalization.lift (M := Submonoid.powers N) (g := χ) fun y => by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    obtain ⟨m, hm⟩ := y.2
    have : χ (N ^ m) ≠ 0 := (map_ne_zero_iff χ hχ).2 (pow_ne_zero _ hN)
    exact this (by rw [show N ^ m = (y : A) from hm]; exact h)
theorem awayLift_comp (χ : A →+* L) (hχ : Function.Injective χ) {N : A} (hN : N ≠ 0) :
    (awayLift χ hχ hN).comp (algebraMap A (Localization.Away N)) = χ :=
  IsLocalization.lift_comp _
theorem awayLift_inj (χ : A →+* L) (hχ : Function.Injective χ) {N : A} (hN : N ≠ 0) :
    Function.Injective (awayLift χ hχ hN) := by
  rw [awayLift, IsLocalization.lift_injective_iff]
  intro x y
  rw [(IsLocalization.injective (Localization.Away N) (powers_le_nonZeroDivisors_of_noZeroDivisors hN)).eq_iff,
    hχ.eq_iff]
end LocalizationAwayDedekind
end MiddleDegreeVanishing.SG
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace NormalizedFrameContinuity
open MatrixMoebiusCocycle HermitianDomainMoebiusAction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def frameNorm (Z : UniformisedCompactification.Frame₃ F) : UniformisedCompactification.PlacewiseMatrixTwo F := fun w => (Z w).toRows₁ * ((Z w).toRows₂)⁻¹
theorem rows_eq (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) : Z w = stackedBlocks (Z w).toRows₁ (Z w).toRows₂ :=
  (fromRows_toRows _).symm
theorem neg_det {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (w : InfinitePlace F) :
    (Z w).toRows₂.det ≠ 0 ∧ (-(frameNorm Z w + (frameNorm Z w)ᴴ)).PosDef :=
  neg_rows _ _ (by rw [← form_rows, ← rows_eq]; exact hZ w)
theorem frameNorm_dom {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) : UniformisedCompactification.InDom (frameNorm Z) := fun w => (neg_det hZ w).2
theorem std_frameNorm {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) :
    ∃ hh : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd hh ≠ 0 ∧ UniformisedCompactification.standardFrame₂ (frameNorm Z) = UniformisedCompactification.changeFrame₃ Z hh := by
  refine ⟨fun w => ((Z w).toRows₂)⁻¹, Finset.prod_ne_zero_iff.2 fun w _ =>
    (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (neg_det hZ w).1)).ne_zero, ?_⟩
  funext w
  show stackedBlocks _ 1 = Z w * _
  conv_rhs => rw [rows_eq Z w]
  rw [rows_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (neg_det hZ w).1)]
  rfl
theorem frameNorm_eq {Z : UniformisedCompactification.Frame₃ F} {ζ hh : UniformisedCompactification.PlacewiseMatrixTwo F} (e : UniformisedCompactification.standardFrame₂ ζ = UniformisedCompactification.changeFrame₃ Z hh) : frameNorm Z = ζ := by
  funext w
  have h := congrFun e w
  change stackedBlocks (ζ w) 1 = Z w * hh w at h
  rw [rows_eq Z w, rows_mul] at h
  obtain ⟨e1, e2⟩ := fromRows_inj h
  have h2 : hh w = ((Z w).toRows₂)⁻¹ := (Matrix.inv_eq_right_inv e2.symm).symm
  rw [e1, h2]
  rfl
theorem neg_act (γ : GUq F) {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) : UniformisedCompactification.IsNeg (UniformisedCompactification.actF γ.1.val Z) := fun w => by
  have e : (UniformisedCompactification.actF γ.1.val Z w)ᴴ * UniformisedCompactification.Sfm ℂ * UniformisedCompactification.actF γ.1.val Z w =
      (((fac γ : ℝ)) : ℂ) • ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w) := by
    show (γ.1.val.map w.embedding * Z w)ᴴ * UniformisedCompactification.Sfm ℂ * (γ.1.val.map w.embedding * Z w) = _
    rw [conjTranspose_mul]
    calc _ = (Z w)ᴴ * ((γ.1.val.map w.embedding)ᴴ * UniformisedCompactification.Sfm ℂ * γ.1.val.map w.embedding) * Z w := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [emb_sim, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, ← smul_neg]
  exact (hZ w).smul (show (0 : ℂ) < ((fac γ : ℝ) : ℂ) by exact_mod_cast fac_pos γ)
theorem cont_frameNorm {E : Type} [TopologicalSpace E] {B : Set E} {Z : E → UniformisedCompactification.Frame₃ F} (hc : ContinuousOn Z B)
    (hn : ∀ z ∈ B, UniformisedCompactification.IsNeg (Z z)) : ContinuousOn (fun z => frameNorm (Z z)) B := by
  refine continuousOn_pi.2 fun w => ?_
  have hw : ContinuousOn (fun z => Z z w) B := (continuous_apply w).comp_continuousOn hc
  have h1 : ContinuousOn (fun z => (Z z w).toRows₁) B :=
    (continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inl i) j).comp_continuousOn hw
  have h2 : ContinuousOn (fun z => (Z z w).toRows₂) B :=
    (continuous_matrix fun i j => continuous_id.matrix_elem (Sum.inr i) j).comp_continuousOn hw
  have h3 : ContinuousOn (fun z => ((Z z w).toRows₂)⁻¹) B := by
    have e : (fun z => ((Z z w).toRows₂)⁻¹) =
        fun z => ((Z z w).toRows₂).det⁻¹ • ((Z z w).toRows₂).adjugate := by
      funext z
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (((continuous_id.matrix_det).comp_continuousOn h2).inv₀ fun z hz => (neg_det (hn z hz) w).1).smul
      ((continuous_id.matrix_adjugate).comp_continuousOn h2)
  exact h1.mul h3
theorem finrank_mat : Module.finrank ℝ (UniformisedCompactification.PlacewiseMatrixTwo F) = 8 * Fintype.card (InfinitePlace F) := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, Complex.finrank_real_complex]
  ring
end NormalizedFrameContinuity
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace HolomorphicDeterminantProduct
open «un-hol»
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g n : ℕ}
theorem entryHol {s : Set (Fin n → ℂ)} {v : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (h : DifferentiableOn ℂ v s) (w : InfinitePlace F)
    (a : UnitaryLift.EvenUnitaryIndex 2) (b : Fin 2) : DifferentiableOn ℂ (fun z => v z w a b) s := by
  let _ : NormedAddCommGroup (Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) := Matrix.normedSpace
  let L : UniformisedCompactification.Frame₃ F →L[ℂ] ℂ :=
    { toFun := fun Z => Z w a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply w)) }
  exact fun z hz => show DifferentiableWithinAt ℂ (L ∘ v) s z from L.differentiableAt.comp_differentiableWithinAt z (h z hz)
theorem prodHol {ι : Type} (t : Finset ι) {s : Set (Fin n → ℂ)} {f : ι → (Fin n → ℂ) → ℂ}
    (h : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) : DifferentiableOn ℂ (fun z => ∏ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem detHolG {ι : Type} [Fintype ι] [DecidableEq ι] {s : Set (Fin n → ℂ)} {M : (Fin n → ℂ) → Matrix ι ι ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun z => M z a b) s) : DifferentiableOn ℂ (fun z => (M z).det) s := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ => (prodHol Finset.univ (f := fun i z => M z (σ i) i) fun i _ => hM _ _).const_mul _
theorem complex_structure_mulVec_eq (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) (v : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    FrameComplexStructure₄ Z w *ᵥ v = I • ((2 : ℂ) • (Z w *ᵥ ((((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ v)) - v) := by
  simp only [FrameComplexStructure₄, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]
theorem star_mv {m k : Type} [Fintype k] (A : Matrix m k ℂ) (x : k → ℂ) : star (A *ᵥ x) = A.map star *ᵥ star x := by
  funext i
  simp [Matrix.mulVec, dotProduct]
theorem standard_form_map_star : (UniformisedCompactification.Sfm ℂ).map star = UniformisedCompactification.Sfm ℂ := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [UniformisedCompactification.Sfm, Matrix.one_apply]
theorem star_form (A : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) (y : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    star (Aᴴ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ y)) = Aᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star y) := by
  rw [star_mv, star_mv, standard_form_map_star]
  congr 1
  ext a b
  simp
def coframeFirstHalf₂ (T : Matrix (Fin 2) (Fin 2) ℂ) : (UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := (fun s => v (Sum.inl s)) - T *ᵥ fun s => v (Sum.inr s)
  map_add' a b := by
    have e : (fun s => (a + b) (Sum.inr s)) = (fun s => a (Sum.inr s)) + fun s => b (Sum.inr s) := rfl
    rw [e, Matrix.mulVec_add]
    funext s
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  map_smul' t a := by
    have e : (fun s => (t • a) (Sum.inr s)) = t • fun s => a (Sum.inr s) := rfl
    rw [e, Matrix.mulVec_smul]
    funext s
    simp only [Pi.smul_apply, Pi.sub_apply, RingHom.id_apply, smul_eq_mul]
    ring
theorem coframeFirstHalf_mulVec_eq_zero₂ (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) (hd : M.toRows₂.det ≠ 0) (c : Fin 2 → ℂ) :
    coframeFirstHalf₂ (M.toRows₁ * (M.toRows₂)⁻¹) (M *ᵥ c) = 0 := by
  have e1 : (fun s => (M *ᵥ c) (Sum.inl s)) = M.toRows₁ *ᵥ c := rfl
  have e2 : (fun s => (M *ᵥ c) (Sum.inr s)) = M.toRows₂ *ᵥ c := rfl
  show (fun s => (M *ᵥ c) (Sum.inl s)) - (M.toRows₁ * (M.toRows₂)⁻¹) *ᵥ (fun s => (M *ᵥ c) (Sum.inr s)) = 0
  rw [e1, e2, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.mul_one, sub_self]
theorem coFr_J {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (u : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) (q : InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) :
    coFr Z (fun w => FrameComplexStructure₄ Z w *ᵥ u w) q = -(I * coFr Z u q) := by
  obtain ⟨w, b⟩ := q
  have hM := isUnitForm hZ w
  have hJ := complex_structure_mulVec_eq Z w (u w)
  generalize hc : ((((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u w) = c at hJ
  rcases b with r | r
  · have h0 := coframeFirstHalf_mulVec_eq_zero₂ (Z w) (NormalizedFrameContinuity.neg_det hZ w).1 c
    show coframeFirstHalf₂ _ (FrameComplexStructure₄ Z w *ᵥ u w) r = -(I * coframeFirstHalf₂ _ (u w) r)
    rw [hJ, map_smul, map_sub, map_smul, h0]
    simp
  · have key : (Z w)ᴴ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ (Z w *ᵥ c)) = (Z w)ᴴ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ u w) := by
      rw [← hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      rw [show (Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w * (((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ) =
        ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w) * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ) by simp only [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]
    have key2 := congrArg star key
    rw [star_form, star_form] at key2
    show ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (FrameComplexStructure₄ Z w *ᵥ u w))) r = -(I * ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (u w))) r)
    have e1 : star (FrameComplexStructure₄ Z w *ᵥ u w) = (-I) • ((2 : ℂ) • star (Z w *ᵥ c) - star (u w)) := by
      rw [hJ]
      funext a
      simp [mul_sub]
    rw [e1, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, key2]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
def coL (Z : UniformisedCompactification.Frame₃ F) : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2 → ℂ) where
  toFun := coFr Z
  map_add' a b := by
    funext q
    obtain ⟨w, s | s⟩ := q
    · show coframeFirstHalf₂ _ (a w + b w) s = coframeFirstHalf₂ _ (a w) s + coframeFirstHalf₂ _ (b w) s
      rw [map_add]; rfl
    · show ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (a w + b w))) s = ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (a w))) s + ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (b w))) s
      rw [star_add, Matrix.mulVec_add, Matrix.mulVec_add]; rfl
  map_smul' t a := by
    funext q
    obtain ⟨w, s | s⟩ := q
    · show coframeFirstHalf₂ _ ((t : ℂ) • a w) s = (t : ℂ) * coframeFirstHalf₂ _ (a w) s
      rw [map_smul]; rfl
    · show ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star ((t : ℂ) • a w))) s = (t : ℂ) * ((Z w)ᵀ *ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ star (a w))) s
      have e : star ((t : ℂ) • a w) = (t : ℂ) • star (a w) := by
        funext b; simp
      rw [e, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
theorem smul_of_I {ι : Type} (T : (Fin g → ℂ) →ₗ[ℝ] (ι → ℂ)) (TI : ∀ x, T (I • x) = I • T x) (a : ℂ) (x : Fin g → ℂ) :
    T (a • x) = a • T x := by
  have sm : a • x = a.re • x + a.im • I • x := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    nth_rewrite 1 [← Complex.re_add_im a]
    ring
  rw [sm, map_add, map_smul, map_smul, TI]
  funext q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  nth_rewrite 3 [← Complex.re_add_im a]
  ring
theorem sum_of_I {ι : Type} (T : (Fin g → ℂ) →ₗ[ℝ] (ι → ℂ)) (TI : ∀ x, T (I • x) = I • T x) (x : Fin g → ℂ) (q : ι) :
    T x q = ∑ s, x s * T (Pi.single s 1) q := by
  have e : x = ∑ s, x s • (Pi.single s 1 : Fin g → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ => by rw [smul_of_I T TI]; rfl
theorem mat_eq {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) {H : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (bij : Function.Bijective H) (cx : ∀ u, H (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • H u))
    {V : Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ} (hV : ∀ r, H (V r) = Pi.single r 1)
    (ε : Fin g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) (U : Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    (Matrix.of fun r q => coFr Z (U r) (ε q)) =
      (Matrix.of fun r s => H (U r) s) * Matrix.of fun s q => coFr Z (V s) (ε q) := by
  let e := LinearEquiv.ofBijective H bij
  let T : (Fin g → ℂ) →ₗ[ℝ] (InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2 → ℂ) := coL Z ∘ₗ e.symm.toLinearMap
  have hT : ∀ u, T (H u) = coFr Z u := fun u => by
    show coFr Z (e.symm (e u)) = _
    rw [e.symm_apply_apply]
  have TI : ∀ x, T (I • x) = I • T x := fun x => by
    obtain ⟨u, rfl⟩ := bij.2 x
    have e1 : I • H u = H (-(fun w => FrameComplexStructure₄ Z w *ᵥ u w)) := by rw [map_neg, cx, neg_neg]
    rw [e1, hT, hT]
    funext q
    have : coFr Z (-(fun w => FrameComplexStructure₄ Z w *ᵥ u w)) = -coFr Z (fun w => FrameComplexStructure₄ Z w *ᵥ u w) := map_neg (coL Z) _
    rw [this]
    simp [coFr_J hZ]
  ext r q
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [← hT, sum_of_I T TI]
  exact Finset.sum_congr rfl fun s _ => by rw [← hV, hT]
theorem coFrHol {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (dZ : DifferentiableOn ℂ Z s)
    (neg : ∀ z ∈ s, UniformisedCompactification.IsNeg (Z z)) (u : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) (q : InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) :
    DifferentiableOn ℂ (fun z => coFr (Z z) u q) s := by
  obtain ⟨w, b | b⟩ := q
  · simp only [coFr, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine (differentiableOn_const _).sub (DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul
      (DifferentiableOn.fun_sum fun l _ => (entryHol dZ w _ _).mul ?_) (differentiableOn_const _))
    exact invHol (M := fun z => (Z z w).toRows₂) (fun a b => entryHol dZ w _ _) (fun z hz => (NormalizedFrameContinuity.neg_det (neg z hz) w).1) _ _
  · simp only [coFr, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact DifferentiableOn.fun_sum fun k _ => (entryHol dZ w _ _).mul (differentiableOn_const _)
theorem differentiableOn_det_matrix_of {s : Set (Fin n → ℂ)} {H : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (hol : ∀ u, DifferentiableOn ℂ (fun z => H z u) s) (U : Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    DifferentiableOn ℂ (fun z => (Matrix.of fun r t => H z (U r) t : Matrix (Fin g) (Fin g) ℂ).det) s :=
  detHolG fun a b => differentiableOn_pi.1 (hol (U a)) b
theorem differentiableOn_det_coframe₂ {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (dZ : DifferentiableOn ℂ Z s)
    (neg : ∀ z ∈ s, UniformisedCompactification.IsNeg (Z z)) (U : Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) (ε : Fin g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) :
    DifferentiableOn ℂ (fun z => (Matrix.of fun r q => coFr (Z z) (U r) (ε q) : Matrix (Fin g) (Fin g) ℂ).det) s :=
  detHolG fun a b => coFrHol dZ neg (U a) (ε b)
theorem differentiableOn_prod_det_toRows {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (dZ : DifferentiableOn ℂ Z s) :
    DifferentiableOn ℂ (fun z => ∏ w, ((Z z w).toRows₂).det) s :=
  prodHol Finset.univ fun w _ => detHol fun a b => entryHol dZ w (Sum.inr a) b
theorem holPhi {r : ℝ} {H : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (hol : ∀ u, DifferentiableOn ℂ (fun z => H z u) (Metric.ball 0 r)) (bij : ∀ z ∈ Metric.ball 0 r, Function.Bijective (H z))
    {Z : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (dZ : DifferentiableOn ℂ Z (Metric.ball 0 r))
    (neg : ∀ z ∈ Metric.ball 0 r, UniformisedCompactification.IsNeg (Z z))
    (cx : ∀ z ∈ Metric.ball 0 r, ∀ u, H z (fun w => FrameComplexStructure₄ (Z z) w *ᵥ u w) = -(I • H z u))
    {V : (Fin n → ℂ) → Fin g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ} (hV : ∀ z ∈ Metric.ball 0 r, ∀ s, H z (V z s) = Pi.single s 1)
    (ε : Fin g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2) :
    DifferentiableOn ℂ (fun z => (∏ w, ((Z z w).toRows₂).det) * (Matrix.of fun s q => coFr (Z z) (V z s) (ε q)).det)
      (Metric.ball 0 r) := by
  intro z₀ h₀
  let U := V z₀
  let A : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun r s => H z (U r) s
  let B : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun r q => coFr (Z z) (U r) (ε q)
  have hA : DifferentiableOn ℂ (fun z => (A z).det) (Metric.ball 0 r) :=
    differentiableOn_det_matrix_of hol U
  have hB : DifferentiableOn ℂ (fun z => (B z).det) (Metric.ball 0 r) :=
    differentiableOn_det_coframe₂ dZ neg U ε
  have hP : DifferentiableOn ℂ (fun z => ∏ w, ((Z z w).toRows₂).det) (Metric.ball 0 r) :=
    differentiableOn_prod_det_toRows dZ
  have hA0 : (A z₀).det ≠ 0 := by
    have : A z₀ = 1 := by
      ext a b
      simp only [A, U, Matrix.of_apply, hV z₀ h₀, Pi.single_apply, Matrix.one_apply]
      simp [eq_comm]
    rw [this, det_one]; exact one_ne_zero
  have hO : IsOpen (Metric.ball (0 : Fin n → ℂ) r ∩ (fun z => (A z).det) ⁻¹' {0}ᶜ) :=
    hA.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have hm : Metric.ball (0 : Fin n → ℂ) r ∩ (fun z => (A z).det) ⁻¹' {0}ᶜ ∈ nhds z₀ := hO.mem_nhds ⟨h₀, hA0⟩
  have hG : DifferentiableOn ℂ (fun z => (∏ w, ((Z z w).toRows₂).det) * ((B z).det / (A z).det))
      (Metric.ball 0 r ∩ (fun z => (A z).det) ⁻¹' {0}ᶜ) := by
    simp only [div_eq_mul_inv]
    exact (hP.mono Set.inter_subset_left).mul ((hB.mono Set.inter_subset_left).mul ((hA.mono Set.inter_subset_left).inv fun z hz => hz.2))
  refine ((hG.differentiableAt hm).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hm fun z hz => ?_)).differentiableWithinAt
  have := mat_eq (neg z hz.1) (bij z hz.1) (cx z hz.1) (hV z hz.1) ε U
  show _ * _ = _ * ((B z).det / (A z).det)
  rw [show B z = A z * _ from this, det_mul, mul_div_cancel_left₀ _ hz.2]
end HolomorphicDeterminantProduct
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace BaireIdentityTheorem
open «un-hol»
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {n : ℕ}
theorem id_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {r : ℝ} {f : (Fin n → ℂ) → E}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z₁ : Fin n → ℂ} (h1 : z₁ ∈ Metric.ball 0 r)
    (hz : ∀ᶠ z in 𝓝 z₁, f z = 0) {z : Fin n → ℂ} (h2 : z ∈ Metric.ball 0 r) : f z = 0 := by
  let l : ℂ → Fin n → ℂ := fun t => z₁ + t • (z - z₁)
  have cl : Differentiable ℂ l := (differentiable_const _).add (differentiable_id.smul_const _)
  let D : Set ℂ := l ⁻¹' Metric.ball 0 r
  have oD : IsOpen D := Metric.isOpen_ball.preimage cl.continuous
  have l0 : l 0 = z₁ := by simp [l]
  have l1 : l 1 = z := by simp [l]
  have cD : Convex ℝ D := by
    intro a ha b hb s t hs ht hst
    have e : l (s • a + t • b) = s • l a + t • l b := by
      have ht' : t = 1 - s := by linarith
      subst ht'
      funext i
      simp only [l, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Pi.sub_apply]
      push_cast
      ring
    show l _ ∈ Metric.ball (0 : Fin n → ℂ) r
    rw [e]
    exact convex_ball (0 : Fin n → ℂ) r ha hb hs ht hst
  have hd : DifferentiableOn ℂ (f ∘ l) D := hf.comp cl.differentiableOn fun t ht => ht
  have ha := hd.analyticOnNhd oD
  have h0 : (0 : ℂ) ∈ D := by show l 0 ∈ Metric.ball (0 : Fin n → ℂ) r; rwa [l0]
  have hev : (f ∘ l) =ᶠ[𝓝 0] 0 := by
    have : Filter.Tendsto l (𝓝 0) (𝓝 z₁) := by
      have := cl.continuous.tendsto 0
      rwa [l0] at this
    exact this.eventually hz
  have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero cD.isPreconnected h0 hev
  have h3 : (f ∘ l) 1 = 0 := this (show l 1 ∈ Metric.ball (0 : Fin n → ℂ) r by rwa [l1])
  simpa [l1] using h3
theorem baire_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {r : ℝ} (hr : 0 < r) {ι : Type}
    [Countable ι] {f : ι → (Fin n → ℂ) → E} {g : (Fin n → ℂ) → E} (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.ball 0 r))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (cov : ∀ z ∈ Metric.ball 0 r, ∃ i, f i z = g z) :
    ∃ i, ∀ z ∈ Metric.ball 0 r, f i z = g z := by
  let B := Metric.ball (0 : Fin n → ℂ) r
  have oB : IsOpen B := Metric.isOpen_ball
  have : LocallyCompactSpace B := oB.locallyCompactSpace
  have : Nonempty B := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  have hc : ∀ i, IsClosed {z : B | f i z.1 = g z.1} := fun i =>
    isClosed_eq (continuousOn_iff_continuous_domRestrict.1 (hf i).continuousOn)
      (continuousOn_iff_continuous_domRestrict.1 hg.continuousOn)
  obtain ⟨i, z₁, hz₁⟩ := nonempty_interior_of_iUnion_of_closed hc (Set.eq_univ_of_forall fun z => by
    obtain ⟨i, hi⟩ := cov z.1 z.2
    exact Set.mem_iUnion.2 ⟨i, hi⟩)
  refine ⟨i, fun z hz => ?_⟩
  have hev : ∀ᶠ z in 𝓝 z₁.1, (fun z => f i z - g z) z = 0 := by
    have h1 : ∀ᶠ y in 𝓝 z₁, f i y.1 = g y.1 := Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hz₁) fun y hy => hy
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h1
    filter_upwards [h1, oB.mem_nhds z₁.2] with y hy hyB
    exact sub_eq_zero.2 (hy ⟨y, hyB⟩ rfl)
  exact sub_eq_zero.1 (id_ball ((hf i).sub hg) z₁.2 hev hz)
instance countF : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
instance countG : Countable (GL (UnitaryLift.EvenUnitaryIndex 2) F) := by
  have : Countable (Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) := inferInstanceAs (Countable (UnitaryLift.EvenUnitaryIndex 2 → UnitaryLift.EvenUnitaryIndex 2 → F))
  exact (Units.val_injective (α := Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F)).countable
theorem normHol {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (hE : ∀ w a b, DifferentiableOn ℂ (fun z => Z z w a b) s)
    (neg : ∀ z ∈ s, UniformisedCompactification.IsNeg (Z z)) (w : InfinitePlace F) (a b : Fin 2) :
    DifferentiableOn ℂ (fun z => NormalizedFrameContinuity.frameNorm (Z z) w a b) s := by
  simp only [NormalizedFrameContinuity.frameNorm, Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (hE w _ _).mul (invHol (M := fun z => (Z z w).toRows₂)
    (fun a b => hE w _ _) (fun z hz => (NormalizedFrameContinuity.neg_det (neg z hz) w).1) _ _)
theorem actHol {s : Set (Fin n → ℂ)} {Z : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (dZ : DifferentiableOn ℂ Z s)
    (γ : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (w : InfinitePlace F) (a : UnitaryLift.EvenUnitaryIndex 2) (b : Fin 2) :
    DifferentiableOn ℂ (fun z => UniformisedCompactification.actF γ (Z z) w a b) s := by
  simp only [UniformisedCompactification.actF, Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun k _ => (HolomorphicDeterminantProduct.entryHol dZ w _ _).const_mul _
theorem frame_one {r : ℝ} (hr : 0 < r) {v₂ v : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (d₂ : DifferentiableOn ℂ v₂ (Metric.ball 0 r))
    (dv : DifferentiableOn ℂ v (Metric.ball 0 r)) (n₂ : ∀ z ∈ Metric.ball 0 r, UniformisedCompactification.IsNeg (v₂ z))
    (nv : ∀ z ∈ Metric.ball 0 r, UniformisedCompactification.IsNeg (v z)) {G : Set (GL (UnitaryLift.EvenUnitaryIndex 2) F)} (hG : ∀ γ ∈ G, γ ∈ GUq F)
    (cov : ∀ z ∈ Metric.ball 0 r, ∃ γ ∈ G, NormalizedFrameContinuity.frameNorm (UniformisedCompactification.actF γ.val (v₂ z)) = NormalizedFrameContinuity.frameNorm (v z)) :
    ∃ γ ∈ G, ∀ z ∈ Metric.ball 0 r, NormalizedFrameContinuity.frameNorm (UniformisedCompactification.actF γ.val (v₂ z)) = NormalizedFrameContinuity.frameNorm (v z) := by
  let f : G → (Fin n → ℂ) → InfinitePlace F → Fin 2 → Fin 2 → ℂ := fun γ z w a b => NormalizedFrameContinuity.frameNorm (UniformisedCompactification.actF γ.1.val (v₂ z)) w a b
  let g : (Fin n → ℂ) → InfinitePlace F → Fin 2 → Fin 2 → ℂ := fun z w a b => NormalizedFrameContinuity.frameNorm (v z) w a b
  have hf : ∀ γ, DifferentiableOn ℂ (f γ) (Metric.ball 0 r) := fun γ =>
    differentiableOn_pi.2 fun w => differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b =>
      normHol (Z := fun z => UniformisedCompactification.actF γ.1.val (v₂ z)) (fun w a b => actHol d₂ _ w a b)
        (fun z hz => NormalizedFrameContinuity.neg_act ⟨γ.1, hG _ γ.2⟩ (n₂ z hz)) w a b
  have hg : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    differentiableOn_pi.2 fun w => differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b =>
      normHol (fun w a b => HolomorphicDeterminantProduct.entryHol dv w a b) nv w a b
  obtain ⟨γ, hγ⟩ := baire_id hr hf hg fun z hz => by
    obtain ⟨γ, h1, h2⟩ := cov z hz
    exact ⟨⟨γ, h1⟩, funext fun w => funext fun a => funext fun b => congrFun (congrFun (congrFun h2 w) a) b⟩
  exact ⟨γ.1, γ.2, fun z hz => funext fun w => Matrix.ext fun a b => congrFun (congrFun (congrFun (hγ z hz) w) a) b⟩
theorem norm_eq {g : ℕ} {H : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)} (inj : Function.Injective H)
    {Z Z' : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z') (cx : ∀ u, H (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • H u))
    (cx' : ∀ u, H (fun w => FrameComplexStructure₄ Z' w *ᵥ u w) = -(I • H u)) : NormalizedFrameContinuity.frameNorm Z = NormalizedFrameContinuity.frameNorm Z' := by
  funext w
  have e1 := graphSolve (LeftColumnBlock₂ H w)ᴴ (graphEq (w := w) hZ cx) (gramUnit (mulVec_injective_of_negative_frame hZ cx inj))
  have e2 := graphSolve (LeftColumnBlock₂ H w)ᴴ (graphEq (w := w) hZ' cx') (gramUnit (mulVec_injective_of_negative_frame hZ cx inj))
  exact e1.trans e2.symm
theorem chg_of_norm {Z Z' : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z') (e : NormalizedFrameContinuity.frameNorm Z = NormalizedFrameContinuity.frameNorm Z') :
    ∃ hh : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd hh ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ Z hh := by
  obtain ⟨h1, d1, e1⟩ := NormalizedFrameContinuity.std_frameNorm hZ
  obtain ⟨h2, d2, e2⟩ := NormalizedFrameContinuity.std_frameNorm hZ'
  rw [e, e2] at e1
  have u2 : ∀ w, IsUnit (h2 w).det := fun w =>
    isUnit_iff_ne_zero.2 fun e => d2 (Finset.prod_eq_zero (Finset.mem_univ w) e)
  refine ⟨fun w => h1 w * (h2 w)⁻¹, ?_, ?_⟩
  · simp only [UniformisedCompactification.detProd, Matrix.det_mul, Finset.prod_mul_distrib] at d1 d2 ⊢
    refine mul_ne_zero d1 (Finset.prod_ne_zero_iff.2 fun w _ => ?_)
    exact (Matrix.isUnit_nonsing_inv_det _ (u2 w)).ne_zero
  · funext w
    have := congrFun e1 w
    simp only [UniformisedCompactification.changeFrame₃] at this ⊢
    rw [← Matrix.mul_assoc, ← this, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (u2 w), Matrix.mul_one]
end BaireIdentityTheorem
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace RationalOrbitDensity
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem dense_place (w : InfinitePlace F) : DenseRange w.embedding := by
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  rw [InfinitePlace.isComplex_iff] at hw
  have : ∃ x, (w.embedding x).im ≠ 0 := by
    by_contra h
    push Not at h
    refine hw (RingHom.ext fun x => ?_)
    exact Complex.conj_eq_iff_im.2 (h x)
  obtain ⟨x, hx⟩ := this
  exact UnitaryShimuraModels.UniformisationSurjectivity.dense_phi _ x hx

theorem dense_diag : DenseRange (fun (x : F) (w : InfinitePlace F) => w.embedding x) := by
  have h1 := InfinitePlace.denseRange_algebraMap_pi F
  have h2 : DenseRange (Pi.map fun (w : InfinitePlace F) => w.embedding.comp (WithAbs.equiv w.1).toRingHom) :=
    DenseRange.piMap fun w => by
      show Dense (Set.range (w.embedding ∘ (WithAbs.equiv w.1)))
      rw [(WithAbs.equiv w.1).surjective.range_comp]
      exact dense_place w
  exact h2.comp h1 (continuous_pi fun w => (InfinitePlace.isometry_embedding w).continuous.comp (continuous_apply w))

theorem dense_mat : DenseRange (fun (a : Matrix (Fin 2) (Fin 2) F) (w : InfinitePlace F) => a.map w.embedding) := by
  have h1 : DenseRange (Pi.map fun _ : Fin 2 => Pi.map fun _ : Fin 2 =>
      (fun (x : F) (w : InfinitePlace F) => w.embedding x)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => dense_diag
  let sw : (Fin 2 → Fin 2 → InfinitePlace F → ℂ) → UniformisedCompactification.PlacewiseMatrixTwo F := fun t w => Matrix.of fun i j => t i j w
  have hs : Function.Surjective sw := fun t => ⟨fun i j w => t w i j, rfl⟩
  have hc : Continuous sw := continuous_pi fun w => continuous_matrix fun i j =>
    (continuous_apply w).comp ((continuous_apply j).comp (continuous_apply i))
  exact hs.denseRange.comp h1 hc

open scoped MatrixOrder in
theorem exists_eq_conjTranspose_mul_of_posSemidef₂ {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef) : ∃ C : Matrix (Fin 2) (Fin 2) ℂ, P = Cᴴ * C := by
  have h0 : 0 ≤ P := Matrix.nonneg_iff_posSemidef.2 hP
  refine ⟨CFC.sqrt P, ?_⟩
  have hs : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg P).isSelfAdjoint
  rw [hs, CFC.sqrt_mul_sqrt_self P h0]

theorem exists_congruent_of_posDef₂ {P Q : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.det ≠ 0 ∧ A * P * Aᴴ = Q := by
  obtain ⟨C, rfl⟩ := exists_eq_conjTranspose_mul_of_posSemidef₂ hP.posSemidef
  obtain ⟨D, rfl⟩ := exists_eq_conjTranspose_mul_of_posSemidef₂ hQ.posSemidef
  have dne : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (Xᴴ * X).PosDef → X.det ≠ 0 := fun X hX h => by
    have := hX.det_pos.ne'
    simp [det_mul, h] at this
  have hC := dne C hP
  have hD := dne D hQ
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hCh : IsUnit Cᴴ.det := by rw [det_conjTranspose]; exact hCu.star
  refine ⟨Dᴴ * (Cᴴ)⁻¹, ?_, ?_⟩
  · rw [det_mul, det_nonsing_inv, det_conjTranspose]
    refine mul_ne_zero (by simpa using hD) ?_
    simpa [Ring.inverse_eq_inv'] using hC
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
    calc _ = Dᴴ * ((Cᴴ)⁻¹ * Cᴴ) * (C * C⁻¹) * D := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [nonsing_inv_mul _ hCh, mul_nonsing_inv _ hCu]; simp

theorem key_act (A B D N₀ M₀ M : Matrix (Fin 2) (Fin 2) ℂ) (hD : D * Aᴴ = 1) (hM : IsUnit M₀.det) :
    fromBlocks A (B * D) 0 D * fromRows N₀ M₀ * (M₀⁻¹ * Aᴴ * M) =
      fromRows ((A * (N₀ * M₀⁻¹) * Aᴴ + B) * M) M := by
  rw [fromBlocks_mul_fromRows, fromRows_mul]
  congr 1
  · calc _ = A * (N₀ * M₀⁻¹) * Aᴴ * M + B * (D * (M₀ * M₀⁻¹) * Aᴴ) * M := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hM, Matrix.mul_one, hD, Matrix.mul_one, Matrix.add_mul]
  · calc _ = (D * (M₀ * M₀⁻¹) * Aᴴ) * M := by simp [Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hM, Matrix.mul_one, hD, Matrix.one_mul]

theorem exists_gamma (a b d : Matrix (Fin 2) (Fin 2) F) (hd : aᴴ * d = 1) (hb : bᴴ = -b) :
    ∃ γ ∈ GUq F, γ.val = fromBlocks a (b * d) 0 d := by
  have hd' : dᴴ * a = 1 := by
    have := congrArg conjTranspose hd
    simpa using this
  set G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F := fromBlocks a (b * d) 0 d with hG
  have e : Gᴴ * UnitaryLift.EvenFormMatrix 2 F * G = UnitaryLift.EvenFormMatrix 2 F := by
    simp only [hG, UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_mul, hb]
    simp [hd, hd', Matrix.mul_assoc]
  have hS : UnitaryLift.EvenFormMatrix 2 F * UnitaryLift.EvenFormMatrix 2 F = 1 := by
    simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply]
  have hl : (UnitaryLift.EvenFormMatrix 2 F * Gᴴ * UnitaryLift.EvenFormMatrix 2 F) * G = 1 := by
    rw [show UnitaryLift.EvenFormMatrix 2 F * Gᴴ * UnitaryLift.EvenFormMatrix 2 F * G = UnitaryLift.EvenFormMatrix 2 F * (Gᴴ * UnitaryLift.EvenFormMatrix 2 F * G) by simp only [Matrix.mul_assoc], e, hS]
  refine ⟨⟨G, _, mul_eq_one_comm.1 hl, hl⟩, ⟨1, one_pos, ?_⟩, rfl⟩
  simpa using e

theorem exists_AC {z₀ z : Matrix (Fin 2) (Fin 2) ℂ} (h₀ : (-(z₀ + z₀ᴴ)).PosDef) (h : (-(z + zᴴ)).PosDef) :
    ∃ A C : Matrix (Fin 2) (Fin 2) ℂ, A.det ≠ 0 ∧ A * z₀ * Aᴴ + (C - Cᴴ) = z := by
  obtain ⟨A, hA, e⟩ := exists_congruent_of_posDef₂ h₀ h
  refine ⟨A, (1 / 2 : ℂ) • (z - A * z₀ * Aᴴ), hA, ?_⟩
  have e' : z + zᴴ = A * z₀ * Aᴴ + (A * z₀ * Aᴴ)ᴴ := by
    have := congrArg Neg.neg e
    simp only [neg_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul] at this
    rw [← this]
    simp [Matrix.mul_assoc]
  have e2 : zᴴ - (A * z₀ * Aᴴ)ᴴ = -(z - A * z₀ * Aᴴ) := by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm, e', add_comm]
  rw [conjTranspose_smul, conjTranspose_sub, e2]
  ext i j
  simp
  ring

theorem frame_rows {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (w : InfinitePlace F) :
    ((Z w).toRows₂).det ≠ 0 ∧ (-((Z w).toRows₁ * ((Z w).toRows₂)⁻¹ + ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹)ᴴ)).PosDef := by
  apply MatrixMoebiusCocycle.neg_rows
  rw [← MatrixMoebiusCocycle.form_rows, MatrixMoebiusCocycle.stackedBlocks, fromRows_toRows]
  exact hZ w

def reachF (ζ₀ M : UniformisedCompactification.PlacewiseMatrixTwo F) (p : UniformisedCompactification.PlacewiseMatrixTwo F × UniformisedCompactification.PlacewiseMatrixTwo F) : UniformisedCompactification.Frame₃ F := fun w =>
  fromRows ((p.1 w * ζ₀ w * (p.1 w)ᴴ + (p.2 w - (p.2 w)ᴴ)) * M w) (M w)

theorem reachF_cont (ζ₀ M : UniformisedCompactification.PlacewiseMatrixTwo F) : Continuous (reachF ζ₀ M) := by
  refine continuous_pi fun w => ?_
  have h1 : Continuous fun p : UniformisedCompactification.PlacewiseMatrixTwo F × UniformisedCompactification.PlacewiseMatrixTwo F => p.1 w := (continuous_apply w).comp continuous_fst
  have h2 : Continuous fun p : UniformisedCompactification.PlacewiseMatrixTwo F × UniformisedCompactification.PlacewiseMatrixTwo F => p.2 w := (continuous_apply w).comp continuous_snd
  have h3 : Continuous fun p : UniformisedCompactification.PlacewiseMatrixTwo F × UniformisedCompactification.PlacewiseMatrixTwo F =>
      (p.1 w * ζ₀ w * (p.1 w)ᴴ + (p.2 w - (p.2 w)ᴴ)) * M w :=
    (((h1.matrix_mul continuous_const).matrix_mul h1.matrix_conjTranspose).add
      (h2.sub h2.matrix_conjTranspose)).matrix_mul continuous_const
  refine continuous_matrix fun i j => ?_
  rcases i with i | i
  · exact h3.matrix_elem i j
  · exact continuous_const

theorem orb_core (Z₀ Z : UniformisedCompactification.Frame₃ F) (hZ₀ : UniformisedCompactification.IsNeg Z₀) (hZ : UniformisedCompactification.IsNeg Z) :
    Z ∈ closure {Z | UniformisedCompactification.IsNeg Z ∧ ∃ γ ∈ GUq F, ∃ g : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd g ≠ 0 ∧
      Z = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z₀) g} := by
  let N₀ : UniformisedCompactification.PlacewiseMatrixTwo F := fun w => (Z₀ w).toRows₁
  let M₀ : UniformisedCompactification.PlacewiseMatrixTwo F := fun w => (Z₀ w).toRows₂
  let ζ₀ : UniformisedCompactification.PlacewiseMatrixTwo F := fun w => N₀ w * (M₀ w)⁻¹
  let M : UniformisedCompactification.PlacewiseMatrixTwo F := fun w => (Z w).toRows₂
  have hM₀ : ∀ w, (M₀ w).det ≠ 0 := fun w => (frame_rows hZ₀ w).1
  have hM : ∀ w, (M w).det ≠ 0 := fun w => (frame_rows hZ w).1
  choose A C hA hAC using fun w => exists_AC (frame_rows hZ₀ w).2 (frame_rows hZ w).2
  have h0 : reachF ζ₀ M (A, C) = Z := by
    funext w
    show fromRows ((A w * ζ₀ w * (A w)ᴴ + (C w - (C w)ᴴ)) * M w) (M w) = Z w
    rw [hAC w, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hM w)), Matrix.mul_one, fromRows_toRows]
  rw [mem_closure_iff]
  intro o ho hZo
  have hO : IsOpen (reachF ζ₀ M ⁻¹' o ∩ {p : UniformisedCompactification.PlacewiseMatrixTwo F × UniformisedCompactification.PlacewiseMatrixTwo F | ∀ w, (p.1 w).det ≠ 0}) := by
    refine (ho.preimage (reachF_cont ζ₀ M)).inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_ne_fun
      (((continuous_apply w).comp continuous_fst).matrix_det) continuous_const
  obtain ⟨⟨a, c⟩, ha1, ha2⟩ := (dense_mat.prodMap dense_mat).exists_mem_open hO
    ⟨(A, C), by rw [Set.mem_preimage, h0]; exact hZo, hA⟩
  have ha2' : ∀ w : InfinitePlace F, (a.map w.embedding).det ≠ 0 := ha2
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hdet : a.det ≠ 0 := fun h => ha2' w₀ (by
    have := w₀.embedding.map_det a
    rw [h, map_zero] at this
    exact this.symm)
  have hu : IsUnit aᴴ.det := by
    rw [det_conjTranspose]
    exact (isUnit_iff_ne_zero.2 hdet).star
  obtain ⟨γ, hγ, eγ⟩ := exists_gamma a (c - cᴴ) (aᴴ)⁻¹ (mul_nonsing_inv _ hu) (by simp [conjTranspose_sub])
  have hH : ∀ (w : InfinitePlace F) (x : Matrix (Fin 2) (Fin 2) F), (x.map w.embedding)ᴴ = xᴴ.map w.embedding :=
    fun w x => (conjTranspose_map _ fun u => HermitianDomainMoebiusAction.emb_star w.embedding u).symm
  let g : UniformisedCompactification.PlacewiseMatrixTwo F := fun w => (M₀ w)⁻¹ * (a.map w.embedding)ᴴ * M w
  have hg : ∀ w, (g w).det ≠ 0 := fun w => by
    simp only [g, det_mul, det_conjTranspose, det_nonsing_inv]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (hM w)
    · simpa [Ring.inverse_eq_inv'] using hM₀ w
    · simpa using ha2' w
  have eZ : reachF ζ₀ M (fun w => a.map w.embedding, fun w => c.map w.embedding) =
      UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z₀) g := by
    funext w
    have hD : ((aᴴ)⁻¹).map w.embedding * (a.map w.embedding)ᴴ = 1 := by
      rw [hH, ← Matrix.map_mul, nonsing_inv_mul _ hu]
      simp
    have e1 := key_act (a.map w.embedding) (c.map w.embedding - (c.map w.embedding)ᴴ) (((aᴴ)⁻¹).map w.embedding)
      (N₀ w) (M₀ w) (M w) hD (isUnit_iff_ne_zero.2 (hM₀ w))
    rw [show fromRows (N₀ w) (M₀ w) = Z₀ w from fromRows_toRows _] at e1
    simp only [UniformisedCompactification.changeFrame₃, UniformisedCompactification.actF, eγ]
    rw [show (fromBlocks a ((c - cᴴ) * (aᴴ)⁻¹) 0 (aᴴ)⁻¹).map w.embedding =
      fromBlocks (a.map w.embedding) ((c.map w.embedding - (c.map w.embedding)ᴴ) * ((aᴴ)⁻¹).map w.embedding) 0
        (((aᴴ)⁻¹).map w.embedding) by
      rw [fromBlocks_map, Matrix.map_mul, Matrix.map_sub _ (map_sub _), hH]
      simp]
    exact e1.symm
  refine ⟨_, ha1, ?_, γ, hγ, g, Finset.prod_ne_zero_iff.2 fun w _ => hg w, eZ⟩
  show UniformisedCompactification.IsNeg (reachF ζ₀ M (fun w => a.map w.embedding, fun w => c.map w.embedding))
  rw [eZ]
  exact «un-hol».negAct hZ₀ hγ fun w => isUnit_iff_ne_zero.2 (hg w)

end RationalOrbitDensity
end MiddleDegreeVanishing
end
end
