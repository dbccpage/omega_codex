import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CapelliOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.LieDerivative
open NumberField Matrix Complex Filter Topology
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.CapC2
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa)
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open RankinSelbergTheory.S1 (eX dX hasDerivAt_lieDerivative lieDerivative_mul_arch smooth_lieDerivative eX_zero)
open RankinSelbergTheory.A1 (localChart_matrixRealisation isOpen_range_rI one_mem_range_matrixRealisation)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem gen_two {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {F P : A → ℂ} (hF : ContDiffAt ℝ ∞ F 1) (Y Y' : A)
    (e : P =ᶠ[𝓝 1] fun M => fderiv ℝ F M (M * Y')) :
    fderiv ℝ P 1 Y = fderiv ℝ (fderiv ℝ F) 1 Y Y' + fderiv ℝ F 1 (Y * Y') := by
  have c : ContDiffAt ℝ ∞ (fderiv ℝ F) 1 := hF.fderiv_right RankinSelbergTheory.S1.inf_succ
  have d1 := (c.differentiableAt RankinSelbergTheory.S1.one_le_inf).hasFDerivAt
  have d2 : HasFDerivAt (fun M : A => M * Y') ((ContinuousLinearMap.mul ℝ A).flip Y') 1 :=
    ((ContinuousLinearMap.mul ℝ A).flip Y').hasFDerivAt
  have d3 := (d1.clm_apply d2).congr_of_eventuallyEq e
  rw [d3.fderiv]
  simp [add_comm]
theorem gen_comm {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {F P P' : A → ℂ} (hF : ContDiffAt ℝ ∞ F 1) {Y Y' : A}
    (e : P =ᶠ[𝓝 1] fun M => fderiv ℝ F M (M * Y')) (e' : P' =ᶠ[𝓝 1] fun M => fderiv ℝ F M (M * Y))
    (h : Y * Y' = Y' * Y) : fderiv ℝ P 1 Y = fderiv ℝ P' 1 Y' := by
  have s := (hF.isSymmSndFDerivAt (by simp)).eq Y Y'
  rw [gen_two hF Y Y' e, gen_two hF Y' Y e', s, h]
theorem localChart_lieDeriv_eventuallyEq {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) (Y' : ArchimedeanMatrixAlgebra₂ K n) (g : GK K n) :
    lc (dX Y' φ) g =ᶠ[𝓝 1] fun M => fderiv ℝ (lc φ g) M (M * Y') :=
  mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) (by
    rintro _ ⟨h, rfl⟩
    show lc _ _ _ = _
    rw [localChart_matrixRealisation, lieDerivative_mul_arch hs])
theorem lieDeriv_comm_of_commute {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) {Y Y' : ArchimedeanMatrixAlgebra₂ K n} (h : Y * Y' = Y' * Y) : dX Y (dX Y' φ) = dX Y' (dX Y φ) :=
  funext fun g => gen_comm (A := ArchimedeanMatrixAlgebra₂ K n) ((hs g).contDiffAt (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation)) (localChart_lieDeriv_eventuallyEq hs Y' g) (localChart_lieDeriv_eventuallyEq hs Y g) h
theorem lie_of {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {X : SquareMatrix₇ n 𝕜} {Y : ArchimedeanMatrixAlgebra₂ K n}
    (h : ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : GK K n)) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) : lieDerivativeAlong j X φ = dX Y φ := by
  funext g
  have d := hasDerivAt_lieDerivative hs Y g 0
  rw [eX_zero, Prod.mk_one_one, mul_one] at d
  simp only [lieDerivativeAlong, h]
  exact d.deriv
theorem lie_comm {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜'] {j : GLFin n 𝕜 →* GK K n} {j' : GLFin n 𝕜' →* GK K n} {X X'} {Y Y' : ArchimedeanMatrixAlgebra₂ K n}
    (h : ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : GK K n)) (h' : ∀ t, j' (matrixExpGL X' t) = ((eX Y' t, 1) : GK K n))
    (c : Y * Y' = Y' * Y) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) : lieDerivativeAlong j X (lieDerivativeAlong j' X' φ) = lieDerivativeAlong j' X' (lieDerivativeAlong j X φ) := by
  rw [lie_of h' hs, lie_of h hs, lie_of h (smooth_lieDerivative hs _), lie_of h' (smooth_lieDerivative hs _), lieDeriv_comm_of_commute hs c]
theorem complexConj_matrixExp (X : SquareMatrix₇ n ℂ) (t : ℝ) : cj n (matrixExpGL X t) = matrixExpGL (X.map (starRingEnd ℂ)) t := by
  refine Units.ext ?_
  have e : ∀ A : SquareMatrix₇ n ℂ, A.map (starRingEnd ℂ) = Aᴴᵀ := fun A => by ext; simp [conjTranspose_apply]
  show ((NormedSpace.exp ((t : ℂ) • X) : SquareMatrix₇ n ℂ)).map (starRingEnd ℂ) = NormedSpace.exp ((t : ℂ) • X.map (starRingEnd ℂ))
  rw [e, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, e X]
  congr 1; ext; simp [conjTranspose_apply]
theorem complexConj_complexConj₃ (x : GLFin n ℂ) : cj n (cj n x) = x := by
  refine Units.ext ?_
  ext a b
  exact Complex.conj_conj _
theorem lieDeriv_comp_complexConj (w : CP K) (X : SquareMatrix₇ n ℂ) : lieDerivativeAlong ((jC w).comp (cj n)) X = lieDerivativeAlong (jC w) (X.map (starRingEnd ℂ)) := by
  funext φ g
  simp only [lieDerivativeAlong, MonoidHom.comp_apply, complexConj_matrixExp]
theorem lie_cj' (w : CP K) (X : SquareMatrix₇ n ℂ) : lieDerivativeAlong (jC w) X = lieDerivativeAlong ((jC w).comp (cj n)) (X.map (starRingEnd ℂ)) := by
  funext φ g
  simp only [lieDerivativeAlong, MonoidHom.comp_apply, ← complexConj_matrixExp, complexConj_complexConj₃]
def realPlaceLieVector (w : RP K) (X : SquareMatrix₇ n ℝ) : ArchimedeanMatrixAlgebra₂ K n := (fun w' => if w' = w then X else 0, 0)
def complexPlaceLieVector (w : CP K) (X : SquareMatrix₇ n ℂ) : ArchimedeanMatrixAlgebra₂ K n := (0, fun w' => if w' = w then X else 0)
theorem realPlaceInclusion_exp (w : RP K) (X : SquareMatrix₇ n ℝ) (t) : jR w (matrixExpGL X t) = ((eX (realPlaceLieVector w X) t, 1) : GK K n) := by
  refine Prod.ext (Prod.ext (funext fun w' => Units.ext ?_) (funext fun w' => Units.ext ?_)) rfl
  · by_cases e : w' = w
    · subst e
      simp [jR, eX, glL, matrixExpGL, realPlaceLieVector]
    · simp [jR, eX, glL, e, Pi.mulSingle_eq_of_ne, realPlaceLieVector]
  · simp [jR, eX, glL, realPlaceLieVector]
theorem complexPlaceInclusion_exp (w : CP K) (X : SquareMatrix₇ n ℂ) (t) : jC w (matrixExpGL X t) = ((eX (complexPlaceLieVector w X) t, 1) : GK K n) := by
  refine Prod.ext (Prod.ext (funext fun w' => Units.ext ?_) (funext fun w' => Units.ext ?_)) rfl
  · simp [jC, eX, glL, complexPlaceLieVector]
  · by_cases e : w' = w
    · subst e
      simp [jC, eX, glL, matrixExpGL, complexPlaceLieVector]
    · simp [jC, eX, glL, e, Pi.mulSingle_eq_of_ne, complexPlaceLieVector]
theorem lieD_comm_real_real {w w' : RP K} (h : w ≠ w') (X X' : SquareMatrix₇ n ℝ) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) :
    lieDerivativeAlong (jR w) X (lieDerivativeAlong (jR w') X' φ) = lieDerivativeAlong (jR w') X' (lieDerivativeAlong (jR w) X φ) :=
  lie_comm (realPlaceInclusion_exp w X) (realPlaceInclusion_exp w' X') (Prod.ext (funext fun v => by
    show (if v = w then X else 0) * (if v = w' then X' else 0) = (if v = w' then X' else 0) * (if v = w then X else 0)
    by_cases a : v = w
    · simp [a, h]
    · simp [a]) rfl) hs
theorem commCC {w w' : CP K} (h : w ≠ w') (X X' : SquareMatrix₇ n ℂ) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) :
    lieDerivativeAlong (jC w) X (lieDerivativeAlong (jC w') X' φ) = lieDerivativeAlong (jC w') X' (lieDerivativeAlong (jC w) X φ) :=
  lie_comm (complexPlaceInclusion_exp w X) (complexPlaceInclusion_exp w' X') (Prod.ext rfl (funext fun v => by
    show (if v = w then X else 0) * (if v = w' then X' else 0) = (if v = w' then X' else 0) * (if v = w then X else 0)
    by_cases a : v = w
    · simp [a, h]
    · simp [a])) hs
theorem commRC (w : RP K) (w' : CP K) (X : SquareMatrix₇ n ℝ) (X' : SquareMatrix₇ n ℂ) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) :
    lieDerivativeAlong (jR w) X (lieDerivativeAlong (jC w') X' φ) = lieDerivativeAlong (jC w') X' (lieDerivativeAlong (jR w) X φ) :=
  lie_comm (realPlaceInclusion_exp w X) (complexPlaceInclusion_exp w' X') (by simp [realPlaceLieVector, complexPlaceLieVector]) hs
theorem smoothG_comp_inclusion {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (c0 : ArchimedeanMatrixAlgebra₂ K n) (L : (Fin n → Fin n → 𝕜) →L[ℝ] ArchimedeanMatrixAlgebra₂ K n)
    (e : ∀ x : GLFin n 𝕜, c0 + L x.val = rI (j x).1) (hj : ∀ x, (j x).2 = 1) {φ : Fa K n} (h : RankinSelbergTheory.Sm φ)
    (g : GK K n) : SmoothG (fun x : GLFin n 𝕜 => φ (g * j x)) := by
  refine ⟨fun x => RankinSelbergTheory.lc φ g (c0 + L x), (h g).comp (contDiff_const.add L.contDiff).contDiffOn fun x hx => ?_, fun x => ?_⟩
  · exact ⟨_, (e (GeneralLinearGroup.mkOfDetNeZero (of x) hx)).symm⟩
  · have e1 : c0 + L (fun a b => x.val a b) = rI (j x).1 := e x
    show _ = RankinSelbergTheory.lc φ g (c0 + L (fun a b => x.val a b))
    rw [e1, RankinSelbergTheory.A1.localChart_matrixRealisation]
    have e2 : j x = ((j x).1, 1) := Prod.ext rfl (hj x)
    exact congrArg (fun z => φ (g * z)) e2
def realPlaceLinearInclusion (w : RP K) : (Fin n → Fin n → ℝ) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K n := LinearMap.inl ℝ _ _ ∘ₗ
  LinearMap.single ℝ (fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
def complexPlaceLinearInclusion (w : CP K) : (Fin n → Fin n → ℂ) →ₗ[ℝ] ArchimedeanMatrixAlgebra₂ K n := LinearMap.inr ℝ _ _ ∘ₗ
  LinearMap.single ℝ (fun _ : CP K => Matrix (Fin n) (Fin n) ℂ) w ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
def entrywiseConjLinear : (Fin n → Fin n → ℂ) →ₗ[ℝ] (Fin n → Fin n → ℂ) where
  toFun x a b := conj (x a b)
  map_add' x y := by funext a b; simp
  map_smul' c x := by funext a b; simp
theorem realPlaceInclusion_eq_affine (w : RP K) (x : GLFin n ℝ) : 1 - realPlaceLinearInclusion w (1 : Matrix (Fin n) (Fin n) ℝ) + realPlaceLinearInclusion w x.val = rI (jR w x).1 := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show 1 - Pi.single (M := fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w 1 v +
      Pi.single (M := fun _ : RP K => Matrix (Fin n) (Fin n) ℝ) w x.val v =
      (Pi.mulSingle (M := fun _ : RP K => GLFin n ℝ) w x v).val
    by_cases q : v = w
    · subst q; simp
    · simp [q]
  · show (1 : Matrix (Fin n) (Fin n) ℂ) - 0 + 0 = 1
    simp
theorem complexPlaceInclusion_eq_affine (w : CP K) (x : GLFin n ℂ) : 1 - complexPlaceLinearInclusion w (1 : Matrix (Fin n) (Fin n) ℂ) + complexPlaceLinearInclusion w x.val = rI (jC w x).1 := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · show (1 : Matrix (Fin n) (Fin n) ℝ) - 0 + 0 = 1
    simp
  · show 1 - Pi.single (M := fun _ : CP K => Matrix (Fin n) (Fin n) ℂ) w 1 v +
      Pi.single (M := fun _ : CP K => Matrix (Fin n) (Fin n) ℂ) w x.val v =
      (Pi.mulSingle (M := fun _ : CP K => GLFin n ℂ) w x v).val
    by_cases q : v = w
    · subst q; simp
    · simp [q]
theorem smoothG_real_place {φ : Fa K n} (h : RankinSelbergTheory.Sm φ) (w : RP K) (g) : SmoothG fun x => φ (g * jR w x) :=
  smoothG_comp_inclusion (jR w) _ (LinearMap.toContinuousLinearMap (realPlaceLinearInclusion w)) (realPlaceInclusion_eq_affine w) (fun _ => rfl) h g
theorem smoothG_complex_place {φ : Fa K n} (h : RankinSelbergTheory.Sm φ) (w : CP K) (g) : SmoothG fun x => φ (g * jC w x) :=
  smoothG_comp_inclusion (jC w) _ (LinearMap.toContinuousLinearMap (complexPlaceLinearInclusion w)) (complexPlaceInclusion_eq_affine w) (fun _ => rfl) h g
theorem smoothG_complex_place_conj {φ : Fa K n} (h : RankinSelbergTheory.Sm φ) (w : CP K) (g) : SmoothG fun x => φ (g * (jC w).comp (cj n) x) :=
  smoothG_comp_inclusion ((jC w).comp (cj n)) _ (LinearMap.toContinuousLinearMap (complexPlaceLinearInclusion w ∘ₗ entrywiseConjLinear)) (fun x => complexPlaceInclusion_eq_affine w (cj n x))
    (fun _ => rfl) h g
theorem exists_realPlace_mul_commuting (w : RP K) (x : GK K n) : ∃ h x', x = jR w h * x' ∧ ∀ y, jR w y * x' = x' * jR w y := by
  refine ⟨x.1.1 w, ((Function.update x.1.1 w 1, x.1.2), x.2), ?_, fun y => ?_⟩
  · refine Prod.ext (Prod.ext (funext fun v => ?_) (by simp [jR])) (by simp [jR])
    by_cases q : v = w
    · subst q; simp [jR]
    · simp [jR, q]
  · refine Prod.ext (Prod.ext (funext fun v => ?_) (by simp [jR])) (by simp [jR])
    by_cases q : v = w
    · subst q; simp [jR]
    · simp [jR, q]
theorem exists_complexPlace_mul_commuting (w : CP K) (x : GK K n) : ∃ h x', x = jC w h * x' ∧ ∀ y, jC w y * x' = x' * jC w y := by
  refine ⟨x.1.2 w, ((x.1.1, Function.update x.1.2 w 1), x.2), ?_, fun y => ?_⟩
  · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun v => ?_)) (by simp [jC])
    by_cases q : v = w
    · subst q; simp [jC]
    · simp [jC, q]
  · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun v => ?_)) (by simp [jC])
    by_cases q : v = w
    · subst q; simp [jC]
    · simp [jC, q]
theorem exists_conjComplexPlace_mul_commuting (w : CP K) (x : GK K n) :
    ∃ h x', x = (jC w).comp (cj n) h * x' ∧ ∀ y, (jC w).comp (cj n) y * x' = x' * (jC w).comp (cj n) y := by
  obtain ⟨h, x', a, b⟩ := exists_complexPlace_mul_commuting w x
  exact ⟨cj n h, x', by rw [MonoidHom.comp_apply, complexConj_complexConj₃]; exact a, fun y => b _⟩
end IsobaricSumTheory.CapC2
end
