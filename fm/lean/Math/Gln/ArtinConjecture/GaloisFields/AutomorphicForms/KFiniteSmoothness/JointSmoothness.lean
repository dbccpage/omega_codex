import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.KFiniteSmoothness.DirectionalDerivatives
set_option autoImplicit false
open NumberField Filter Topology
open scoped Classical Matrix ContDiff
noncomputable section
namespace ArtinGaloisProofs.KTypeSmoothness
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (P : AutomorphicRepresentationsGL.Cusp K (Fin n))

abbrev ComplexPlaceCoordinateSpace (K : Type) [Field K] [NumberField K] (n : ℕ) : Type := AutomorphicRepresentationsGL.CP K → RamanujanSelberg.Bd.MM n ℂ

abbrev KFiniteSpanElement : Type := {ψ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ // ψ ∈ KFiniteSpan P}

def ChosenPlaceDerivative (v : KFiniteSpanElement P) (w : AutomorphicRepresentationsGL.CP K) : Matrix (Fin n) (Fin n) ℂ → AutomorphicRepresentationsGL.GA K (Fin n) → ℂ :=
  Classical.choose (exists_hasRightDerivAtComplexPlace P w v.2)
theorem derW_DV (v : KFiniteSpanElement P) (w : AutomorphicRepresentationsGL.CP K) : HasRightDerivAtComplexPlace P w v.1 (ChosenPlaceDerivative P v w) := Classical.choose_spec (exists_hasRightDerivAtComplexPlace P w v.2)

def dd (Y : ComplexPlaceCoordinateSpace K n) (v : KFiniteSpanElement P) : KFiniteSpanElement P := ⟨fun h => ∑ w, ChosenPlaceDerivative P v w (Matrix.of (Y w)) h, by
  have : (fun h => ∑ w, ChosenPlaceDerivative P v w (Matrix.of (Y w)) h) = ∑ w, ChosenPlaceDerivative P v w (Matrix.of (Y w)) := by
    funext h; simp [Finset.sum_apply]
  rw [this]; exact Submodule.sum_mem _ fun w _ => (derW_DV P v w).1 _⟩

theorem hasDerivAt_directionalDeriv (hn : 0 < n) (hu : P.Unitary) (v : KFiniteSpanElement P) (Y : ComplexPlaceCoordinateSpace K n) (h : AutomorphicRepresentationsGL.GA K (Fin n)) :
    HasDerivAt (fun t => v.1 (h * jAll K n (fun w => AutomorphicRepresentationsGL.matrixExpGL (Matrix.of (Y w)) t))) ((dd P Y v).1 h) 0 := by
  have := multi P hn hu (fun w => derW_DV P v w) (fun w => Matrix.of (Y w)) Finset.univ h
  have e : ∀ t, eT Finset.univ (fun w => Matrix.of (Y w)) t = fun w => AutomorphicRepresentationsGL.matrixExpGL (Matrix.of (Y w)) t :=
    fun t => funext fun w => by simp [eT]
  simp only [e] at this
  exact this

theorem isLinearMap_directionalDeriv (v : KFiniteSpanElement P) (h : AutomorphicRepresentationsGL.GA K (Fin n)) : IsLinearMap ℝ (fun Y : ComplexPlaceCoordinateSpace K n => (dd P Y v).1 h) :=
  ⟨fun Y Y' => by
    simp only [dd, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => ((derW_DV P v w).2.2 h).map_add _ _,
   fun c Y => by
    simp only [dd, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => ((derW_DV P v w).2.2 h).map_smul _ _⟩

theorem continuous_coe_VS (hn : 0 < n) (hu : P.Unitary) (v : KFiniteSpanElement P) : Continuous v.1 := continuous_of_mem_VV P hn hu v.2

abbrev bsE (K : Type) [Field K] [NumberField K] (n : ℕ) := Module.finBasis ℝ (ComplexPlaceCoordinateSpace K n)
def complexBasisCoord (i : Fin (Module.finrank ℝ (ComplexPlaceCoordinateSpace K n))) : ComplexPlaceCoordinateSpace K n →L[ℝ] ℂ :=
  Complex.ofRealCLM ∘L LinearMap.toContinuousLinearMap ((bsE K n).coord i)
theorem complexBasisCoord_apply (i : Fin (Module.finrank ℝ (ComplexPlaceCoordinateSpace K n))) (Y : ComplexPlaceCoordinateSpace K n) : complexBasisCoord i Y = (((bsE K n).repr Y i : ℝ) : ℂ) := rfl

def InvariantFrameDifferential (v : KFiniteSpanElement P) (h : AutomorphicRepresentationsGL.GA K (Fin n)) : ComplexPlaceCoordinateSpace K n →L[ℝ] ℂ := ∑ i, (dd P (bsE K n i) v).1 h • complexBasisCoord i

theorem invariantFrameDifferential_apply (v : KFiniteSpanElement P) (h : AutomorphicRepresentationsGL.GA K (Fin n)) (Y : ComplexPlaceCoordinateSpace K n) : InvariantFrameDifferential P v h Y = (dd P Y v).1 h := by
  let A : ComplexPlaceCoordinateSpace K n →ₗ[ℝ] ℂ := (isLinearMap_directionalDeriv P v h).mk' _
  have e : ∀ Y, (dd P Y v).1 h = A Y := fun Y => rfl
  simp only [InvariantFrameDifferential, e, _root_.sum_apply, _root_.smul_apply, complexBasisCoord_apply, smul_eq_mul]
  conv_rhs => rw [← (bsE K n).sum_repr Y]
  simp only [map_sum, map_smul, Complex.real_smul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem continuous_invariantFrameDifferential (hn : 0 < n) (hu : P.Unitary) (v : KFiniteSpanElement P) : Continuous (InvariantFrameDifferential P v) := by
  show Continuous fun h => ∑ i, (dd P (bsE K n i) v).1 h • complexBasisCoord i
  exact continuous_finsetSum _ fun i _ => (continuous_coe_VS P hn hu _).smul continuous_const

def EeP (y : ComplexPlaceCoordinateSpace K n) : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ := fun w => RamanujanSelberg.Bd.MatrixExpGL₂ (y w)

theorem continuous_placewiseExp : Continuous (EeP (K := K) (n := n)) :=
  continuous_pi fun w => RamanujanSelberg.Bd.continuous_matrixExpGL.comp (continuous_apply w)

theorem placewiseExp_smul (s : ℝ) (Y : ComplexPlaceCoordinateSpace K n) : EeP (s • Y) = fun w => AutomorphicRepresentationsGL.matrixExpGL (Matrix.of (Y w)) s :=
  funext fun w => RamanujanSelberg.Bd.matrixExpGL_smul s (Y w)

theorem placewiseExp_zero : EeP (0 : ComplexPlaceCoordinateSpace K n) = 1 := funext fun w => RamanujanSelberg.Bd.matrixExpGL_zero

theorem hasFDerivAt_placewiseExp_zero (hn : 0 < n) (hu : P.Unitary) (v : KFiniteSpanElement P) (g : AutomorphicRepresentationsGL.GA K (Fin n)) :
    HasFDerivAt (fun y => v.1 (g * jAll K n (EeP y))) (InvariantFrameDifferential P v g) 0 := by
  have := GT.Bd.radial (w := fun y : ComplexPlaceCoordinateSpace K n => v.1 (g * jAll K n (EeP y)))
    (L := fun y => InvariantFrameDifferential P v (g * jAll K n (EeP y))) (fun Y s => ?_)
    ((continuous_invariantFrameDifferential P hn hu v).comp (continuous_const.mul (cont_jAll.comp continuous_placewiseExp))).continuousAt
  · simpa [placewiseExp_zero] using this
  · simp only [placewiseExp_smul, invariantFrameDifferential_apply]
    exact der_at (fun t => jAll K n (fun w => AutomorphicRepresentationsGL.matrixExpGL (Matrix.of (Y w)) t))
      (fun s t => by rw [← map_mul]; congr 1; funext w; exact AutomorphicRepresentationsGL.Loc.expG_add _ _ _)
      (f := v.1) (f' := (dd P Y v).1) (fun h => hasDerivAt_directionalDeriv P hn hu v Y h) g s

def GmP (x : ComplexPlaceCoordinateSpace K n) : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ := fun w => RamanujanSelberg.Bd.GLOfEntries (x w)
def PhP (v : KFiniteSpanElement P) (g : AutomorphicRepresentationsGL.GA K (Fin n)) (x : ComplexPlaceCoordinateSpace K n) : ℂ := v.1 (g * jAll K n (GmP x))
def ProductOpenSet (K : Type) [Field K] [NumberField K] (n : ℕ) : Set (ComplexPlaceCoordinateSpace K n) := {x | ∀ w, x w ∈ AutomorphicRepresentationsGL.Loc.InvertibleMatrixSet ℂ (Fin n)}
theorem isOpen_productOpenSet : IsOpen (ProductOpenSet K n) := by
  have : ProductOpenSet K n = ⋂ w, (fun x : ComplexPlaceCoordinateSpace K n => x w) ⁻¹' AutomorphicRepresentationsGL.Loc.InvertibleMatrixSet ℂ (Fin n) := by ext x; simp [ProductOpenSet]
  rw [this]; exact isOpen_iInter_of_finite fun w => AutomorphicRepresentationsGL.Loc.isOpen_invertibleMatrixSet.preimage (continuous_apply w)
def exP (y : ComplexPlaceCoordinateSpace K n) : ComplexPlaceCoordinateSpace K n := fun w => RamanujanSelberg.Bd.ex (y w)
def piLeftMul (z : ComplexPlaceCoordinateSpace K n) : ComplexPlaceCoordinateSpace K n →L[ℝ] ComplexPlaceCoordinateSpace K n :=
  ContinuousLinearMap.pi fun w => (RamanujanSelberg.Bd.lm (z w)).comp (ContinuousLinearMap.proj w)
def piRightMul (y : ComplexPlaceCoordinateSpace K n) : ComplexPlaceCoordinateSpace K n →L[ℝ] ComplexPlaceCoordinateSpace K n :=
  ContinuousLinearMap.pi fun w => (RamanujanSelberg.Bd.rm (y w)).comp (ContinuousLinearMap.proj w)
theorem piLeftMul_eq_piRightMul (y z : ComplexPlaceCoordinateSpace K n) : piLeftMul z y = piRightMul y z := rfl
def PlacewiseInverse (x : ComplexPlaceCoordinateSpace K n) : ComplexPlaceCoordinateSpace K n := fun w => RamanujanSelberg.Bd.InverseEntries (x w)
theorem contDiffOn_placewiseInverse : ContDiffOn ℝ ∞ (PlacewiseInverse : ComplexPlaceCoordinateSpace K n → ComplexPlaceCoordinateSpace K n) (ProductOpenSet K n) :=
  contDiffOn_pi.2 fun w => (RamanujanSelberg.Bd.contDiffOn_inverseEntries (𝕜 := ℂ) (n := n)).comp (contDiff_apply ℝ _ w).contDiffOn fun x hx => hx w

theorem hasStrictFDerivAt_placewiseExp : HasStrictFDerivAt (exP : ComplexPlaceCoordinateSpace K n → ComplexPlaceCoordinateSpace K n)
    ((ContinuousLinearEquiv.refl ℝ (ComplexPlaceCoordinateSpace K n) : ComplexPlaceCoordinateSpace K n ≃L[ℝ] ComplexPlaceCoordinateSpace K n) : ComplexPlaceCoordinateSpace K n →L[ℝ] ComplexPlaceCoordinateSpace K n) 0 := by
  rw [hasStrictFDerivAt_pi']
  intro w
  have h := HasStrictFDerivAt.comp (f := fun y : ComplexPlaceCoordinateSpace K n => y w) (0 : ComplexPlaceCoordinateSpace K n) (RamanujanSelberg.Bd.ex_strict (𝕜 := ℂ) (n := n))
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : AutomorphicRepresentationsGL.CP K => RamanujanSelberg.Bd.MM n ℂ) w).hasStrictFDerivAt
  exact h.congr_fderiv (by ext; rfl)

theorem hasFDerivAt_of_mem_productOpenSet (hn : 0 < n) (hu : P.Unitary) (v : KFiniteSpanElement P) (g : AutomorphicRepresentationsGL.GA K (Fin n)) {x₀ : ComplexPlaceCoordinateSpace K n} (hx : x₀ ∈ ProductOpenSet K n) :
    HasFDerivAt (PhP P v g) ((InvariantFrameDifferential P v (g * jAll K n (GmP x₀))).comp (piLeftMul (PlacewiseInverse x₀))) x₀ := by
  set gg := GmP x₀ with hg
  have gv : ∀ w, (gg w).val = Matrix.of (x₀ w) := fun w => RamanujanSelberg.Bd.Gm_val (hx w)
  have iv : ∀ w, Matrix.of (RamanujanSelberg.Bd.InverseEntries (x₀ w)) = ((gg w)⁻¹).val := fun w => by
    rw [Matrix.coe_units_inv, gv]; rfl
  have ex0 : piLeftMul (PlacewiseInverse x₀) x₀ = exP 0 := by
    funext w
    have : Matrix.of (RamanujanSelberg.Bd.lm (RamanujanSelberg.Bd.InverseEntries (x₀ w)) (x₀ w)) = Matrix.of (RamanujanSelberg.Bd.ex (0 : RamanujanSelberg.Bd.MM n ℂ)) := by
      rw [RamanujanSelberg.Bd.lm_ap, iv, ← RamanujanSelberg.Bd.ex_val, RamanujanSelberg.Bd.matrixExpGL_zero, ← gv, ← Units.val_mul, inv_mul_cancel]
    exact this
  have s := hasStrictFDerivAt_placewiseExp (K := K) (n := n)
  let l := s.localInverse exP _ 0
  have l1 : HasFDerivAt l (ContinuousLinearMap.id ℝ (ComplexPlaceCoordinateSpace K n)) (piLeftMul (PlacewiseInverse x₀) x₀) := by
    rw [ex0]; exact s.to_localInverse.hasFDerivAt
  have l2 := l1.comp x₀ (piLeftMul (PlacewiseInverse x₀)).hasFDerivAt
  have q0 : (l ∘ piLeftMul (PlacewiseInverse x₀)) x₀ = 0 := by
    show l (piLeftMul (PlacewiseInverse x₀) x₀) = 0
    rw [ex0]; exact s.localInverse_apply_image
  have w : HasFDerivAt (fun y => v.1 (g * jAll K n gg * jAll K n (EeP y))) (InvariantFrameDifferential P v (g * jAll K n gg))
      ((l ∘ piLeftMul (PlacewiseInverse x₀)) x₀) := by
    rw [q0]; exact hasFDerivAt_placewiseExp_zero P hn hu v (g * jAll K n gg)
  have c := w.comp x₀ l2
  refine (c.congr_fderiv (by ext; rfl)).congr_of_eventuallyEq ?_
  have ev : ∀ᶠ x in 𝓝 x₀, exP (l (piLeftMul (PlacewiseInverse x₀) x)) = piLeftMul (PlacewiseInverse x₀) x :=
    ((piLeftMul (PlacewiseInverse x₀)).continuous.tendsto x₀).eventually (ex0 ▸ s.eventually_right_inverse)
  filter_upwards [isOpen_productOpenSet.mem_nhds hx, ev] with x h1 h2
  show v.1 (g * jAll K n (GmP x)) = v.1 (g * jAll K n gg * jAll K n (EeP (l (piLeftMul (PlacewiseInverse x₀) x))))
  rw [mul_assoc, ← map_mul]
  have hG : GmP x = gg * EeP (l (piLeftMul (PlacewiseInverse x₀) x)) := funext fun w => Units.ext (by
    have h2w : RamanujanSelberg.Bd.ex (l (piLeftMul (PlacewiseInverse x₀) x) w) = RamanujanSelberg.Bd.lm (RamanujanSelberg.Bd.InverseEntries (x₀ w)) (x w) := congrFun h2 w
    show (RamanujanSelberg.Bd.GLOfEntries (x w)).val = (gg w * RamanujanSelberg.Bd.MatrixExpGL₂ (l (piLeftMul (PlacewiseInverse x₀) x) w)).val
    rw [Units.val_mul, RamanujanSelberg.Bd.ex_val, RamanujanSelberg.Bd.Gm_val (h1 w), h2w, RamanujanSelberg.Bd.lm_ap, iv, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul])
  rw [hG]

theorem cdn (hn : 0 < n) (hu : P.Unitary) (m : ℕ) : ∀ (v : KFiniteSpanElement P) g, ContDiffOn ℝ m (PhP P v g) (ProductOpenSet K n) := by
  induction m with
  | zero =>
    intro v g
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_of_mem_productOpenSet P hn hu v g hx).continuousAt.continuousWithinAt
  | succ m ih =>
    intro v g
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply isOpen_productOpenSet.uniqueDiffOn]
    refine ⟨fun x hx => (hasFDerivAt_of_mem_productOpenSet P hn hu v g hx).differentiableAt.differentiableWithinAt, by simp, fun y => ?_⟩
    have e : ∀ x ∈ ProductOpenSet K n, fderivWithin ℝ (PhP P v g) (ProductOpenSet K n) x y =
        ∑ i, PhP P (dd P (bsE K n i) v) g x * (complexBasisCoord i ∘L piRightMul y) (PlacewiseInverse x) := fun x hx => by
      rw [fderivWithin_of_isOpen isOpen_productOpenSet hx, (hasFDerivAt_of_mem_productOpenSet P hn hu v g hx).fderiv]
      simp [InvariantFrameDifferential, PhP, piLeftMul_eq_piRightMul, mul_comm]
    refine (ContDiffOn.sum fun i _ => (ih _ g).mul ?_).congr e
    exact (complexBasisCoord i ∘L piRightMul y).contDiff.comp_contDiffOn (contDiffOn_placewiseInverse.of_le (by exact_mod_cast le_top))

theorem joint' (hn : 0 < n) (hu : P.Unitary) {ψ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (hψ : ψ ∈ P.fin) : JSm ψ := fun g =>
  ⟨PhP P ⟨ψ, Submodule.subset_span hψ⟩ g, contDiffOn_infty.2 fun m => cdn P hn hu m _ g, fun h => by
    show ψ (g * jAll K n h) = ψ (g * jAll K n (GmP fun w a b => (h w).val a b))
    congr 3
    funext w
    exact (RamanujanSelberg.Bd.Gm_g (h w)).symm⟩
end ArtinGaloisProofs.KTypeSmoothness
