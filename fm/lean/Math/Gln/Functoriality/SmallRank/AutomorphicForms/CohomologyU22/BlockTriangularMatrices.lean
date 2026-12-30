import Mathlib
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.PlacesAndProducts
section
open scoped Matrix ComplexConjugate
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {n : Type} [Fintype n] [DecidableEq n] (w : n → ℤ)
def Sh (M : Matrix n n ℂ) : Prop := ∀ a b, w a < w b → M a b = 0
variable {w}
theorem Sh.one : Sh w (1 : Matrix n n ℂ) := fun a b h => by
  rw [Matrix.one_apply_ne]; rintro rfl; exact lt_irrefl _ h
theorem Sh.add {M M' : Matrix n n ℂ} (h : Sh w M) (h' : Sh w M') : Sh w (M + M') := fun a b l => by
  simp [h a b l, h' a b l]
theorem Sh.smul {M : Matrix n n ℂ} (h : Sh w M) (s : ℂ) : Sh w (s • M) := fun a b l => by simp [h a b l]
theorem Sh.mul {M M' : Matrix n n ℂ} (h : Sh w M) (h' : Sh w M') : Sh w (M * M') := fun a b l => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (w a) (w c) with l1 | l1
  · rw [h a c l1, zero_mul]
  · rw [h' c b (lt_of_le_of_lt l1 l), mul_zero]
theorem Sh.inv {g : GL n ℂ} (h : Sh w g.val) : Sh w (g⁻¹).val := by
  have hb : Matrix.BlockTriangular g.val (OrderDual.toDual ∘ w) := fun a b l => h a b l
  have : Invertible g.val := g.invertible
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  intro a b l
  rw [Matrix.coe_units_inv]
  exact this l
def gr (w : n → ℤ) (f : ℤ → ℝ) (W : Matrix n n ℂ) : Matrix n n ℂ := Matrix.of fun a b => (f (w a - w b) : ℂ) * W a b
theorem gr_apply (f : ℤ → ℝ) (W : Matrix n n ℂ) (a b) : gr w f W a b = (f (w a - w b) : ℂ) * W a b := rfl
theorem gr_form {J W : Matrix n n ℂ} (hJ : ∀ a b, J a b ≠ 0 → w a + w b = 0) (h : W * J + J * Wᴴ = 0) (f : ℤ → ℝ) :
    gr w f W * J + J * (gr w f W)ᴴ = 0 := by
  ext a b
  have e1 : (gr w f W * J) a b = (f (w a + w b) : ℂ) * (W * J) a b := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : J c b = 0
    · simp [hc]
    · have : w a - w c = w a + w b := by have := hJ c b hc; omega
      rw [gr_apply, this, mul_assoc]
  have e2 : (J * (gr w f W)ᴴ) a b = (f (w a + w b) : ℂ) * (J * Wᴴ) a b := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : J a c = 0
    · simp [hc]
    · have : w b - w c = w a + w b := by have := hJ a c hc; omega
      rw [gr_apply, this]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
  have e3 := congrFun (congrFun h a) b
  simp only [Matrix.add_apply, Matrix.zero_apply] at e3 ⊢
  rw [e1, e2, ← mul_add, e3, mul_zero]
theorem gr_sh {f : ℤ → ℝ} (hf : ∀ k : ℤ, k < 0 → f k = 0) (W : Matrix n n ℂ) : Sh w (gr w f W) := fun a b l => by
  rw [gr_apply, hf _ (by omega)]; simp
theorem sh_gr_of_sh {f : ℤ → ℝ} {W : Matrix n n ℂ} (h : Sh w W) : Sh w (gr w f W) := fun a b l => by
  rw [gr_apply, h a b l, mul_zero]
theorem gr_diag (s : ℝ) (W : Matrix n n ℂ) :
    diagonal (fun a => ((Real.exp (-(s * w a)) : ℝ) : ℂ)) * W * diagonal (fun a => ((Real.exp (s * w a) : ℝ) : ℂ)) =
      gr w (fun k => Real.exp (-(s * k))) W := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, gr_apply]
  have : Real.exp (-(s * ((w a - w b : ℤ) : ℝ))) = Real.exp (-(s * w a)) * Real.exp (s * w b) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [this]; push_cast; ring
theorem comm_of {M : Matrix n n ℂ} (h : Sh w M) (h' : Sh w Mᴴ) (φ : ℤ → ℂ) :
    M * diagonal (fun a => φ (w a)) = diagonal (fun a => φ (w a)) * M := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_trichotomy (w a) (w b) with l | l | l
  · simp [h a b l]
  · rw [l, mul_comm]
  · have := h' b a l
    rw [Matrix.conjTranspose_apply, star_eq_zero] at this
    simp [this]
theorem tr_sq (Y : Matrix n n ℂ) : (Yᴴ * Y).trace.re = ∑ a, ∑ b, ‖Y a b‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
theorem trace_hermitian_part_contraction {W Y Y' : Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t) (hW : Sh w W) (hY : Yᴴ = Y) (hY' : Y'ᴴ = Y')
    (hs : (W - Y)ᴴ = -(W - Y)) (hs' : (gr w (fun k => Real.exp (-(t * k))) W - Y')ᴴ = -(gr w (fun k => Real.exp (-(t * k))) W - Y')) :
    (Y'ᴴ * Y').trace.re ≤ (Yᴴ * Y).trace.re := by
  have key : ∀ {W Y : Matrix n n ℂ}, Yᴴ = Y → (W - Y)ᴴ = -(W - Y) → ∀ a b, (2 : ℂ) * Y a b = W a b + star (W b a) := by
    intro W Y hY hs a b
    have e := congrFun (congrFun hs a) b
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply, star_sub] at e
    have e2 : star (Y b a) = Y a b := by
      have := congrFun (congrFun hY a) b
      simpa only [Matrix.conjTranspose_apply] using this
    rw [e2] at e
    linear_combination -e
  rw [tr_sq, tr_sq]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have k1 := key hY hs a b
  have k2 := key hY' hs' a b
  have nrm : ‖Y' a b‖ ≤ ‖Y a b‖ := by
    have two : ‖(2 : ℂ)‖ = 2 := by simp
    have l : ‖(2 : ℂ) * Y' a b‖ ≤ ‖(2 : ℂ) * Y a b‖ := by
      rw [k1, k2, gr_apply, gr_apply]
      rcases lt_trichotomy (w a) (w b) with l | l | l
      · have z : W a b = 0 := hW a b l
        have e0 : Real.exp (-(t * ((w b - w a : ℤ) : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : (0 : ℝ) ≤ ((w b - w a : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ w b - w a)
          nlinarith [mul_nonneg ht this]
        simp only [z, mul_zero, zero_add, star_mul', norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (norm_nonneg _) e0
      · simp [l]
      · have z : W b a = 0 := hW b a l
        have e0 : Real.exp (-(t * ((w a - w b : ℤ) : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : (0 : ℝ) ≤ ((w a - w b : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ w a - w b)
          nlinarith [mul_nonneg ht this]
        simp only [z, mul_zero, star_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (norm_nonneg _) e0
    rw [norm_mul, norm_mul, two] at l
    linarith
  exact pow_le_pow_left₀ (norm_nonneg _) nrm 2
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
def trivialCoefficients {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ) : S.CoefficientSystem Unit where
  W := 1
  sm a b x := ⟨fun _ => 1, contDiff_const, .of_forall fun _ => by simp⟩
  dW := 0
  hasDerivAtCoefficient Z a b := by simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  herm i := by simp
  unit k _ := by simp
  cas := 0
  casimirEq := by simp
  I := 1
  I_eq x := by simp
structure MatrixLieAlgebraData {I : Type} [Fintype I] {N : ℕ} {G ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
    [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G (I → Matrix (Fin N) (Fin N) ℂ) ι κ) : Prop where
  herm : ∀ Z, Z ∈ Set.range (noncompactCombination S) ↔ Z ∈ S.g ∧ ∀ i, (Z i)ᴴ = Z i
  skew : ∀ Z, InCompactLieAlgebra₂ S Z ↔ Z ∈ S.g ∧ ∀ i, (Z i)ᴴ = -Z i
  nrm : ∃ c : ℝ, 0 < c ∧ ∀ y, y ⬝ᵥ y = c * ∑ i, ((noncompactCombination S y i)ᴴ * noncompactCombination S y i).trace.re
  star : IsStarShapedChart S
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E]
abbrev AdelicUnitaryGroupTwoTwo : Type := UnitaryLift.EvenUnitaryGroup 2 (AdeleRingProduct E)
structure UnitaryTwoTwo : Type 1 where
  𝔅 : Type
  [rg : Ring 𝔅]
  [al : Algebra E 𝔅]
  [sr : StarRing 𝔅]
  [sm : StarModule E 𝔅]
  [fd : FiniteDimensional E 𝔅]
  A : Arc (E := E) 𝔅 4
  q : UnitaryTraceFormula.HermitianMatrixFrame A
  [lgI : LG A.ArchimedeanUnitaryProduct]
  [lgF : LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
  ι : Type
  κ : Type
  [fι : Fintype ι]
  [oι : LinearOrder ι]
  [fκ : Fintype κ]
  [dκ : DecidableEq κ]
  S : Sym A.ArchimedeanUnitaryProduct (A.I → Matrix (Fin 4) (Fin 4) ℂ) ι κ
  g : Glob A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)
  ef : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅 ≃ₜ* UUa E
  eq : UnitarySubgroupOfUnits 𝔅 ≃* UUq E
  eH : g.H ≃ₜ* AdelicUnitaryGroupTwoTwo E
  c : GL (Fin 4) ℂ
  pl : A.I ≃ AutomorphicRepresentationsGL.CP E
  emb : UnitaryTraceFormula.Emb A ∧ ∀ i, A.φ i = AutomorphicRepresentationsGL.coE (pl i)
  sig : ∀ i, A.p i = 2
  dim : Fintype.card ι = 8 * Fintype.card (AutomorphicRepresentationsGL.CP E)
  unitaryFiniteAdelicGroupProperty : HasCompactOpenSubgroupBasis (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)
  x0 : q.x₀ ∈ UnitaryTraceFormula.EverywhereIntegralSet E 4
  qe : ∀ x w, cp w (q.e x.1) = cp w q.x₀ * unitaryComponent w (ef x) * (cp w q.x₀)⁻¹
  rat : ∀ b, ef (rationalUnitaryInclusion b) = unitaryRationalToAdelic E (eq b)
  set : UnitarySetting A g S (trivialCoefficients S) fun _ _ => 1
  unitarySmoothness : g.SmoothedCuspFormsBounded₃ S
  θ : ∀ x, g.θ x = x
  r : ∀ x i, S.r x i = (x i).1.val
  memLieAlgebraIff : ∀ Z, Z ∈ S.g ↔ ∀ i, Z i * A.S i + A.S i * (Z i)ᴴ = 0
  lie : MatrixLieAlgebraData S
  uc : c.valᴴ * c.val = 1
  lat : ∀ x, x ∈ g.Γ ↔ eH x ∈ UnitaryWhittaker.ΓU _
  rad : ∀ U, U ∈ g.𝒩 ↔ ∃ U' ∈ (UnitaryWhittaker.unitaryDatumH E 2).𝒩, U = U'.comap eH.toMulEquiv.toMonoidHom
  inf : ∀ x i, ((g.e x).1 i).1.val = c.val * (ArithmeticGroupCohomology.reindexGLFour (eH x).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (pl i)) * (c⁻¹).val
  fin : ∀ x, (ef (g.e x).2).1.val = (eH x).1.val.map Prod.snd
attribute [instance] UnitaryTwoTwo.rg UnitaryTwoTwo.al UnitaryTwoTwo.sr UnitaryTwoTwo.sm UnitaryTwoTwo.fd UnitaryTwoTwo.lgI UnitaryTwoTwo.lgF UnitaryTwoTwo.fι UnitaryTwoTwo.oι UnitaryTwoTwo.fκ UnitaryTwoTwo.dκ
def UnitaryTwoTwoExists : Prop := UnitaryTraceFormula.AllK fun E _ _ => UnitaryLift.Unr E → Nonempty (UnitaryTwoTwo E)
variable {E}
def IsInfiniteParabolic (j : ℕ) (p : AdelicUnitaryGroupTwoTwo E) : Prop := ∀ a b, (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j a < (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j b → (UnitaryLift.mat p a b).1 = 0
def HasTrivialFinitePart (k : AdelicUnitaryGroupTwoTwo E) : Prop := k.1.val.map Prod.snd = 1
def IsSplitTorusElement₂ (j : ℕ) (t : ℝ) (a : AdelicUnitaryGroupTwoTwo E) : Prop := a.1.val = Matrix.diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t * (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j i)
structure StandardHeights (b : Fin 2 → AdelicUnitaryGroupTwoTwo E → ℝ) : Prop where
  inv : ∀ j : Fin 2, ∀ γ ∈ UnitaryWhittaker.ΓU _, IsInfiniteParabolic (j.val + 1) γ → ∀ x, b j (γ * x) = b j x
  uniq : ∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, ∀ x, 0 < b j x → 0 < b j (γ * x) → IsInfiniteParabolic (j.val + 1) γ
  right : ∀ j, ∀ k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact _, ∀ x, b j (x * k) = b j x
  usc : ∀ j, UpperSemicontinuous (b j)
  lip : ∃ C : ℝ, ∀ j x z, |b j (x * z) - b j x| ≤ C * (1 + Real.log (UnitaryWhittaker.ht z.1) + Real.log (UnitaryWhittaker.ht z.1⁻¹))
  up : ∀ (j : Fin 2) p a t, IsInfiniteParabolic (j.val + 1) p → IsSplitTorusElement₂ (j.val + 1) t a → 0 ≤ t → b j p + t ≤ b j (p * a)
  cmp : ∀ j j' : Fin 2, j ≠ j' → ∀ γ ∈ UnitaryWhittaker.ΓU _, ∀ p a t, IsInfiniteParabolic (j.val + 1) p → IsSplitTorusElement₂ (j.val + 1) t a → 0 ≤ t → 0 < b j p → 0 < b j' (γ * p) →
    b j' (γ * p) ≤ b j' (γ * (p * a))
  cpt : ∀ T, ∃ Q, IsCompact Q ∧ ∀ x, (∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, b j (γ * x) ≤ T) → ∃ γ ∈ UnitaryWhittaker.ΓU _, ∃ y ∈ Q, x = γ * y
  sieg : ∀ Ω c, (UnitaryWhittaker.unitaryDatumH E 2).IsΩ Ω → ∃ C : ℝ, ∀ x t, (UnitaryWhittaker.unitaryDatumH E 2).Sieg Ω c x t → ∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, b j (γ * x) ≤ C * (1 + ‖t‖)
def UnitaryTwoTwoHeights : Prop := TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → UnitaryWhittaker.UnitarySiegelSetAll → UnitaryWhittaker.THt → UnitaryTraceFormula.AllK fun E _ _ => UnitaryLift.Unr E → ∃ b, StandardHeights (E := E) b
def UnitaryTwoTwo.Kf (u : UnitaryTwoTwo E) : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) := (unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)).comap u.ef.toMulEquiv.toMonoidHom
def Cusp22 : Prop := UnitaryWhittaker.IwasawaDecompositionAll → UnitaryWhittaker.UnitarySiegelSetAll → UnitaryWhittaker.THt → UnitaryWhittaker.TDec → UnitaryTraceFormula.AllK fun E _ _ => UnitaryLift.Unr E → ∀ (u : UnitaryTwoTwo E) b, StandardHeights (E := E) b →
  ∃ C : Cusps u.S (latticeImage u.g) u.Kf 2, SmoothedCuspFormDecay u.g C
structure ProductLevelTwoTwo (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (S : Finset (Pl E)) : Prop where
  prod : ∃ J, IsLev J ∧ L.K = unitaryProductLevel₃ J ∧ ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)
  ker : ∃ J, IsLev J ∧ (∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧ ∀ x : L.K, x.1 ∈ unitaryProductLevel₃ J → L.χ x = 1
  split : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S
def TypeAt (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (w : Pl E) : Prop := ∃ j, IsUnitaryLocalEmbedding w j ∧ ∀ (z : GLv (Fin 4) w) (c : Fin 4), (∃ b, c < b) →
  ∃ (x : GLv (Fin 4) w) (h : j x ∈ L.K), z⁻¹ * x * z ∈ MaximalUnipotentRadical w c ∧ L.χ ⟨j x, h⟩ ≠ 1
abbrev UnitaryTwoTwo.lev (u : UnitaryTwoTwo E) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) : ArithmeticGroupCohomology.Level ℂ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) := pullLev u.ef.toMulEquiv.toMonoidHom L
def UnitaryTwoTwoCuspidality : Prop := UnitaryTraceFormula.LocalInputs₃ → UnitaryWhittaker.UnitaryMeasureAll → ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists → UnitaryTraceFormula.AllK fun E _ _ => UnitaryLift.Unr E → ∀ u : UnitaryTwoTwo E,
  (∀ (a : u.A.ArchimedeanUnitaryProduct → ℂ) (W : UnitaryTraceComparison.Half E) (τ : UnitaryTraceFormula.ProductTestFunction₅ E 4), Continuous a → HasCompactSupport a → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
    CuspFn u.g.𝒩 (u.g.tensorTestFunction₂ a fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1))) ∧
  ∀ L S, ProductLevelTwoTwo L S → OpenLev (u.lev L) ∧ IsCompact ((u.lev L).K : Set (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) ∧ (u.lev L).K ≤ u.Kf ∧
    (∃ (z : CentralDirections u.S 0) (π : latticeImage u.g →* UUq E), Quot (latticeImage u.g) z (unitaryRationalToAdelic E) u.ef.toMulEquiv.toMonoidHom π L) ∧
    ∀ w ∈ S, TypeAt L w → CuspLev (u.lev L) u.g ∧ ∀ j, IsUnitaryLocalEmbedding w j → ∀ ρ : Rp (GLv (Fin 4) w), ρ.Good →
      (∃ y, y ≠ 0 ∧ ∀ x (h : j x ∈ L.K), ρ.π x y = (L.χ ⟨j x, h⟩ : ℂ) • y) → AutomorphicRepresentationsGL.SC ρ
structure UnitaryTwoTwo.HarmonicModuleData (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (i : M.Y →ₗ[ℂ] (Finset u.ι × Unit → u.g.π.E)) (I : Module.End ℂ M.Y)
    (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) : Prop where
  harm : IsHarm u.g (trivialCoefficients u.S) 1 M i I
  rep : HarmonicRepresentative (S := u.S) u.g i h
  cmpt : ∀ y k, ∃ y', h y' = fun x P => if P.card = k then h y x P else 0
  tr : ∀ V, IsOpen V → (u.S.K : Set u.A.ArchimedeanUnitaryProduct) ⊆ V → ∃ Φ, EulerPoincareKernel u.S u.g.μG Φ ∧ (∀ x ∉ V, Φ x = 0) ∧ ∀ f, IsLocallyConstantCompactSupport₂ f →
    CuspFn u.g.𝒩 (u.g.tensorTestFunction₂ (fun x => (trivialCoefficients u.S).φ Φ (1⁻¹ * x)) f) →
    ∫ x in u.g.D, AutomorphicKernel u.g.Γ (u.g.tensorTestFunction₂ (fun x => (trivialCoefficients u.S).φ Φ (1⁻¹ * x)) f) (u.g.θ x) x ∂u.g.μ = finiteRankTrace₃ (I * opR u.g.μf M f)
def ForAllUnitaryTwoTwo (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)), Module.End ℂ M.Y →
    (M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) → Prop) : Prop :=
  UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E 4 → ∀ (u : UnitaryTwoTwo E) M i I h, u.HarmonicModuleData M i I h → P E u M I h
def UnitaryTwoTwoSupertrace : Prop := UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.Geo → EulerPoincareLefschetz → UnitaryTwoTwoCuspidality → UnitaryWhittaker.UnitaryMeasureAll → ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists → ForAllUnitaryTwoTwo fun E _ _ u M I h =>
  (∀ y k, HasDegree₂ k (h y) → I y = (-1 : ℂ) ^ k • y) ∧ ∀ (W : UnitaryTraceComparison.Half E) (τ : UnitaryTraceFormula.ProductTestFunction₅ E 4), (∃ w ∈ W.W, UnitaryTraceFormula.SupportedOnRegularSemisimple (τ.f w)) →
    (∃ w ∈ W.W, CuspLoc (τ.f w)) → finiteRankTrace₃ (I * opR u.g.μf M fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) =
      u.g.μf.real {x | u.q.e x.1 ∈ UnitaryTraceFormula.EverywhereIntegralSet E 4} * (2 * 6 ^ Fintype.card (AutomorphicRepresentationsGL.CP E)) * UnitaryTraceFormula.St W 0 τ
def UnitaryTwoTwoBaseChange : Prop := UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.Up → UnitaryTwoTwoSupertrace → UnitaryTraceFormula.Geo → EulerPoincareLefschetz → UnitaryTwoTwoCuspidality → UnitaryWhittaker.UnitaryMeasureAll → ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists → ForAllUnitaryTwoTwo fun E _ _ u M I h =>
  ∀ (N : Submodule ℂ M.Y) (k : ℕ) (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (GLv (Fin 4) w)) (w₀ : Pl E), IsIrreducibleSubrepresentation M N →
  (∀ y ∈ N, HasDegree₂ k (h y)) → UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N → (∀ w, cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w (ρ w) ∧ (w ∉ S → (ρ w).Sph)) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → w₀ ∈ S → AutomorphicRepresentationsGL.SC (ρ w₀) →
  (∀ v ∉ S, cP v ≠ v → ∀ N' k', IsIrreducibleSubrepresentation M N' → (∀ y ∈ N', HasDegree₂ k' (h y)) → Odd (k + k') → UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N' →
    (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → UnitaryTraceFormula.IsSplitLocalComponent u.q M N' w (ρ w)) →
    ∀ ρ', UnitaryTraceFormula.IsSplitLocalComponent u.q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1)) →
  ∃ Pi : Cusp E (Fin 4), UnitaryTraceFormula.Coh 0 Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ ∀ w, cP w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (Pi.loc w)
section chr
variable {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
def SphOp (w : Pl E) (k : ℕ) (t : T) : Prop := cP w ≠ w ∧ k ≤ 4 ∧ ∃ j, IsUnitaryLocalEmbedding w j ∧
  a.op t - ArithmeticGroupCohomology.dbl ℂ j (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (UnitaryTraceFormula.tk w 4 k) ∈ L.ideal
def NoLow (S : Finset (Pl E)) (θ : T →ₐ[ℂ] ℂ) : Prop := ∀ v ∉ S, cP v ≠ v →
  ∃ (L' : ArithmeticGroupCohomology.Level ℂ (UUa E)) (T' : Type) (_ : CommRing T') (_ : Algebra ℂ T') (a' : L'.Act T') (hL : L'.K ≤ L.K),
    (∀ x ∈ L.K, unitaryComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1 → x ∈ L'.K) ∧ (∀ x ∈ L'.K, unitaryComponent v x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1) ∧
    (∀ x : L'.K, L'.χ x = L.χ ⟨x, hL x.2⟩) ∧ ∃ (I : Type) (pl : I → Pl E) (n : I → ℕ) (t : I → T) (t' : I → T'),
      (∀ p, pl p ∉ S ∧ pl p ≠ v ∧ pl p ≠ cP v ∧ SphOp a (pl p) (n p) (t p) ∧ SphOp a' (pl p) (n p) (t' p)) ∧
      ∀ k < 4 * Fintype.card (AutomorphicRepresentationsGL.CP E), ∀ x : ArithmeticGroupCohomology.coh a' ℂ (unitaryRationalToAdelic E) k,
        (∀ p, t' p • x = algebraMap ℂ T' (θ (t p)) • x) → x = 0
end chr
def Chr : Prop := UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E 4 → ∀ (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : L.Act T), ProductLevelTwoTwo L S → (∃ w ∈ S, TypeAt L w) → ∀ k,
  (∃ s : Finset (ArithmeticGroupCohomology.coh a ℂ (unitaryRationalToAdelic E) k), (∀ x ∈ s, ∀ t w n, w ∉ S → SphOp a w n t → ∃ z : ℂ, t • x = algebraMap ℂ T z • x) ∧
    ∀ x, ∃ z : ArithmeticGroupCohomology.coh a ℂ (unitaryRationalToAdelic E) k → ℂ, x = ∑ y ∈ s, algebraMap ℂ T (z y) • y) ∧
  ∀ (x : ArithmeticGroupCohomology.coh a ℂ (unitaryRationalToAdelic E) k) (θ : T →ₐ[ℂ] ℂ), x ≠ 0 → (∀ t, t • x = algebraMap ℂ T (θ t) • x) → NoLow a S θ →
    k = 4 * Fintype.card (AutomorphicRepresentationsGL.CP E) ∧ ∃ Pi : Cusp E (Fin 4), UnitaryTraceFormula.Coh 0 Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ ∀ w j, cP w ≠ w → IsUnitaryLocalEmbedding w j →
      ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z (h : j z ∈ L.K), (Pi.loc w).π z y = (L.χ ⟨j z, h⟩ : ℂ) • y) ∧
        ∀ t z, a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y
def ChrOf : Prop := DeRhamInputs₂ → DeRhamIsomorphism₂ → PoincareLemmaSymmetricSpace → Res → RetractAcyclic → HarmonicCuspFormsInject₂ → CuspidalClassesHarmonic → HarmonicModuleStatement → UnitaryTwoTwoExists → UnitaryTwoTwoHeights → Cusp22 → UnitaryTwoTwoCuspidality → UnitaryTwoTwoSupertrace → UnitaryTwoTwoBaseChange → UnitaryTraceFormula.SpectralInputs → UnitaryTraceFormula.Up →
  UnitaryTraceFormula.Geo → EulerPoincareLefschetz → UnitaryWhittaker.IwasawaDecompositionAll → UnitaryWhittaker.UnitarySiegelSetAll → UnitaryWhittaker.THt → UnitaryWhittaker.UnitaryMeasureAll → UnitaryWhittaker.TDec → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists → Chr
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace IsotypicHarmonicDegree
def Hyps : Prop := DeRhamInputs₂ ∧ DeRhamIsomorphism₂ ∧ PoincareLemmaSymmetricSpace ∧ Res ∧ RetractAcyclic ∧ HarmonicCuspFormsInject₂ ∧ CuspidalClassesHarmonic ∧ HarmonicModuleStatement ∧ UnitaryTwoTwoExists ∧ UnitaryTwoTwoHeights ∧ Cusp22 ∧ UnitaryTwoTwoCuspidality ∧ UnitaryTwoTwoSupertrace ∧ UnitaryTwoTwoBaseChange ∧
  UnitaryTraceFormula.SpectralInputs ∧ UnitaryTraceFormula.Up ∧ UnitaryTraceFormula.Geo ∧ EulerPoincareLefschetz ∧ UnitaryWhittaker.IwasawaDecompositionAll ∧ UnitaryWhittaker.UnitarySiegelSetAll ∧ UnitaryWhittaker.THt ∧ UnitaryWhittaker.UnitaryMeasureAll ∧ UnitaryWhittaker.TDec ∧ TwistedTraceFormula.C.DegreeInvariance ∧ TwistedTraceFormula.C.DegreeSupermodularNorthcott ∧ ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def InV (u : UnitaryTwoTwo E) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ)
    (y : M.Y) : Prop := IsIsotypicVector (u.lev L) M y ∧ HasDegree₂ k (h y)
def lift (u : UnitaryTwoTwo E) (t : MonoidAlgebra ℂ (UUa E)) : MonoidAlgebra ℂ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) :=
  MonoidAlgebra.mapDomain u.ef.symm t
structure Iso (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ) (ψ : M.Y → ArithmeticGroupCohomology.coh a ℂ (unitaryRationalToAdelic E) k) : Prop where
  add : ∀ y z, InV u L h k y → InV u L h k z → ψ (y + z) = ψ y + ψ z
  smul : ∀ (s : ℂ) y, InV u L h k y → ψ (s • y) = algebraMap ℂ T s • ψ y
  inj : ∀ y, InV u L h k y → ψ y = 0 → y = 0
  surj : ∀ x, ∃ y, InV u L h k y ∧ ψ y = x
  pres : ∀ t y, InV u L h k y → InV u L h k (M.π.asAlgebraHom (lift u (a.op t)) y)
  hk : ∀ t y, InV u L h k y → ψ (M.π.asAlgebraHom (lift u (a.op t)) y) = t • ψ y
def IsDeRhamModel₂ (u : UnitaryTwoTwo E) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) : Prop :=
  ∀ (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T), ProductLevelTwoTwo L S →
    (∃ w ∈ S, TypeAt L w) → ∀ k, ∃ ψ, Iso u a h k ψ
def Eig (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ) (θ : T →ₐ[ℂ] ℂ) (y : M.Y) : Prop :=
  InV u L h k y ∧ y ≠ 0 ∧ ∀ t, M.π.asAlgebraHom (lift u (a.op t)) y = θ t • y
end IsotypicHarmonicDegree
end LocallySymmetricDeRham
namespace LocallySymmetricDeRham
namespace IsotypicHarmonicDegree
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def ModelP : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E 4 →
  ∃ (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) (i : _) (I : _) (h : _), u.HarmonicModuleData M i I h ∧ UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M ∧ IsDeRhamModel₂ u h
def SphericalEigenvectorSpanning : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E 4 → ∀ (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h, u.HarmonicModuleData M i I h →
  UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel₂ u h → ∀ (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T),
  ProductLevelTwoTwo L S → (∃ w ∈ S, TypeAt L w) → ∀ k, ∃ s : Finset M.Y, (∀ y ∈ s, InV u L h k y) ∧
    (∀ y ∈ s, ∀ t w n, w ∉ S → SphOp a w n t → ∃ z : ℂ, M.π.asAlgebraHom (lift u (a.op t)) y = z • y) ∧
    ∀ y, InV u L h k y → ∃ z : M.Y → ℂ, y = ∑ y' ∈ s, z y' • y'
def EigensystemMiddleDegree₂ : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E 4 → ∀ (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h, u.HarmonicModuleData M i I h →
  UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel₂ u h → ∀ (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T),
  ProductLevelTwoTwo L S → (∃ w ∈ S, TypeAt L w) → ∀ k θ y, Eig u a h k θ y → NoLow a S θ → k = 4 * Fintype.card (AutomorphicRepresentationsGL.CP E)
def PiP : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E 4 → ∀ (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h, u.HarmonicModuleData M i I h →
  UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel₂ u h → ∀ (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T),
  ProductLevelTwoTwo L S → (∃ w ∈ S, TypeAt L w) → ∀ θ y, Eig u a h (4 * Fintype.card (AutomorphicRepresentationsGL.CP E)) θ y → NoLow a S θ →
    ∃ Pi : Cusp E (Fin 4), UnitaryTraceFormula.Coh 0 Pi ∧ UnitaryTraceFormula.SphIn Pi ∧ ∀ w j, cP w ≠ w → IsUnitaryLocalEmbedding w j →
      ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z (h : j z ∈ L.K), (Pi.loc w).π z y = (L.χ ⟨j z, h⟩ : ℂ) • y) ∧
        ∀ t z, a.op t - MonoidAlgebra.mapDomain j z ∈ L.ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y
end IsotypicHarmonicDegree
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace IsotypicHarmonicDegree
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem inV_zero (u : UnitaryTwoTwo E) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)}
    (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ) : InV u L h k 0 := by
  refine ⟨fun g => by simp, fun x P _ => by simp⟩
theorem inV_add (u : UnitaryTwoTwo E) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)}
    (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ) {y z : M.Y} (hy : InV u L h k y) (hz : InV u L h k z) :
    InV u L h k (y + z) := by
  refine ⟨fun g => by simp [hy.1 g, hz.1 g, smul_add], fun x P hP => ?_⟩
  simp [map_add, hy.2 x P hP, hz.2 x P hP]
theorem inV_smul (u : UnitaryTwoTwo E) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)}
    (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ) (s : ℂ) {y : M.Y} (hy : InV u L h k y) :
    InV u L h k (s • y) := by
  refine ⟨fun g => by simp [hy.1 g, smul_comm s], fun x P hP => ?_⟩
  simp [map_smul, hy.2 x P hP]
end IsotypicHarmonicDegree
end LocallySymmetricDeRham
namespace LocallySymmetricDeRham
namespace IsotypicHarmonicDegree
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
section iso
variable {u : UnitaryTwoTwo E} {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T}
  {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι} {k : ℕ} {ψ : M.Y → ArithmeticGroupCohomology.coh a ℂ (unitaryRationalToAdelic E) k}
theorem iso_zero (hψ : Iso u a h k ψ) : ψ 0 = 0 := by
  have := hψ.smul 0 0 (inV_zero u L h k)
  simpa using this
theorem iso_sum (hψ : Iso u a h k ψ) (z : M.Y → ℂ) (s : Finset M.Y) (hs : ∀ y ∈ s, InV u L h k y) :
    InV u L h k (∑ y ∈ s, z y • y) ∧ ψ (∑ y ∈ s, z y • y) = ∑ y ∈ s, algebraMap ℂ T (z y) • ψ y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using inV_zero u L h k, by simpa using iso_zero hψ⟩
  | insert b s hb ih =>
    have ih' := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    have hb' := inV_smul u L h k (z b) (hs b (Finset.mem_insert_self b s))
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    refine ⟨inV_add u L h k hb' ih'.1, ?_⟩
    rw [hψ.add _ _ hb' ih'.1, hψ.smul _ _ (hs b (Finset.mem_insert_self b s)), ih'.2]
theorem iso_inj (hψ : Iso u a h k ψ) {y y' : M.Y} (hy : InV u L h k y) (hy' : InV u L h k y') (e : ψ y = ψ y') :
    y = y' := by
  have h1 := inV_smul u L h k (-1) hy'
  have h2 := hψ.inj _ (inV_add u L h k hy h1) (by
    rw [hψ.add _ _ hy h1, hψ.smul _ _ hy', e, map_neg, map_one, neg_one_smul, add_neg_cancel])
  have : y + -y' = 0 := by simpa using h2
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
end iso
end IsotypicHarmonicDegree
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace IsotypicHarmonicDegree
theorem chrOf_of (hMo : ModelP) (hSe : SphericalEigenvectorSpanning) (hDe : EigensystemMiddleDegree₂) (hPi : PiP) : ChrOf := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
  have H : Hyps := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
  intro E _ _ hB L S T _ _ a hL hT k
  obtain ⟨u, M, i, I, h, hm, hHM, md⟩ := hMo H E hB
  obtain ⟨ψ, hψ⟩ := md L S T a hL hT k
  obtain ⟨s, hs1, hs2, hs3⟩ := hSe H E hB u M i I h hm hHM md L S T a hL hT k
  refine ⟨⟨s.image ψ, ?_, ?_⟩, ?_⟩
  · intro x hx t w n hw hsp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z, hz⟩ := hs2 y hy t w n hw hsp
    refine ⟨z, ?_⟩
    rw [← hψ.hk t y (hs1 y hy), hz, hψ.smul z y (hs1 y hy)]
  · intro x
    obtain ⟨y, hy, rfl⟩ := hψ.surj x
    obtain ⟨z, hz⟩ := hs3 y hy
    refine ⟨fun x' => z (if hx : ∃ y' ∈ s, ψ y' = x' then hx.choose else 0), ?_⟩
    rw [Finset.sum_image (fun y₁ h₁ y₂ h₂ e => iso_inj hψ (hs1 y₁ h₁) (hs1 y₂ h₂) e)]
    conv_lhs => rw [hz, (iso_sum hψ z s hs1).2]
    refine Finset.sum_congr rfl fun y' hy' => ?_
    have hx : ∃ y'' ∈ s, ψ y'' = ψ y' := ⟨y', hy', rfl⟩
    dsimp only
    rw [dif_pos hx, iso_inj hψ (hs1 _ hx.choose_spec.1) (hs1 y' hy') hx.choose_spec.2]
  · intro x θ hx0 hxe hNL
    obtain ⟨y, hy, rfl⟩ := hψ.surj x
    have hE : Eig u a h k θ y := by
      refine ⟨hy, fun h0 => hx0 (by rw [h0]; exact iso_zero hψ), fun t => ?_⟩
      refine iso_inj hψ (hψ.pres t y hy) (inV_smul u L h k (θ t) hy) ?_
      rw [hψ.hk t y hy, hψ.smul _ _ hy, hxe t]
    have hk := hDe H E hB u M i I h hm hHM md L S T a hL hT k θ y hE hNL
    subst hk
    exact ⟨rfl, hPi H E hB u M i I h hm hHM md L S T a hL hT θ y hE hNL⟩
end IsotypicHarmonicDegree
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GroupAlgebraTransport
open IsotypicHarmonicDegree
section lev
variable {Gf 𝒢 : Type} [Group Gf] [Group 𝒢] (e : Gf ≃* 𝒢) (L : ArithmeticGroupCohomology.Level ℂ 𝒢)
def monoidAlgebraMapRingHom {A B : Type} [Group A] [Group B] (f : A →* B) : MonoidAlgebra ℂ A →+* MonoidAlgebra ℂ B :=
  MonoidAlgebra.mapDomainRingHom ℂ f
theorem monoidAlgebraMapRingHom_apply {A B : Type} [Group A] [Group B] (f : A →* B) (x : MonoidAlgebra ℂ A) :
    monoidAlgebraMapRingHom f x = MonoidAlgebra.mapDomain f x := rfl
theorem monoidAlgebraMapRingHom_symm_apply (x : MonoidAlgebra ℂ Gf) : monoidAlgebraMapRingHom e.symm.toMonoidHom (monoidAlgebraMapRingHom e.toMonoidHom x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single a b => simp [monoidAlgebraMapRingHom_apply, MonoidAlgebra.mapDomain_single]
theorem monoidAlgebraMapRingHom_apply_symm (x : MonoidAlgebra ℂ 𝒢) : monoidAlgebraMapRingHom e.toMonoidHom (monoidAlgebraMapRingHom e.symm.toMonoidHom x) = x := by
  simpa using monoidAlgebraMapRingHom_symm_apply e.symm x
theorem ideal_fwd {x} (hx : x ∈ (pullLev e.toMonoidHom L).ideal) : monoidAlgebraMapRingHom e.toMonoidHom x ∈ L.ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨⟨e k.1, k.2⟩, ?_⟩
    rw [map_sub]
    simp only [monoidAlgebraMapRingHom_apply, MonoidAlgebra.mapDomain_single]
    simp [pullLev]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact L.ideal.mul_mem_left _ hx
theorem map_symm_mem_pullLev_ideal {y} (hy : y ∈ L.ideal) : monoidAlgebraMapRingHom e.symm.toMonoidHom y ∈ (pullLev e.toMonoidHom L).ideal := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have hk : e.symm k.1 ∈ (pullLev e.toMonoidHom L).K := by
      show e (e.symm k.1) ∈ L.K
      simp
    refine Ideal.subset_span ⟨⟨e.symm k.1, hk⟩, ?_⟩
    have : (pullLev e.toMonoidHom L).χ ⟨e.symm k.1, hk⟩ = L.χ k := by
      show L.χ ⟨e (e.symm k.1), _⟩ = L.χ k
      congr 1
      exact Subtype.ext (by simp)
    beta_reduce
    rw [map_sub, this]
    simp only [monoidAlgebraMapRingHom_apply, MonoidAlgebra.mapDomain_single]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact (pullLev e.toMonoidHom L).ideal.mul_mem_left _ hx
theorem hecke_pull {t} (ht : t ∈ L.hecke) : monoidAlgebraMapRingHom e.symm.toMonoidHom t ∈ (pullLev e.toMonoidHom L).hecke := by
  intro x hx
  have h1 := ht _ (ideal_fwd e L hx)
  have h2 := map_symm_mem_pullLev_ideal e L h1
  rwa [map_mul, monoidAlgebraMapRingHom_symm_apply] at h2
end lev
theorem heck_phiModuleDegree {G Gf ι : Type} [Group Gf] {k : ℕ} (t : MonoidAlgebra ℂ Gf) {c : Frm G Gf ι} (hc : HasDegree₂ k c) :
    HasDegree₂ k (heckeAction₂ t c) := by
  intro x P hP
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp [heckeAction₂]
  | add f g hf hg => simpa [heckeAction₂, map_add] using congrArg₂ (· + ·) hf hg
  | single a b => simp [heckeAction₂, ArithmeticGroupCohomology.transl_single, hc _ P hP]
end GroupAlgebraTransport
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GroupAlgebraTransport
open IsotypicHarmonicDegree
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem lift_hecke (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {t} (ht : t ∈ L.hecke) : lift u t ∈ (u.lev L).hecke :=
  hecke_pull u.ef.toMulEquiv L ht
theorem map_lift (u : UnitaryTwoTwo E) (s : MonoidAlgebra ℂ (UUa E)) :
    MonoidAlgebra.mapDomain (u.ef.toMulEquiv.toMonoidHom) (lift u s) = s :=
  monoidAlgebraMapRingHom_apply_symm u.ef.toMulEquiv s
theorem iso_of (u : UnitaryTwoTwo E) {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} (h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι) (k : ℕ) (z : CentralDirections u.S 0)
    {cl : Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι → ArithmeticGroupCohomology.coh a ℂ (unitaryRationalToAdelic E) k}
    (hcm : ClMap (latticeImage u.g) z (unitaryRationalToAdelic E) u.ef.toMulEquiv.toMonoidHom a k cl)
    (hForm : ∀ y, IsIsotypicVector (u.lev L) M y ↔ Form u.S (latticeImage u.g) (u.lev L) (h y))
    (hHeckeEigenfunctionLastRow : ∀ (t : MonoidAlgebra ℂ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) y, h (M.π.asAlgebraHom t y) = heckeAction₂ t (h y))
    (hcl : ∀ y, dExt u.S (h y) = 0)
    (hinj : ∀ y, IsIsotypicVector (u.lev L) M y → IsExactForm₂ u.S (latticeImage u.g) (u.lev L) (h y) → y = 0)
    (hsurj : ∀ c, Form u.S (latticeImage u.g) (u.lev L) c → HasDegree₂ k c → dExt u.S c = 0 →
      ∃ y, IsIsotypicVector (u.lev L) M y ∧ HasDegree₂ k (h y) ∧ IsExactForm₂ u.S (latticeImage u.g) (u.lev L) (c - h y))
    (hlin : ∀ c c' (s : ℂ), Form u.S (latticeImage u.g) (u.lev L) c → Form u.S (latticeImage u.g) (u.lev L) c' →
      Form u.S (latticeImage u.g) (u.lev L) (s • c + c') ∧ dExt u.S (s • c + c') = s • dExt u.S c + dExt u.S c')
    (hheck : ∀ c, Form u.S (latticeImage u.g) (u.lev L) c → ∀ t ∈ (u.lev L).hecke, Form u.S (latticeImage u.g) (u.lev L) (heckeAction₂ t c)) :
    Iso u a h k fun y => cl (h y) := by
  have bas : ∀ c : Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι, z.Bas c := fun c j => Fin.elim0 j
  have fm : ∀ {y}, InV u L h k y → Form u.S (latticeImage u.g) (u.lev L) (h y) := fun hy => (hForm _).1 hy.1
  have i0 : InV u L h k (0 : M.Y) := ⟨fun v => by simp, by rw [map_zero]; exact fun _ _ _ => rfl⟩
  have c0 : cl (h 0) = 0 := (hcm.ker (h 0) (fm i0) (bas _) i0.2 (hcl 0)).2
    ⟨h 0, fm i0, bas _, by rw [hcl 0, map_zero]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y w hy hw
    have := hcm.lin (h y) (h w) 1 (fm hy) (bas _) hy.2 (hcl y) (fm hw) (bas _) hw.2 (hcl w)
    simp only [one_smul, map_one] at this
    show cl (h (y + w)) = _
    rw [map_add]; exact this
  · intro s y hy
    have := hcm.lin (h y) (h 0) s (fm hy) (bas _) hy.2 (hcl y) (fm i0) (bas _) i0.2 (hcl 0)
    rw [c0, add_zero, map_zero, add_zero] at this
    show cl (h (s • y)) = _
    rw [map_smul]; exact this
  · intro y hy h0
    exact hinj y hy.1 (by
      obtain ⟨β, f, -, e⟩ := (hcm.ker (h y) (fm hy) (bas _) hy.2 (hcl y)).1 h0
      exact ⟨β, f, e⟩)
  · intro x
    obtain ⟨c, fc, -, dc, ec, rfl⟩ := hcm.surj x
    obtain ⟨y, iy, dy, β, fβ, eβ⟩ := hsurj c fc dc ec
    refine ⟨y, ⟨iy, dy⟩, ?_⟩
    have fy := (hForm y).1 iy
    obtain ⟨fw, dw⟩ := hlin (h y) c (-1) fy fc
    have ew : (-1 : ℂ) • h y + c = c - h y := by
      rw [neg_smul, one_smul]; abel
    have degw : HasDegree₂ k ((-1 : ℂ) • h y + c) := by
      intro x P hP
      simp [dy x P hP, dc x P hP]
    have z0 : cl ((-1 : ℂ) • h y + c) = 0 :=
      (hcm.ker _ fw (bas _) degw (by rw [dw, hcl y, ec]; simp)).2 ⟨β, fβ, bas _, by rw [eβ, ew]⟩
    have l := hcm.lin (h y) c (-1) fy (bas _) dy (hcl y) fc (bas _) dc ec
    rw [z0, map_neg, map_one, neg_smul, one_smul] at l
    exact neg_add_eq_zero.1 l.symm
  · intro t y hy
    refine ⟨(hForm _).2 ?_, ?_⟩
    · rw [hHeckeEigenfunctionLastRow]; exact hheck _ (fm hy) _ (lift_hecke u (a.mem t))
    · rw [hHeckeEigenfunctionLastRow]; exact heck_phiModuleDegree _ hy.2
  · intro t y hy
    show cl (h _) = _
    rw [hHeckeEigenfunctionLastRow]
    exact hcm.hk (h y) t _ (fm hy) (bas _) hy.2 (hcl y) (map_lift u _)
end GroupAlgebraTransport
theorem modelP_holds : IsotypicHarmonicDegree.ModelP := by
  rintro ⟨hIn0, hDR, hPo, hRes, hAcy, hInj, hSur, hAUT, hEx, hHt, hCu, hOk, hTr, hUp, hIn1, hUUp, hGeo, hEP, hIwa, hSieg,
    hTHt, hTMeas, hTDec, hD1, hD2, hLoc⟩ E _ _ hB
  have hU : UnitaryLift.Unr E := hB.1.1
  obtain ⟨u⟩ := hEx E hU
  have hEPa := hIn0.1
  have hCalc := hIn0.2.2.1
  have hSmoo := hIn0.2.2.2.2.1
  have hHR := hIn0.2.2.2.2.2.2.2.1
  obtain ⟨M, i, I, hH, -, -, tr⟩ := hAUT hEPa.1 hEPa.2.2.1 hEPa.2.1 hEPa.2.2.2 _ _ _ _ _ Unit u.g u.S (trivialCoefficients u.S) u.unitaryFiniteAdelicGroupProperty u.unitarySmoothness
    (by simp [trivialCoefficients]) 1 id u.set.th
  obtain ⟨h, hR, -, -, -, hCmp, hFI, hHk, -⟩ := hHR hEPa hCalc hSmoo _ _ _ _ _ u.S u.unitaryFiniteAdelicGroupProperty Unit (trivialCoefficients u.S) u.g 1 M i I
    (fun _ => rfl) u.unitarySmoothness hH
  refine ⟨u, M, i, I, h, ⟨hH, hR, hCmp, tr⟩, hH.hm, ?_⟩
  intro L S T _ _ a hL ⟨w, hw, hty⟩ k
  obtain ⟨b, hb⟩ := hHt hD1 hD2 hSieg hTHt E hU
  obtain ⟨C, hDA⟩ := hCu hIwa hSieg hTHt hTDec E hU u b hb
  obtain ⟨opn, cptK, le, ⟨z, π, q⟩, hcusp⟩ := (hOk hIn1.1 hTMeas hLoc E hU u).2 L S hL
  have cal := hCalc _ _ _ _ _ u.S u.unitaryFiniteAdelicGroupProperty (latticeImage u.g) (u.lev L)
  obtain ⟨cl, hcm⟩ := hDR hCalc hPo hRes hAcy _ _ _ _ _ u.S u.unitaryFiniteAdelicGroupProperty u.lie.star (latticeImage u.g) 0 z (UUq E) (UUa E) T (unitaryRationalToAdelic E) _ π L a q k
  refine ⟨_, GroupAlgebraTransport.iso_of u a h k z hcm (hFI _) hHk (fun y => (hR.cl y).1) ?_ ?_ ?_ ?_⟩
  · exact fun y iy ex => hInj hIn0 _ _ _ _ _ u.S u.unitaryFiniteAdelicGroupProperty Unit (trivialCoefficients u.S) u.g 1 M i I (fun _ => rfl) u.unitarySmoothness hH h hR
      (u.lev L) u.Kf 2 C hDA opn le y iy ex
  · exact fun c fc dc ec => hSur hIn0 _ _ _ _ _ u.S u.unitaryFiniteAdelicGroupProperty Unit (trivialCoefficients u.S) u.g 1 M i I (fun _ => rfl) u.unitarySmoothness hH u.lie.star h hR
      (u.lev L) u.Kf 2 C hDA opn le cptK (hcusp w hw hty).1 c k fc dc ec
  · exact fun c c' s f f' => ⟨(cal.1 c c' s f f').1, (cal.1 c c' s f f').2.1⟩
  · exact fun c fc t ht => ((cal.2.1 c fc).2.2.2.2.2.2.2.1 t ht).1
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def wt4 (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (j : ℕ) (a : Fin 4) : ℤ := (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j (ArithmeticGroupCohomology.ix4.symm a)
theorem wQ_tau_eq_neg₂ {j : ℕ} (hj : j ≤ 2) (i) : (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j ((UnitaryWhittaker.unitaryDatumH E 2).τ i) = -(UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j i := by
  have := (UnitaryWhittaker.unitaryDatumH E 2).neg i
  have n2 : (UnitaryWhittaker.unitaryDatumH E 2).n = 2 := rfl
  unfold UnitaryWhittaker.UnitaryBorelDatum.maximalParabolicCocharacter₂
  rw [this, n2]
  split_ifs <;> push_cast at * <;> omega
theorem wt_lt_of_wQ_lt₂ (j : ℕ) (a b) (h : (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j a < (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j b) : (UnitaryWhittaker.unitaryDatumH E 2).wt a < (UnitaryWhittaker.unitaryDatumH E 2).wt b := by
  unfold UnitaryWhittaker.UnitaryBorelDatum.maximalParabolicCocharacter₂ at h
  split_ifs at h <;> omega
variable (u : UnitaryTwoTwo E)
def hh : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 ≃ₜ* AdelicUnitaryGroupTwoTwo E := u.g.e.symm.trans u.eH
theorem infinite_component_eq_conj_hh₂ (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (i) :
    (z.1 i).1.val = u.c.val * (ArithmeticGroupCohomology.reindexGLFour (hh u z).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i)) * (u.c⁻¹).val := by
  have := u.inf (u.g.e.symm z) i
  simpa [hh] using this
theorem finite_component_eq_hh (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) : (u.ef z.2).1.val = (hh u z).1.val.map Prod.snd := by
  have := u.fin (u.g.e.symm z)
  simpa [hh] using this
theorem placeComponentHom_mul (z z') : hh u (z * z') = hh u z * hh u z' := map_mul _ _ _
def cf (Z : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := (u.c⁻¹).val * Z * u.c.val
theorem frame_inv_mul_self : (u.c⁻¹).val * u.c.val = 1 := Units.inv_mul _
theorem frame_mul_inv_self : u.c.val * (u.c⁻¹).val = 1 := Units.mul_inv _
theorem frame_inv_eq_conjTranspose : (u.c⁻¹).val = u.c.valᴴ := by
  have := u.uc
  calc (u.c⁻¹).val = (u.c.valᴴ * u.c.val) * (u.c⁻¹).val := by rw [this, one_mul]
    _ = _ := by rw [mul_assoc, frame_mul_inv_self, mul_one]
theorem matrixCoefficientMap_mul (Z Z') : cf u (Z * Z') = cf u Z * cf u Z' := by
  simp only [cf]
  calc _ = (u.c⁻¹).val * Z * (u.c.val * (u.c⁻¹).val) * Z' * u.c.val := by rw [frame_mul_inv_self]; simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]
theorem matrixCoefficientMap_one : cf u 1 = 1 := by simp [cf, frame_inv_mul_self]
theorem matrixCoefficientMap_add (Z Z') : cf u (Z + Z') = cf u Z + cf u Z' := by simp only [cf, mul_add, add_mul]
theorem matrixCoefficientMap_sub (Z Z') : cf u (Z - Z') = cf u Z - cf u Z' := by simp only [cf, mul_sub, sub_mul]
theorem matrixCoefficientMap_smul (s : ℂ) (Z) : cf u (s • Z) = s • cf u Z := by simp only [cf, Matrix.mul_smul, Matrix.smul_mul]
def fc (W : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := u.c.val * W * (u.c⁻¹).val
theorem changeFrame_changeFrameInv (W) : cf u (fc u W) = W := by
  simp only [cf, fc]
  calc _ = ((u.c⁻¹).val * u.c.val) * W * ((u.c⁻¹).val * u.c.val) := by simp only [mul_assoc]
    _ = W := by rw [frame_inv_mul_self]; simp
theorem changeFrameInv_changeFrame (Z) : fc u (cf u Z) = Z := by
  simp only [cf, fc]
  calc _ = (u.c.val * (u.c⁻¹).val) * Z * (u.c.val * (u.c⁻¹).val) := by simp only [mul_assoc]
    _ = Z := by rw [frame_mul_inv_self]; simp
theorem cf_conjTranspose₂ (Z) : cf u Zᴴ = (cf u Z)ᴴ := by
  simp only [cf, Matrix.conjTranspose_mul, frame_inv_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, mul_assoc]
theorem hermitian_fc_conjTranspose₂ (W) : fc u Wᴴ = (fc u W)ᴴ := by
  simp only [fc, Matrix.conjTranspose_mul, frame_inv_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, mul_assoc]
theorem cf_injective₂ {Z Z'} (h : cf u Z = cf u Z') : Z = Z' := by rw [← changeFrameInv_changeFrame u Z, h, changeFrameInv_changeFrame]
theorem cf_infinite_component_eq (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (i) :
    cf u (z.1 i).1.val = (ArithmeticGroupCohomology.reindexGLFour (hh u z).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i)) := by
  rw [infinite_component_eq_conj_hh₂ u z i]; exact changeFrame_changeFrameInv u _
theorem cf_infinite_component_apply (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (i) (a b : UnitaryLift.EvenUnitaryIndex 2) :
    cf u (z.1 i).1.val (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b) = LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i) (UnitaryLift.mat (hh u z) a b) := by
  rw [cf_infinite_component_eq u z i]
  simp [ArithmeticGroupCohomology.reindexGLFour, Matrix.map_apply, UnitaryLift.mat]
theorem isEmpty_realPlace : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem rk_ext {x y : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E} (h : ∀ w, x.2 w = y.2 w) : x = y :=
  have := isEmpty_realPlace (E := E)
  Prod.ext (funext fun w => isEmptyElim w) (funext h)
theorem isInfiniteParabolic_iff (j : ℕ) (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) :
    IsInfiniteParabolic j (hh u z) ↔ ∀ i, Sh (wt4 E j) (cf u (z.1 i).1.val) := by
  constructor
  · intro h i a b l
    have e := cf_infinite_component_apply u z i (ArithmeticGroupCohomology.ix4.symm a) (ArithmeticGroupCohomology.ix4.symm b)
    simp only [Equiv.apply_symm_apply] at e
    rw [e]
    have := h _ _ l
    show (UnitaryLift.mat (hh u z) _ _).1.2 (u.pl i) = 0
    rw [this]; rfl
  · intro h a b l
    refine rk_ext fun w => ?_
    have e := cf_infinite_component_apply u z (u.pl.symm w) a b
    simp only [Equiv.apply_symm_apply] at e
    have h0 := h (u.pl.symm w) (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b) (by simpa [wt4] using l)
    rw [e] at h0
    exact h0
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E)
theorem unitary_iff_cf_unitary₂ {Z : Matrix (Fin 4) (Fin 4) ℂ} : Zᴴ * Z = 1 ↔ (cf u Z) * (cf u Z)ᴴ = 1 := by
  rw [← cf_conjTranspose₂, ← matrixCoefficientMap_mul, mul_eq_one_comm]
  constructor
  · intro h; rw [h, matrixCoefficientMap_one]
  · intro h; exact cf_injective₂ u (h.trans (matrixCoefficientMap_one u).symm)
theorem reindex_apply_ix4 {A : Type} [CommRing A] (g : GL (UnitaryLift.EvenUnitaryIndex 2) A) (a b) :
    (ArithmeticGroupCohomology.reindexGLFour g).val (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b) = g.val a b := by
  simp [ArithmeticGroupCohomology.reindexGLFour]
theorem reindex_eq_submatrix {A : Type} [CommRing A] (g : GL (UnitaryLift.EvenUnitaryIndex 2) A) :
    (ArithmeticGroupCohomology.reindexGLFour g).val = g.val.submatrix ArithmeticGroupCohomology.ix4.symm ArithmeticGroupCohomology.ix4.symm := by
  ext a b
  obtain ⟨a, rfl⟩ := ArithmeticGroupCohomology.ix4.surjective a
  obtain ⟨b, rfl⟩ := ArithmeticGroupCohomology.ix4.surjective b
  simp [reindex_apply_ix4]
theorem cf_eq_submatrix_map₂ (z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (i) :
    cf u (z.1 i).1.val = ((GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i))) (hh u z).1).val.submatrix ArithmeticGroupCohomology.ix4.symm ArithmeticGroupCohomology.ix4.symm := by
  rw [cf_infinite_component_eq, reindex_eq_submatrix]; rfl
theorem fst_mem_K_of_hh_mem_KU₂ {z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h : hh u z ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) : z.1 ∈ u.S.K := by
  rw [u.set.K]
  intro i
  rw [unitary_iff_cf_unitary₂ u, cf_eq_submatrix_map₂ u, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have h1 := (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 (Subgroup.mem_subgroupOf.1 h)).1.2 (u.pl i)
  have h2 : _ * _ = _ := h1
  rw [h2, Matrix.submatrix_one_equiv]
theorem mem_integralGL_of_reindex_mem₂ {v : AdelicSymplecticBasics.Pl E} {X : GL (UnitaryLift.EvenUnitaryIndex 2) (AdelicSymplecticBasics.Fv E v)} (h : ArithmeticGroupCohomology.reindexGLFour X ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 4)) : X ∈ SymplecticTransfer.IntegralGLSubgroup v (UnitaryLift.EvenUnitaryIndex 2) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup] at h ⊢
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := h.1 (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b)
    rwa [reindex_apply_ix4] at this
  · have := h.2 (ArithmeticGroupCohomology.ix4 a) (ArithmeticGroupCohomology.ix4 b)
    rwa [← map_inv, reindex_apply_ix4] at this
theorem hh_mem_KU_of_mem₂ {z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h1 : z.1 ∈ u.S.K) (h2 : z.2 ∈ u.Kf) : hh u z ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) := by
  have := isEmpty_realPlace (E := E)
  refine Subgroup.mem_subgroupOf.2 (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => isEmptyElim w, fun w => ?_⟩, fun v => ?_⟩)
  · have h3 := (u.set.K _).1 h1 (u.pl.symm w)
    rw [unitary_iff_cf_unitary₂ u, cf_eq_submatrix_map₂ u, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] at h3
    simp only [Equiv.apply_symm_apply] at h3
    have := congrArg (fun M => M.submatrix ArithmeticGroupCohomology.ix4 ArithmeticGroupCohomology.ix4) h3
    have h5 : ((hh u z).1.val.map (LocalHarmonicAnalysis.FlathNumberField.eC w)) * ((hh u z).1.val.map (LocalHarmonicAnalysis.FlathNumberField.eC w))ᴴ = 1 := by simpa using this
    exact h5
  · have h3 : u.ef z.2 ∈ ArithmeticGroupCohomology.unitaryProductLevel₃ fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := h2
    have h4 := Subgroup.mem_iInf.1 h3 v
    apply mem_integralGL_of_reindex_mem₂
    convert Subgroup.mem_comap.1 h4 using 1
    refine congrArg ArithmeticGroupCohomology.reindexGLFour (Units.ext ?_)
    show (hh u z).1.val.map _ = (u.ef z.2).1.val.map _
    rw [finite_component_eq_hh]; rfl
theorem star_adelicOneParameterElement (t : ℝ) : star (LocalHarmonicAnalysis.FlathNumberField.eA t : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) = LocalHarmonicAnalysis.FlathNumberField.eA t := by
  show (star (algebraMap ℝ (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (Real.exp t)), star (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = (algebraMap ℝ (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (Real.exp t), 1)
  rw [star_one]
  congr 1
  exact Prod.ext (funext fun w => star_trivial _) (funext fun w => Complex.conj_ofReal _)
def dH (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] {j : ℕ} (hj : j ≤ 2) (t : ℝ) : AdelicUnitaryGroupTwoTwo E :=
  UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t * (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j i)) (by
    ext1 a b
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, (UnitaryWhittaker.unitaryDatumH E 2).hS a b]
    split_ifs with h
    · subst h
      simp only [Pi.star_apply, star_adelicOneParameterElement, mul_one, ← LocalHarmonicAnalysis.FlathNumberField.e_add, wQ_tau_eq_neg₂ hj]
      have : (t * ((UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j a : ℝ) + t * (((-(UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j a : ℤ)) : ℝ)) = 0 := by push_cast; ring
      rw [this]
      simp [LocalHarmonicAnalysis.FlathNumberField.eA]
    · simp)
theorem dH_eq_diagonal {j : ℕ} (hj : j ≤ 2) (t : ℝ) : (dH E hj t).1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t * (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j i) := rfl
theorem eC_eA_eq_exp₂ (w) (t : ℝ) : LocalHarmonicAnalysis.FlathNumberField.eC w (LocalHarmonicAnalysis.FlathNumberField.eA t : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E) = ((Real.exp t : ℝ) : ℂ) := rfl
theorem cf_dH_eq_diagonal_exp₂ {j : ℕ} (hj : j ≤ 2) (t : ℝ) (i) : cf u (((hh u).symm (dH E hj t)).1 i).1.val =
    diagonal fun a => ((Real.exp (t * wt4 E j a) : ℝ) : ℂ) := by
  rw [cf_infinite_component_eq]
  simp only [ContinuousMulEquiv.apply_symm_apply]
  ext a b
  obtain ⟨a, rfl⟩ := ArithmeticGroupCohomology.ix4.surjective a
  obtain ⟨b, rfl⟩ := ArithmeticGroupCohomology.ix4.surjective b
  rw [Matrix.map_apply, reindex_apply_ix4, dH_eq_diagonal]
  by_cases e : a = b
  · subst e
    simp [eC_eA_eq_exp₂, wt4]
  · simp [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ (ArithmeticGroupCohomology.ix4.injective.ne e)]
theorem dH_finite_component_eq_one {j : ℕ} (hj : j ≤ 2) (t : ℝ) : ((hh u).symm (dH E hj t)).2 = 1 := by
  apply u.ef.injective
  rw [map_one]
  refine Subtype.ext (Units.ext ?_)
  rw [finite_component_eq_hh]
  simp only [ContinuousMulEquiv.apply_symm_apply, dH_eq_diagonal]
  ext a b
  by_cases e : a = b
  · subst e
    simp [LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e]
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E) {j : ℕ}
abbrev AA (u : UnitaryTwoTwo E) := u.A.I → Matrix (Fin 4) (Fin 4) ℂ
variable (j) in
def lpS : Submodule ℝ (AA u) where
  carrier := {Z | ∀ i, Sh (wt4 E j) (cf u (Z i))}
  zero_mem' := fun i a b l => by simp [cf]
  add_mem' := fun {Z Z'} h h' i => by
    simp only [Pi.add_apply, matrixCoefficientMap_add]; exact (h i).add (h' i)
  smul_mem' := fun s Z h i => by
    have : (s • Z) i = (s : ℂ) • Z i := by ext; simp
    rw [this, matrixCoefficientMap_smul]; exact (h i).smul _
theorem lp_one : (1 : AA u) ∈ lpS u j := fun i => by
  show Sh _ (cf u 1)
  rw [matrixCoefficientMap_one]; exact Sh.one
theorem lp_mul {Z Z' : AA u} (h : Z ∈ lpS u j) (h' : Z' ∈ lpS u j) : Z * Z' ∈ lpS u j := fun i => by
  show Sh _ (cf u (Z i * Z' i))
  rw [matrixCoefficientMap_mul]; exact (h i).mul (h' i)
theorem lp_pow {Z : AA u} (h : Z ∈ lpS u j) (n : ℕ) : Z ^ n ∈ lpS u j := by
  induction n with
  | zero => simpa using lp_one u
  | succ n ih => rw [pow_succ]; exact lp_mul u ih h
theorem lp_exp {Z : AA u} (h : Z ∈ lpS u j) : NormedSpace.exp Z ∈ lpS u j := by
  have cl : IsClosed (lpS u j : Set (AA u)) := Submodule.closed_of_finiteDimensional _
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z
  exact cl.mem_of_tendsto hs.tendsto_sum_nat (.of_forall fun n => sum_mem fun k _ => Submodule.smul_mem _ _ (lp_pow u h k))
variable (j) in
def Psub : Subgroup u.A.ArchimedeanUnitaryProduct where
  carrier := {x | ∀ i, Sh (wt4 E j) (cf u (x i).1.val)}
  one_mem' := fun i => by
    show Sh _ (cf u 1)
    rw [matrixCoefficientMap_one]; exact Sh.one
  mul_mem' := fun {x y} h h' i => by
    show Sh _ (cf u ((x i).1.val * (y i).1.val))
    rw [matrixCoefficientMap_mul]; exact (h i).mul (h' i)
  inv_mem' := fun {x} h i => by
    let g : GL (Fin 4) ℂ := u.c⁻¹ * (x i).1 * u.c
    have h1 : Sh (wt4 E j) g.val := h i
    have h2 := Sh.inv h1
    have e0 : g⁻¹ = u.c⁻¹ * (x i).1⁻¹ * u.c := by simp only [g, _root_.mul_inv_rev, inv_inv, mul_assoc]
    have e : (g⁻¹).val = cf u ((x⁻¹ i).1.val) := by
      rw [e0]; simp only [Units.val_mul, cf]; rfl
    rwa [e] at h2
theorem r_lp {x : u.A.ArchimedeanUnitaryProduct} (h : x ∈ Psub u j) : u.S.r x ∈ lpS u j := fun i => by
  rw [u.r]; exact h i
theorem ex_mem (Z : u.S.g) (h : Z.1 ∈ lpS u j) (t) : u.S.ex Z t ∈ Psub u j := fun i => by
  have e : ((u.S.ex Z t) i).1.val = u.S.r (u.S.ex Z t) i := (u.r _ _).symm
  rw [e, u.S.r_ex]
  exact lp_exp u (Submodule.smul_mem _ t h) i
def HermitianFormMatrix (i : u.A.I) : Matrix (Fin 4) (Fin 4) ℂ := cf u (u.A.S i)
theorem J_supp (hj : j ≤ 2) (i a b) (h : HermitianFormMatrix u i a b ≠ 0) : wt4 E j a + wt4 E j b = 0 := by
  have h1 : ((((hh u).symm (dH E hj 1)).1 i).1.val) * u.A.S i * (((hh u).symm (dH E hj 1)).1 i).1.valᴴ = u.A.S i :=
    (((hh u).symm (dH E hj 1)).1 i).2
  have h2 := congrArg (cf u) h1
  rw [matrixCoefficientMap_mul, matrixCoefficientMap_mul, cf_conjTranspose₂, cf_dH_eq_diagonal_exp₂ u hj, Matrix.diagonal_conjTranspose] at h2
  have h3 := congrFun (congrFun h2 a) b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, one_mul] at h3
  have h4 : (((Real.exp (wt4 E j a) * Real.exp (wt4 E j b) : ℝ) : ℂ)) = 1 := by
    refine mul_right_cancel₀ h ?_
    rw [one_mul, Complex.ofReal_mul]
    simp only [HermitianFormMatrix]
    linear_combination h3
  have h5 : Real.exp ((wt4 E j a : ℝ) + wt4 E j b) = 1 := by
    rw [Real.exp_add]; exact_mod_cast h4
  have h6 := Real.exp_eq_one_iff _ |>.1 h5
  exact_mod_cast h6
theorem g_iff {Z : AA u} : Z ∈ u.S.g ↔ ∀ i, cf u (Z i) * HermitianFormMatrix u i + HermitianFormMatrix u i * (cf u (Z i))ᴴ = 0 := by
  rw [u.memLieAlgebraIff]
  refine forall_congr' fun i => ?_
  rw [HermitianFormMatrix, ← cf_conjTranspose₂, ← matrixCoefficientMap_mul, ← matrixCoefficientMap_mul, ← matrixCoefficientMap_add]
  constructor
  · intro h; rw [h]; simp [cf]
  · intro h; exact cf_injective₂ u (h.trans (by simp [cf]))
variable (j) in
def grZ (f : ℤ → ℝ) (Z : AA u) : AA u := fun i => fc u (gr (wt4 E j) f (cf u (Z i)))
theorem grZ_mem_lieAlgebra₂ (hj : j ≤ 2) (f) {Z : AA u} (h : Z ∈ u.S.g) : grZ u j f Z ∈ u.S.g :=
  (g_iff u).2 fun i => by
    simp only [grZ, changeFrame_changeFrameInv]
    exact gr_form (J_supp u hj i) ((g_iff u).1 h i) f
variable (j) in
def WeightDiagonalElement₂ : AA u := fun i => fc u (diagonal fun a => (wt4 E j a : ℂ))
theorem AD_g (hj : j ≤ 2) : WeightDiagonalElement₂ u j ∈ u.S.g := (g_iff u).2 fun i => by
  simp only [WeightDiagonalElement₂, changeFrame_changeFrameInv, Matrix.diagonal_conjTranspose]
  ext a b
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : HermitianFormMatrix u i a b = 0
  · simp [h]
  · have := J_supp u hj i a b h
    have e : (wt4 E j a : ℂ) + (wt4 E j b : ℂ) = 0 := by exact_mod_cast this
    simp only [Pi.star_apply, Complex.star_def, map_intCast, Matrix.zero_apply]
    linear_combination (HermitianFormMatrix u i a b) * e
theorem AD_herm (i) : (WeightDiagonalElement₂ u j i)ᴴ = WeightDiagonalElement₂ u j i := by
  simp only [WeightDiagonalElement₂]
  rw [← hermitian_fc_conjTranspose₂, Matrix.diagonal_conjTranspose]
  congr 2
  funext a
  simp
theorem diag_sh (φ : Fin 4 → ℂ) : Sh (wt4 E j) (diagonal φ) := fun a b l =>
  Matrix.diagonal_apply_ne _ (by rintro rfl; exact lt_irrefl _ l)
theorem AD_lp : WeightDiagonalElement₂ u j ∈ lpS u j := fun i => by
  simp only [WeightDiagonalElement₂, changeFrame_changeFrameInv]; exact diag_sh _
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E) {j : ℕ}
theorem ex_AD (A0 : u.S.g) (hA : A0.1 = WeightDiagonalElement₂ u j) (t : ℝ) (i) : u.S.r (u.S.ex A0 t) i = fc u (diagonal fun a => ((Real.exp (t * wt4 E j a) : ℝ) : ℂ)) := by
  letI : NormedAlgebra ℚ (AA u) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hc : Continuous (Pi.evalRingHom (fun _ : u.A.I => Matrix (Fin 4) (Fin 4) ℂ) i) := continuous_apply i
  have e1 := NormedSpace.map_exp (Pi.evalRingHom (fun _ : u.A.I => Matrix (Fin 4) (Fin 4) ℂ) i) hc (t • WeightDiagonalElement₂ u j)
  have e1' : u.S.r (u.S.ex A0 t) i = NormedSpace.exp ((t • WeightDiagonalElement₂ u j) i) := by
    rw [u.S.r_ex, hA]; exact e1
  have e2 : (t • WeightDiagonalElement₂ u j) i = u.c.val * (diagonal fun a => ((t * wt4 E j a : ℝ) : ℂ)) * (u.c.val)⁻¹ := by
    have h0 : (u.c.val)⁻¹ = (u.c⁻¹).val := (Matrix.coe_units_inv u.c).symm
    have d : (diagonal fun a => ((t * wt4 E j a : ℝ) : ℂ)) = (t : ℂ) • diagonal fun a => (wt4 E j a : ℂ) := by
      ext a b
      by_cases h : a = b
      · subst h; simp
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [h0, d]
    show t • fc u _ = _
    simp only [fc, Matrix.mul_smul, Matrix.smul_mul]
    ext a b
    simp
  have e3 : (u.c.val)⁻¹ = (u.c⁻¹).val := (Matrix.coe_units_inv u.c).symm
  rw [e1', e2, Matrix.exp_conj _ _ u.c.isUnit, Matrix.exp_diagonal, e3]
  simp only [fc]
  congr 3
  funext a
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
theorem ex_eq (hj : j ≤ 2) (A0 : u.S.g) (hA : A0.1 = WeightDiagonalElement₂ u j) (t : ℝ) : (u.S.ex A0 t, (1 : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) = (hh u).symm (dH E hj t) := by
  refine Prod.ext (funext fun i => Subtype.ext (Units.ext ?_)) (dH_finite_component_eq_one u hj t).symm
  have e : ((u.S.ex A0 t) i).1.val = u.S.r (u.S.ex A0 t) i := (u.r _ _).symm
  apply cf_injective₂ u
  rw [e, ex_AD u A0 hA, changeFrame_changeFrameInv, cf_dH_eq_diagonal_exp₂]
theorem cf_exp_weightDiagonal (hj : j ≤ 2) (A0 : u.S.g) (hA : A0.1 = WeightDiagonalElement₂ u j) (t : ℝ) (i) : cf u (u.S.r (u.S.ex A0 t) i) =
    diagonal fun a => ((Real.exp (t * wt4 E j a) : ℝ) : ℂ) := by
  rw [ex_AD u A0 hA, changeFrame_changeFrameInv]
theorem exists_iwasawa_decomposition₅ (hI : UnitaryWhittaker.HasIwasawaDecomposition₂ (UnitaryWhittaker.unitaryDatumH E 2)) (x : u.A.ArchimedeanUnitaryProduct) : ∃ p ∈ Psub u j, ∃ k ∈ u.S.K, x = p * k := by
  obtain ⟨b, k, hk, hb, e⟩ := hI.2 (hh u (x, 1))
  have e2 : (x, (1 : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) = (hh u).symm b * (hh u).symm k := by
    rw [← map_mul, ← e]; simp
  refine ⟨((hh u).symm b).1, ?_, ((hh u).symm k).1, fst_mem_K_of_hh_mem_KU₂ u (z := (hh u).symm k) (by simpa using hk), congrArg Prod.fst e2⟩
  refine (isInfiniteParabolic_iff u j _).1 fun a c l => ?_
  simp only [ContinuousMulEquiv.apply_symm_apply]
  rw [hb a c (wt_lt_of_wQ_lt₂ j a c l)]
  rfl
theorem adj_sh {k : u.A.ArchimedeanUnitaryProduct} (hP : k ∈ Psub u j) (hk : k ∈ u.S.K) (i) : Sh (wt4 E j) (cf u (k i).1.val)ᴴ := by
  have hu := (u.set.K k).1 hk i
  have e : (k i).1.valᴴ = (k⁻¹ i).1.val := left_inv_eq_right_inv hu (Units.mul_inv _)
  rw [← cf_conjTranspose₂, e]
  exact (inv_mem hP) i
theorem cen_thm (hj : j ≤ 2) (A0 : u.S.g) (hA : A0.1 = WeightDiagonalElement₂ u j) {k : u.A.ArchimedeanUnitaryProduct} (hP : k ∈ Psub u j) (hk : k ∈ u.S.K) (t : ℝ) :
    k * u.S.ex A0 t = u.S.ex A0 t * k := by
  apply u.S.emb.injective
  rw [map_mul, map_mul]
  funext i
  apply cf_injective₂ u
  simp only [Pi.mul_apply, matrixCoefficientMap_mul, cf_exp_weightDiagonal u hj A0 hA, u.r k]
  exact comm_of (hP i) (adj_sh u hP hk i) fun z => ((Real.exp (t * z) : ℝ) : ℂ)
def fZ (k : ℤ) : ℝ := if k < 0 then 0 else if k = 0 then 1 else 2
theorem fZ_neg (k : ℤ) : fZ (-k) - 1 = -(fZ k - 1) := by
  unfold fZ
  split_ifs <;> first | omega | norm_num
theorem gr_skew {w : Fin 4 → ℤ} {W : Matrix (Fin 4) (Fin 4) ℂ} (h : Wᴴ = W) : (gr w fZ W - W)ᴴ = -(gr w fZ W - W) := by
  ext a b
  have e : star (W b a) = W a b := by
    have := congrFun (congrFun h a) b
    simpa only [Matrix.conjTranspose_apply] using this
  have e2 : fZ (w b - w a) - 1 = -(fZ (w a - w b) - 1) := by
    rw [← fZ_neg]; congr 2; ring
  have e3 : ((fZ (w b - w a) : ℝ) : ℂ) - 1 = -(((fZ (w a - w b) : ℝ) : ℂ) - 1) := by exact_mod_cast e2
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply, gr_apply, star_sub, star_mul', e,
    Complex.star_def, Complex.conj_ofReal]
  linear_combination (W a b) * e3
theorem lie_thm (hj : j ≤ 2) (y) : ∃ Z : u.S.g, Z.1 ∈ lpS u j ∧ InCompactLieAlgebra₂ u.S (Z.1 - noncompactCombination u.S y) := by
  obtain ⟨h1, h2⟩ := (u.lie.herm (noncompactCombination u.S y)).1 ⟨y, rfl⟩
  have hZ := grZ_mem_lieAlgebra₂ u hj fZ h1
  refine ⟨⟨_, hZ⟩, fun i => ?_, (u.lie.skew _).2 ⟨Submodule.sub_mem _ hZ h1, fun i => ?_⟩⟩
  · simp only [grZ, changeFrame_changeFrameInv]
    exact gr_sh (fun k hk => by simp [fZ, hk]) _
  · apply cf_injective₂ u
    rw [cf_conjTranspose₂]
    have e : cf u ((grZ u j fZ (noncompactCombination u.S y) - noncompactCombination u.S y) i) = gr (wt4 E j) fZ (cf u (noncompactCombination u.S y i)) - cf u (noncompactCombination u.S y i) := by
      simp only [Pi.sub_apply, matrixCoefficientMap_sub, grZ, changeFrame_changeFrameInv]
    have cn : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, cf u (-M) = -cf u M := fun M => by simp only [cf, Matrix.mul_neg, Matrix.neg_mul]
    change (cf u ((grZ u j fZ (noncompactCombination u.S y) - noncompactCombination u.S y) i))ᴴ = cf u (-((grZ u j fZ (noncompactCombination u.S y) - noncompactCombination u.S y) i))
    rw [cn, e]
    exact gr_skew (by rw [← cf_conjTranspose₂, h2])
theorem ad_thm (A0 : u.S.g) (hA : A0.1 ∈ lpS u j) {Z : AA u} (hZ : Z ∈ lpS u j) (t : ℝ) :
    u.S.r (u.S.ex A0 (-t)) * Z * u.S.r (u.S.ex A0 t) ∈ lpS u j :=
  lp_mul u (lp_mul u (r_lp u (ex_mem u A0 hA _)) hZ) (r_lp u (ex_mem u A0 hA _))
theorem adjoint_mem_parabolic_lieAlgebra {m : u.A.ArchimedeanUnitaryProduct} (hm : m ∈ Psub u j) {Z : AA u} (hZ : Z ∈ lpS u j) :
    u.S.r m * Z * u.S.r m⁻¹ ∈ lpS u j :=
  lp_mul u (lp_mul u (r_lp u hm) hZ) (r_lp u (inv_mem hm))
theorem commute_weightDiagonal_of_compact {Z : AA u} (hZ : Z ∈ lpS u j) (hK : InCompactLieAlgebra₂ u.S Z) : Z * WeightDiagonalElement₂ u j = WeightDiagonalElement₂ u j * Z := by
  obtain ⟨-, h2⟩ := (u.lie.skew _).1 hK
  funext i
  apply cf_injective₂ u
  simp only [Pi.mul_apply, matrixCoefficientMap_mul, WeightDiagonalElement₂, changeFrame_changeFrameInv]
  have h3 : (cf u (Z i))ᴴ = -cf u (Z i) := by
    rw [← cf_conjTranspose₂, h2]; simp [cf]
  have h4 : Sh (wt4 E j) (cf u (Z i))ᴴ := by
    rw [h3]
    simpa using (hZ i).smul (-1)
  exact comm_of (hZ i) h4 fun z => (z : ℂ)
def par (hI : UnitaryWhittaker.HasIwasawaDecomposition₂ (UnitaryWhittaker.unitaryDatumH E 2)) (hj : j ≤ 2) : ParabolicData u.S where
  P := Psub u j
  a := ((u.lie.herm (WeightDiagonalElement₂ u j)).2 ⟨AD_g u hj, fun i => AD_herm u i⟩).choose
  A0 := ⟨WeightDiagonalElement₂ u j, AD_g u hj⟩
  hA := ((u.lie.herm (WeightDiagonalElement₂ u j)).2 ⟨AD_g u hj, fun i => AD_herm u i⟩).choose_spec.symm
  mem := ex_mem u ⟨WeightDiagonalElement₂ u j, AD_g u hj⟩ (AD_lp u)
  iw := exists_iwasawa_decomposition₅ u hI
  cen := fun k hP hk t => cen_thm u hj ⟨WeightDiagonalElement₂ u j, AD_g u hj⟩ rfl hP hk t
  lp := lpS u j
  lp_ex := ex_mem u
  lie := lie_thm u hj
  ad := fun Z hZ t => ad_thm u ⟨WeightDiagonalElement₂ u j, AD_g u hj⟩ (AD_lp u) hZ t
  kc := fun Z hZ hK => commute_weightDiagonal_of_compact u hZ hK
  adK := fun m hm _ Z hZ => adjoint_mem_parabolic_lieAlgebra u hm hZ
theorem trace_cf₂ (Y : Matrix (Fin 4) (Fin 4) ℂ) : (cf u Y).trace = Y.trace := by
  rw [cf, Matrix.trace_mul_comm, ← mul_assoc, frame_mul_inv_self, one_mul]
theorem parabolic_contraction (hI : UnitaryWhittaker.HasIwasawaDecomposition₂ (UnitaryWhittaker.unitaryDatumH E 2)) (hj : j ≤ 2) : (par u (j := j) hI hj).IsContracting := by
  intro t ht y y' Z hZ h1 h2
  obtain ⟨c, c0, hn⟩ := u.lie.nrm
  rw [hn y, hn y']
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c0.le
  have hY := ((u.lie.herm (noncompactCombination u.S y)).1 ⟨y, rfl⟩).2 i
  have hY' := ((u.lie.herm (noncompactCombination u.S y')).1 ⟨y', rfl⟩).2 i
  have s1 := ((u.lie.skew _).1 h1).2 i
  have s2 := ((u.lie.skew _).1 h2).2 i
  have tr : ∀ Y : Matrix (Fin 4) (Fin 4) ℂ, (Yᴴ * Y).trace.re = ((cf u Y)ᴴ * cf u Y).trace.re := fun Y => by
    rw [← cf_conjTranspose₂, ← matrixCoefficientMap_mul, trace_cf₂]
  rw [tr (noncompactCombination u.S y' i), tr (noncompactCombination u.S y i)]
  have cn : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, cf u (-M) = -cf u M := fun M => by simp [cf]
  have e0 : cf u ((u.S.r (u.S.ex (par u (j := j) hI hj).A0 (-t)) * Z.1 * u.S.r (u.S.ex (par u (j := j) hI hj).A0 t)) i) =
      gr (wt4 E j) (fun k => Real.exp (-(t * k))) (cf u (Z.1 i)) := by
    simp only [Pi.mul_apply, matrixCoefficientMap_mul, cf_exp_weightDiagonal u hj (par u (j := j) hI hj).A0 rfl, neg_mul]
    exact gr_diag t _
  refine trace_hermitian_part_contraction ht (hZ i) ?_ ?_ ?_ ?_
  · rw [← cf_conjTranspose₂, hY]
  · rw [← cf_conjTranspose₂, hY']
  · have := congrArg (cf u) s1
    rw [cf_conjTranspose₂] at this
    simpa only [Pi.sub_apply, matrixCoefficientMap_sub, cn, Pi.neg_apply] using this
  · have := congrArg (cf u) s2
    rw [cf_conjTranspose₂] at this
    simp only [Pi.sub_apply, matrixCoefficientMap_sub, cn] at this
    rw [e0] at this
    exact this
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E)
theorem hh_mem_of_mem_latticeImage {γ : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h : γ ∈ latticeImage u.g) : hh u γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) := by
  obtain ⟨x, hx, rfl⟩ := h
  have : hh u (u.g.e x) = u.eH x := by simp [hh]
  show hh u (u.g.e x) ∈ _
  rw [this]
  exact (u.lat x).1 hx
theorem hh_symm_mem_latticeImage {γ : AdelicUnitaryGroupTwoTwo E} (h : γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) : (hh u).symm γ ∈ latticeImage u.g := by
  refine ⟨u.eH.symm γ, (u.lat _).2 (by simpa using h), ?_⟩
  simp [hh]
  rfl
theorem compactComponent_mem_and_mul_inv_mem (p : ParabolicData u.S) (x : u.A.ArchimedeanUnitaryProduct) : p.kk x ∈ u.S.K ∧ x * (p.kk x)⁻¹ ∈ p.P := by
  have h := (p.iw x).choose_spec
  have h2 := h.2.choose_spec
  refine ⟨h2.1, ?_⟩
  have e : x * (p.kk x)⁻¹ = (p.iw x).choose := by
    show x * (h.2.choose)⁻¹ = _
    nth_rw 1 [h2.2]
    simp
  rw [e]; exact h.1
variable (hI : UnitaryWhittaker.HasIwasawaDecomposition₂ (UnitaryWhittaker.unitaryDatumH E 2)) {b : Fin 2 → AdelicUnitaryGroupTwoTwo E → ℝ}
theorem hh_flow {j : ℕ} (hj : j ≤ 2) (x t) : let k := (par u hI hj).kk x.1
    let z : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 := (x.1 * k⁻¹, x.2)
    hh u x = hh u z * hh u (k, 1) ∧ hh u ((par u hI hj).flow t x) = hh u z * dH E hj t * hh u (k, 1) := by
  intro k z
  have e1 : x = z * (k, 1) := Prod.ext (by simp [z]) (by simp [z])
  have e2 : (par u hI hj).flow t x = z * (u.S.ex (par u hI hj).A0 t, 1) * (k, 1) := Prod.ext rfl (by simp [z, ParabolicData.flow])
  refine ⟨by rw [← placeComponentHom_mul, ← e1], ?_⟩
  rw [e2, placeComponentHom_mul, placeComponentHom_mul, ex_eq u hj _ rfl t]
  simp
theorem z_inf {j : ℕ} (hj : j ≤ 2) (x : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) :
    IsInfiniteParabolic j (hh u (x.1 * ((par u hI hj).kk x.1)⁻¹, x.2)) :=
  (isInfiniteParabolic_iff u j _).2 (compactComponent_mem_and_mul_inv_mem u (par u hI hj) x.1).2
theorem hh_compactComponent_mem_KU {j : ℕ} (hj : j ≤ 2) (x : u.A.ArchimedeanUnitaryProduct) : hh u ((par u hI hj).kk x, 1) ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) :=
  hh_mem_KU_of_mem₂ u (compactComponent_mem_and_mul_inv_mem u _ x).1 (one_mem _)
theorem continuous_one_add_log_height₂ (hH : UnitaryWhittaker.StHt E (UnitaryLift.EvenUnitaryIndex 2)) : Continuous fun z : AdelicUnitaryGroupTwoTwo E => 1 + Real.log (UnitaryWhittaker.ht z.1) + Real.log (UnitaryWhittaker.ht z.1⁻¹) := by
  have hc := hH.2.2.1
  have a : Continuous fun z : AdelicUnitaryGroupTwoTwo E => z.1 := continuous_subtype_val
  have h1 : Continuous fun z : AdelicUnitaryGroupTwoTwo E => UnitaryWhittaker.ht z.1 := hc.comp a
  have h2 : Continuous fun z : AdelicUnitaryGroupTwoTwo E => UnitaryWhittaker.ht z.1⁻¹ := hc.comp a.inv
  exact (continuous_const.add (h1.log fun z => (zero_lt_one.trans_le (hH.1 _)).ne')).add (h2.log fun z => (zero_lt_one.trans_le (hH.1 _)).ne')
def cusps (hH : UnitaryWhittaker.StHt E (UnitaryLift.EvenUnitaryIndex 2)) (hb : StandardHeights (E := E) b) : Cusps u.S (latticeImage u.g) u.Kf 2 where
  par j := par u hI (j := j.val + 1) (by omega)
  b j x := b j (hh u x)
  ctr j := parabolic_contraction u hI _
  inv j γ hγ hP x := by
    rw [placeComponentHom_mul]
    exact hb.inv j _ (hh_mem_of_mem_latticeImage u hγ) ((isInfiniteParabolic_iff u _ γ).2 hP) _
  uniq j γ hγ x h1 h2 := by
    rw [placeComponentHom_mul] at h2
    exact (isInfiniteParabolic_iff u _ γ).1 (hb.uniq j _ (hh_mem_of_mem_latticeImage u hγ) _ h1 h2)
  right j k hk v hv x := by
    have e : ((x.1 * k, x.2 * v) : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) = x * (k, v) := rfl
    rw [e, placeComponentHom_mul]
    exact hb.right j _ (hh_mem_KU_of_mem₂ u hk hv) _
  meas j y := by
    have hc : Continuous fun x : u.A.ArchimedeanUnitaryProduct => hh u (x, y) := (hh u).continuous.comp (continuous_id.prodMk continuous_const)
    exact (UpperSemicontinuous.measurable (hb.usc j)).comp hc.measurable
  lip Q hQ := by
    obtain ⟨C0, hC⟩ := hb.lip
    obtain ⟨B, hB⟩ := (hQ.image (hh u).continuous).exists_bound_of_continuousOn (continuous_one_add_log_height₂ hH).continuousOn
    refine ⟨|C0| * B, fun j x q hq => ?_⟩
    rw [placeComponentHom_mul]
    refine (hC j _ _).trans ?_
    have h1 := hB _ ⟨q, hq, rfl⟩
    have h2 := le_abs_self C0
    have h3 := Real.norm_eq_abs _ ▸ h1
    calc _ ≤ |C0| * |1 + Real.log (UnitaryWhittaker.ht (hh u q).1) + Real.log (UnitaryWhittaker.ht (hh u q).1⁻¹)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  up j x t ht := by
    obtain ⟨e1, e2⟩ := hh_flow u hI (j := j.val + 1) (by omega) x t
    show b j _ + t ≤ b j _
    rw [e1, e2, hb.right j _ (hh_compactComponent_mem_KU u hI _ _), hb.right j _ (hh_compactComponent_mem_KU u hI _ _)]
    exact hb.up j _ _ t (z_inf u hI _ x) rfl ht
  cmp j j' hne γ hγ x t ht h1 h2 := by
    obtain ⟨e1, e2⟩ := hh_flow u hI (j := j.val + 1) (by omega) x t
    have h1' := h1
    have h2' := h2
    change 0 < b j (hh u x) at h1'
    change 0 < b j' (hh u (γ * x)) at h2'
    rw [e1, hb.right j _ (hh_compactComponent_mem_KU u hI _ _)] at h1'
    rw [placeComponentHom_mul u γ x, e1, ← mul_assoc, hb.right j' _ (hh_compactComponent_mem_KU u hI _ _)] at h2'
    show b j' (hh u (γ * x)) ≤ b j' (hh u (γ * _))
    rw [placeComponentHom_mul u γ x, placeComponentHom_mul u γ, e2, e1, ← mul_assoc, hb.right j' _ (hh_compactComponent_mem_KU u hI _ _), ← mul_assoc (hh u γ) (_ * _),
      hb.right j' _ (hh_compactComponent_mem_KU u hI _ _)]
    exact hb.cmp j j' hne _ (hh_mem_of_mem_latticeImage u hγ) _ (dH E (j := j.val + 1) (by omega) t) t (z_inf u hI (j := j.val + 1) (by omega) x) rfl ht h1' h2'
  cpt T := by
    obtain ⟨Q, hQ, h⟩ := hb.cpt T
    refine ⟨(hh u).symm '' Q, hQ.image (hh u).symm.continuous, fun x hx => ?_⟩
    obtain ⟨γ, hγ, y, hy, e⟩ := h (hh u x) fun j γ hγ => by
      have := hx j _ (hh_symm_mem_latticeImage u hγ)
      rwa [placeComponentHom_mul, ContinuousMulEquiv.apply_symm_apply] at this
    refine ⟨_, hh_symm_mem_latticeImage u hγ, _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← map_mul, ← e]
    simp
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
section sc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem sc_of {w : Pl E} {L : ArithmeticGroupCohomology.Level ℂ (UUa E)} {j : GLv (Fin 4) w →* UUa E}
    (hj : ∀ (z : GLv (Fin 4) w) (c : Fin 4), (∃ b, c < b) →
      ∃ (x : GLv (Fin 4) w) (h : j x ∈ L.K), z⁻¹ * x * z ∈ MaximalUnipotentRadical w c ∧ L.χ ⟨j x, h⟩ ≠ 1)
    (ρ : Rp (GLv (Fin 4) w)) (hg : ρ.Good) (y : ρ.Y) (y0 : y ≠ 0)
    (hy : ∀ x (h : j x ∈ L.K), ρ.π x y = (L.χ ⟨j x, h⟩ : ℂ) • y) : AutomorphicRepresentationsGL.SC ρ := by
  refine ⟨by norm_num, hg, fun c hc y' => ?_⟩
  set V := Submodule.span ℂ {x | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a => if a ≤ c then 1 else 0) (Fv E w), ∃ y', x = ρ.π u y' - y'} with hV
  have key : ∀ g, ρ.π g y ∈ V := fun g => by
    obtain ⟨x, h, hx, hne⟩ := hj g⁻¹ c hc
    rw [inv_inv] at hx
    have e : ρ.π (g * x * g⁻¹) (ρ.π g y) - ρ.π g y = ((L.χ ⟨j x, h⟩ : ℂ) - 1) • ρ.π g y := by
      have c1 : ρ.π g⁻¹ (ρ.π g y) = y := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [map_mul, map_mul]
      simp only [Module.End.mul_apply]
      rw [c1, hy x h, map_smul, sub_smul, one_smul]
    have m : ρ.π (g * x * g⁻¹) (ρ.π g y) - ρ.π g y ∈ V := Submodule.subset_span ⟨_, hx, _, rfl⟩
    rw [e] at m
    have ne : (L.χ ⟨j x, h⟩ : ℂ) - 1 ≠ 0 := fun e0 => hne (Units.ext (by simpa [sub_eq_zero] using e0))
    exact (V.smul_mem_iff ne).1 m
  have top : Submodule.span ℂ (Set.range fun g => ρ.π g y) = ⊤ := by
    rcases hg.2.2 (Submodule.span ℂ (Set.range fun g => ρ.π g y)) (fun h ξ hξ => by
      induction hξ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        refine Submodule.subset_span ⟨h * g, ?_⟩
        simp [map_mul]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ _ hb) with e | e
    · exfalso
      have : ρ.π 1 y ∈ Submodule.span ℂ (Set.range fun g => ρ.π g y) := Submodule.subset_span ⟨1, rfl⟩
      rw [e] at this
      simp at this
      exact y0 this
    · exact e
  have le : Submodule.span ℂ (Set.range fun g => ρ.π g y) ≤ V := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact key g)
  rw [top] at le
  exact le (Submodule.mem_top)
end sc
section top
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem continuous_reindex₂ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (ArithmeticGroupCohomology.reindexGLFour : GL (UnitaryLift.EvenUnitaryIndex 2) A → GL (Fin 4) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_matrix fun i j => (Units.continuous_val.matrix_elem _ _)
  · exact continuous_matrix fun i j => (Units.continuous_coe_inv.matrix_elem _ _)
theorem continuous_reindex_symm {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous ((ArithmeticGroupCohomology.reindexGLFour : GL (UnitaryLift.EvenUnitaryIndex 2) A ≃* GL (Fin 4) A).symm) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_matrix fun i j => (Units.continuous_val.matrix_elem _ _)
  · exact continuous_matrix fun i j => (Units.continuous_coe_inv.matrix_elem _ _)
def rU : UUa E →* GL (Fin 4) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ArithmeticGroupCohomology.reindexGLFour.toMonoidHom.comp (Subgroup.subtype _)
theorem localComponent_unitaryMatrix (w : Pl E) (x : UUa E) : AutomorphicRepresentationsGL.Loc.cp w (rU x) = unitaryComponent w x := Units.ext (Matrix.ext fun _ _ => rfl)
theorem isClosedEmbedding_rU : Topology.IsClosedEmbedding (rU (E := E)) := by
  have c : IsClosed ((UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Subgroup _) : Set (GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by
    have : ((UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Subgroup _) : Set (GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) =
        {g | g.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * g.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} := rfl
    rw [this]
    exact isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_val.matrix_conjTranspose)
      continuous_const
  let H : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ≃ₜ GL (Fin 4) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨ArithmeticGroupCohomology.reindexGLFour.toEquiv, continuous_reindex₂, continuous_reindex_symm⟩
  exact H.isClosedEmbedding.comp c.isClosedEmbedding_subtypeVal
theorem cmp_cont (w : Pl E) : Continuous (unitaryComponent (E := E) w) := by
  have : (unitaryComponent (E := E) w : UUa E → _) = AutomorphicRepresentationsGL.Loc.cp w ∘ rU := funext fun x => (localComponent_unitaryMatrix w x).symm
  rw [this]
  exact (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w).comp isClosedEmbedding_rU.continuous
variable {J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))}
theorem mem_prod {x : UUa E} : x ∈ unitaryProductLevel₃ J ↔ ∀ w, unitaryComponent w x ∈ J w := Subgroup.mem_iInf
theorem prod_sub (hJ : IsLev J) : (unitaryProductLevel₃ J : Set (UUa E)) ⊆ rU ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin 4) : Set _) := fun x hx =>
  AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => by rw [localComponent_unitaryMatrix]; exact (hJ.1 w).2 (mem_prod.1 hx w)
theorem prod_closed (hJ : IsLev J) : IsClosed (unitaryProductLevel₃ J : Set (UUa E)) := by
  have : (unitaryProductLevel₃ J : Set (UUa E)) = ⋂ w, unitaryComponent w ⁻¹' (J w : Set _) := by
    ext x; simp [mem_prod]
  rw [this]
  exact isClosed_iInter fun w => (Subgroup.isClosed_of_isOpen _ (hJ.1 w).1).preimage (cmp_cont w)
theorem prod_cpt (hJ : IsLev J) : IsCompact (unitaryProductLevel₃ J : Set (UUa E)) :=
  (isClosedEmbedding_rU.isCompact_preimage AutomorphicRepresentationsGL.Loc.Kf_compact).of_isClosed_subset (prod_closed hJ) (prod_sub hJ)
theorem prod_open (hJ : IsLev J) : IsOpen (unitaryProductLevel₃ J : Set (UUa E)) := by
  have : (unitaryProductLevel₃ J : Set (UUa E)) = rU ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin 4) : Set _) ∩ ⋂ w ∈ hJ.2.toFinset, unitaryComponent w ⁻¹' (J w : Set _) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, SetLike.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨prod_sub hJ h, fun w _ => mem_prod.1 h w⟩, fun h => mem_prod.2 fun w => ?_⟩
    by_cases e : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)
    · rw [e, ← localComponent_unitaryMatrix]
      exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 h.1 w
    · exact h.2 w e
  rw [this]
  exact (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage isClosedEmbedding_rU.continuous).inter
    (isOpen_biInter_finset fun w _ => (hJ.1 w).1.preimage (cmp_cont w))
end top
section lev
theorem openLev_of {Gf 𝒢 : Type} [Group Gf] [TopologicalSpace Gf] [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
    (e : Gf ≃ₜ* 𝒢) (L : ArithmeticGroupCohomology.Level ℂ 𝒢) (hc : IsCompact (L.K : Set 𝒢)) (D : Subgroup 𝒢) (ho : IsOpen (D : Set 𝒢))
    (hcD : IsCompact (D : Set 𝒢)) (hDK : D ≤ L.K) (hχ : ∀ x : L.K, x.1 ∈ D → L.χ x = 1) :
    OpenLev (pullLev e.toMulEquiv.toMonoidHom L) := by
  have : CompactSpace L.K := isCompact_iff_compactSpace.1 hc
  have fin : Finite (L.K ⧸ D.subgroupOf L.K) :=
    Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
  refine ⟨fun u => ?_, D.comap e.toMulEquiv.toMonoidHom, ho.preimage e.continuous,
    e.toHomeomorph.isCompact_preimage.2 hcD, fun x hx => hDK hx, fun u hu => hχ _ hu⟩
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := D.subgroupOf L.K)
    Subgroup.index_ne_zero_of_finite (e.toMulEquiv.toMonoidHom.subgroupComap L.K u)
  have h1 := hχ _ (Subgroup.mem_subgroupOf.1 hn)
  rw [map_pow] at h1
  have h2 : ((L.χ (e.toMulEquiv.toMonoidHom.subgroupComap L.K u) : ℂˣ) : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1]; rfl
  exact Complex.norm_eq_one_of_pow_eq_one h2 n0.ne'
end lev
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
