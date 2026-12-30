import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.NewformsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LocalFactors.GodementJacquetConstants
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.CharacterCombinations

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Newforms2.NewformLocalConstants
open GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.WhittakerRays
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem corner_eq {A : Type} [CommRing A] (g : GL (Fin m) A) : (corner (n := m + 1) g) = up m.le_succ g := by
  have e : pad (m + 1) g.val = (up m.le_succ g).val := Matrix.ext fun a b => (((reductionTheory_matrix_holds A _).up m _ g).2.2.2.2 a b).symm
  have u : IsUnit (pad (m + 1) g.val) := e ▸ Units.isUnit _
  exact (dite_eq_left u).trans (Units.ext e)

theorem ser (β : Multiset ℂ) : ClassicalForms.IsInverseEulerSeries (ClassicalNewforms.Classes.hs β) β := by
  induction β using Multiset.induction_on with
  | empty =>
    ext (_ | j) <;> simp [ClassicalNewforms.Classes.hs_zero, ClassicalNewforms.Classes.hs_nil, PowerSeries.coeff_one]
  | cons a β ih =>
    unfold ClassicalForms.IsInverseEulerSeries at *
    rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]
    refine Eq.trans (congrArg (· * _) ?_) ih
    ext (_ | j)
    · simp [ClassicalNewforms.Classes.hs_zero]
    · rw [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
      simp [ClassicalNewforms.Classes.hs_cons, mul_comm]

theorem complete_eq (β : Multiset ℂ) (t : ℤ) : complete β t = SphericalZetaIntegral.hZ β t := by
  have a := ser β
  have b := s_ClassicalHecke_completeHomogeneousGeneratingSeries β
  unfold ClassicalForms.IsInverseEulerSeries at a b
  have e := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one a) (a.trans b.symm)
  unfold complete
  split_ifs with h
  · have := congrArg (PowerSeries.coeff t.toNat) e
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Int.toNat_of_nonneg h] at this
    exact this
  · exact (ite_eq_right h).symm

theorem schur_eq (β : Multiset ℂ) (l : Fin n → ℤ) : schur β l = Newforms.schur β l := by
  simp only [schur, Newforms.schur, complete_eq]

theorem haar_eq [AdeleTopologyProperties K] : haar K = muA K := by
  obtain ⟨a, b, -⟩ := adelicAnalysis_measure_holds K
  obtain ⟨c, d⟩ : (haar K).IsAddHaarMeasure ∧ haar K (D0 K) = 1 :=
    Classical.epsilon_spec (p := fun μ : Measure (Ad K) => μ.IsAddHaarMeasure ∧ μ (domain K) = 1) ⟨_, a, b⟩
  have e := Measure.isAddLeftInvariant_eq_smul (haar K) (muA K)
  rw [e, Measure.smul_apply, b] at d
  rw [e, show Measure.addHaarScalarFactor (haar K) (muA K) = 1 by simpa [ENNReal.smul_def] using d, one_smul]

theorem whittaker_eq [AdeleTopologyProperties K] (c : K) (φ : G K n → ℂ) : whittaker c φ = co c 0 φ := by
  have this (j) : alongColumns c φ j = coF c φ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext g
      rw [alongColumns, ih, alongColumn, haar_eq]
      rfl
  exact this _

theorem infinitePart_eq (g : G K n) : infinitePart g = jE (glInfiniteComponent g) := by
  refine Units.ext ?_
  show (1 : Matrix (Fin n) (Fin n) (Ad K)) + (g.val - 1).map _ = (1 : Matrix (Fin n) (Fin n) (Ad K)) + (pinf.mapMatrix g.val - 1).map _
  rw [← map_one (pinf (k := K)).mapMatrix, ← map_sub]
  congr 1
  ext a b : 2
  exact Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_apply _).symm rfl

theorem infinitePart_one (g : G K n) : infinitePart g = 1 ↔ glInfiniteComponent g = 1 := by
  rw [infinitePart_eq]
  exact ⟨fun h => by rw [← ((adelicAnalysis_aux_three_holds K n).jE (glInfiniteComponent g)).1, h, map_one], fun h => by rw [h, map_one]⟩

theorem trivialAt_iff (v : Pl K) (y : G K n) : TrivialAt v y ↔ gv v y = 1 := by
  rw [Units.ext_iff, ← sub_eq_zero]
  show _ ↔ (pv v).mapMatrix y.val - 1 = 0
  rw [← map_one (pv v).mapMatrix, ← map_sub, ← Matrix.ext_iff]
  rfl

theorem fst_eq_one_iff_archPart_eq_one (x : Ad K) : x.1 = 1 ↔ pinf x = 1 := (map_eq_one_iff _ (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective).symm

theorem dif_iff (D : (Ad K)ˣ) : InverseDifferent D ↔ IsDif D := by
  refine ⟨fun ⟨a, b⟩ => ?_, fun h => ⟨(fst_eq_one_iff_archPart_eq_one _).2 h.1, fun v => (Factor.radius_eq h v).symm⟩⟩
  obtain ⟨E, hE⟩ := adelic_analysis_aux_one K
  have B := adelic_analysis_basis_statement K
  have e (v) : ‖pv v D.val‖ = ‖pv v E.val‖ := (b v).trans (Factor.radius_eq hE v)
  refine ⟨(fst_eq_one_iff_archPart_eq_one _).1 a, fun v => ?_, fun v y => ?_⟩
  · have := hE.2.1 v
    rw [map_units_inv, norm_inv] at this ⊢
    rwa [e]
  · have d : pv v E.val ≠ 0 := (E.isUnit.map (pv v)).ne_zero
    have := hE.2.2 v (pv v D.val / pv v E.val * y)
    rw [norm_mul, norm_div, e, div_self (norm_ne_zero_iff.2 d), one_mul] at this
    rw [← this]
    simp only [Proofs₂.UnramifiedAdditiveCharacterProof.mul_ev B, ← mul_assoc, mul_div_cancel₀ _ d]

theorem finite_eq (φ : G K n → ℂ) : finiteTranslates φ = Newforms.gen φ :=
  congrArg (Submodule.span ℂ) (Set.ext fun _ => ⟨fun ⟨y, e⟩ => ⟨y.1, (infinitePart_one _).1 y.2, e.symm⟩, fun ⟨y, a, e⟩ => ⟨⟨y, (infinitePart_one _).2 a⟩, e.symm⟩⟩)

theorem raising_eq (v : Pl K) (ϖ γ) (φ : G K (m + 1) → ℂ) : raising v ϖ γ φ = Newforms.raising v ϖ γ φ := by
  have this (i) : raise (n := m + 1) v ϖ i = EigenvectorFromZeros.ep v ϖ i := by
    funext φ g
    unfold raise EigenvectorFromZeros.ep
    congr 2
    funext h
    exact congrArg (fun x => φ (g * x)) (corner_eq h)
  unfold raising
  simp only [this]
  rfl

theorem hecke_eq (v : Pl K) (ϖ i) (φ : G K (m + 1) → ℂ) : heckeAtLevel v ϖ i φ = IwahoriForms.IwahoriHeckeOperator₇ v ϖ i φ := by
  funext g
  refine finsum_congr fun c => finsum_congr fun h => finsum_congr fun _ => ?_
  exact congrArg (fun x => φ (g * finitePlaceEmbedding v (_ * x))) (corner_eq _)

theorem shifted_one (D : (Ad K)ˣ) : (shifted D 1 : G K (m + 1)) = dg fun i => D ^ (m - i.val) := by
  unfold shifted
  simp only [Pi.one_apply, mul_one]
  rfl

theorem ginf_longest_mul_inverseTranspose (g : G K n) : glInfiniteComponent (longest n * inverseTranspose g) = ConverseTheoremPreliminaries.wl n * transposeInverse₃ (glInfiniteComponent g) := by
  rw [map_mul]
  congr 1
  refine Units.ext (Matrix.ext fun a b => ?_)
  show pinf ((1 : Matrix (Fin n) (Fin n) (Ad K)) _ _) = (1 : Matrix (Fin n) (Fin n) (EE K)) _ _
  simp only [one_apply]
  split_ifs <;> simp

theorem equation_iff [AdeleTopologyProperties K] (π : CuspidalRep K) {φ h} (cl : ∀ ψ, ψ ∈ π.forms ↔ InCuspidalClass ⟨π.n, π.pos, φ, h⟩ ψ) (v β a w) :
    Equation π v β a w ↔ Newforms.Equation v ⟨π.n, π.pos, φ, h⟩ β a w := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  refine and_congr_right' (and_congr_right' ⟨fun k μ _ E hE => ?_, fun k μ _ => ?_⟩)
  · obtain ⟨c, c0, k⟩ := k μ
    rw [Factor.radius_eq hE] at k
    exact ⟨c, c0, fun ψ x => k ψ ((cl ψ).2 x)⟩
  · obtain ⟨c, c0, k⟩ := k μ D hD
    rw [Factor.radius_eq hD]
    exact ⟨c, c0, fun ψ x => k ψ ((cl ψ).1 x)⟩

end GeneralLinearForms.MainStatements₂.Newforms2.NewformLocalConstants
