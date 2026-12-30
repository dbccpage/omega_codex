import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.InverseOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.DoubleCoset
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part05
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.DeterminantMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCosetRepresentatives₅
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.HeckeDoubleCosetInverse
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (in_mul norm_det_of_mem_maximalCompact₈ In)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem rep {Γ : Type} [Group Γ] (K : Subgroup Γ) (t : Γ) {y : Γ ⧸ K} (hy : y ∈ MulAction.orbit K (t : Γ ⧸ K)) : ∃ κ ∈ K, ∃ κ' ∈ K, y.out = κ * t * κ' := by
  obtain ⟨κ, rfl⟩ := hy
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul K ((κ : Γ) * t)
  exact ⟨κ, κ.2, x, x.2, hx⟩

theorem fsum {Γ : Type} [Group Γ] [DecidableEq Γ] (K : Subgroup Γ) (t : Γ) (hf : (MulAction.orbit K (t : Γ ⧸ K)).Finite) (z : Γ) (f : Γ → ℂ) :
    ∑ᶠ y ∈ MulAction.orbit K (t : Γ ⧸ K), f (z * y.out) = ∑ x ∈ hf.toFinset.image (fun y : Γ ⧸ K => z * y.out), f x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_image]
  intro a _ b _ h
  have := mul_left_cancel h
  rw [← Quotient.out_eq a, ← Quotient.out_eq b, this]

variable {u : Pl k}

theorem norm_w (hb : St_bas) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) : ‖ϖ.val‖ = (q u)⁻¹ := by
  have h := (((hb k).nrm u ϖ.val).2.1 1).1 hϖ
  rw [h, _root_.zpow_neg, zpow_one]

theorem q_one (hq : NumberFieldPlaces.St_q1) : (1 : ℝ) ≤ q u := one_le_two.trans ((hq k).1 u)

theorem in_val_dia_uniformizer (hb : St_bas) (hq : NumberFieldPlaces.St_q1) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) (i : ℕ) : In (blockScalarDiagonal i ϖ : GL (Fin m) (u.adicCompletion k)).val := fun a b => by
  show ‖(diagonal fun a : Fin m => if a.val < i then ϖ.val else 1) a b‖ ≤ 1
  rw [Matrix.diagonal_apply]
  have : ‖ϖ.val‖ ≤ 1 := by rw [norm_w hb hϖ]; exact inv_le_one_of_one_le₀ (q_one hq)
  split_ifs <;> simp [this]

theorem det_n (hb : St_bas) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {i : ℕ} (hi : i ≤ m) : ‖(blockScalarDiagonal i ϖ : GL (Fin m) (u.adicCompletion k)).val.det‖ = (q u ^ i)⁻¹ := by
  have := congrArg Units.val (GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ (n := m) hi ϖ)
  rw [show (GeneralLinearGroup.det (blockScalarDiagonal i ϖ : GL (Fin m) (u.adicCompletion k))).val = (blockScalarDiagonal i ϖ : GL (Fin m) (u.adicCompletion k)).val.det from rfl] at this
  rw [this, Units.val_pow_eq_pow_val, norm_pow, norm_w hb hϖ, inv_pow]

theorem integral_of_mem_maximalCompact₂ (hc : St_cmp) {x : GL (Fin m) (u.adicCompletion k)} (hx : x ∈ KO u m) : In x.val ∧ In x⁻¹.val :=
  ⟨fun a b => (((hc k m).ko u x).1 hx a b).1, fun a b => (((hc k m).ko u x).1 hx a b).2⟩

theorem main : AdelicBasicFactsHold → SymmetricFunctions.St_cos → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → HeckeSumsFiniteRepresentatives := by
  intro kit cos hcm k _ _ m u ϖ i hϖ hi
  have hb := kit.bas
  have hq := kit.q1
  have hc := kit.cmp
  have f1 := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin cos k u m i ϖ hϖ hi
  have f2 := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin cos k u m (m - i) ϖ hϖ (Nat.sub_le _ _)
  obtain ⟨-, -, ce, -⟩ := exists_maximalCompact_doubleCoset_inv u ϖ i hi
  have q0 : q u ≠ 0 := (zero_lt_one.trans_le (q_one hq)).ne'
  refine ⟨f2.toFinset.image (fun y => blockScalarDiagonal m ϖ⁻¹ * y.out), f1.toFinset.image (fun y => 1 * y.out), fun x hx => ?_, fun x hx => ?_, fun F hK => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨κ, hκ, κ', hκ', e⟩ := rep _ _ (f2.mem_toFinset.1 hy)
    have e2 : (blockScalarDiagonal m ϖ⁻¹ * y.out)⁻¹ = κ'⁻¹ * ((blockScalarDiagonal (m - i) ϖ)⁻¹ * (blockScalarDiagonal m ϖ⁻¹)⁻¹) * κ⁻¹ := by
      rw [e, ← mul_assoc, ← mul_assoc, ce κ]; group
    refine ⟨?_, ?_⟩
    · rw [e2]
      refine in_mul hb (in_mul hb (integral_of_mem_maximalCompact₂ hc hκ').2 fun a b => ?_) (integral_of_mem_maximalCompact₂ hc hκ).2
      show ‖((diagonal fun a : Fin m => if a.val < m - i then (ϖ⁻¹ : (u.adicCompletion k)ˣ).val else 1) * (diagonal fun a : Fin m => if a.val < m then ((ϖ⁻¹)⁻¹ : (u.adicCompletion k)ˣ).val else 1)) a b‖ ≤ 1
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      have h1 : ‖ϖ.val‖ ≤ 1 := by rw [norm_w hb hϖ]; exact inv_le_one_of_one_le₀ (q_one hq)
      split_ifs <;> simp [h1, a.isLt] <;> omega
    · rw [e, Units.val_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, norm_mul, norm_det_of_mem_maximalCompact₈ hκ, norm_det_of_mem_maximalCompact₈ hκ',
        det_n hb hϖ (Nat.sub_le _ _)]
      have h2 : ‖(blockScalarDiagonal m ϖ⁻¹ : GL (Fin m) (u.adicCompletion k)).val.det‖ = q u ^ m := by
        have := congrArg Units.val (GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ (n := m) le_rfl ϖ⁻¹)
        rw [show (GeneralLinearGroup.det (blockScalarDiagonal m ϖ⁻¹ : GL (Fin m) (u.adicCompletion k))).val = (blockScalarDiagonal m ϖ⁻¹ : GL (Fin m) (u.adicCompletion k)).val.det from rfl] at this
        rw [this, Units.val_pow_eq_pow_val, norm_pow, Units.val_inv_eq_inv_val, norm_inv, norm_w hb hϖ, inv_inv]
      rw [h2, one_mul, mul_one]
      have : q u ^ m = q u ^ i * q u ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
      rw [this, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ q0), mul_one]
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨κ, hκ, κ', hκ', e⟩ := rep _ _ (f1.mem_toFinset.1 hy)
    rw [one_mul, e]
    exact ⟨in_mul hb (in_mul hb (integral_of_mem_maximalCompact₂ hc hκ).1 (in_val_dia_uniformizer hb hq hϖ i)) (integral_of_mem_maximalCompact₂ hc hκ').1, by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, norm_det_of_mem_maximalCompact₈ hκ, norm_det_of_mem_maximalCompact₈ hκ', det_n hb hϖ hi, one_mul, mul_one]⟩
  · have hφ : ∀ g, ∀ x ∈ KO u m, ∀ h : G k m, F (g * uh (h * finitePlaceEmbedding u x)) = F (g * uh h) := fun g x hx h => by
      rw [map_mul, ← mul_assoc, hK x hx]
    have sh : ∀ (t : GL (Fin m) (u.adicCompletion k)) (g : G k (m + 1)) (h : G k m), hecke u t (fun x : G k m => F (g * uh h * uh x)) 1 = hecke u t (fun x => F (g * uh x)) h := fun t g h => by
      unfold hecke
      simp only [one_mul, map_mul, mul_assoc]
    have cz : ∀ x : GL (Fin m) (u.adicCompletion k), (finitePlaceEmbedding u x : G k m) * finitePlaceEmbedding u (blockScalarDiagonal m ϖ⁻¹) = finitePlaceEmbedding u (blockScalarDiagonal m ϖ⁻¹) * finitePlaceEmbedding u x := fun x => by
      rw [← map_mul, ← map_mul, ce]
    refine ⟨fun κ hκ g => ?_, fun κ hκ g => ?_, fun g => ⟨?_, ?_⟩⟩
    · unfold ep
      rw [sh, hecke_inv_eq_hecke_complement u ϖ i hi _ (hφ g), hecke_inv_eq_hecke_complement u ϖ i hi _ (hφ g), cz, (hcm k m u ϖ (m - i) _ hϖ (Nat.sub_le _ _) (hφ g)).1 κ hκ, one_mul]
    · unfold ep'
      rw [sh, ← one_mul (finitePlaceEmbedding u κ), (hcm k m u ϖ i _ hϖ hi (hφ g)).1 κ hκ]
    · rw [hecke_inv_eq_hecke_complement u ϖ i hi _ (hφ g)]
      refine Eq.trans ?_ (fsum (KO u m) _ f2 (blockScalarDiagonal m ϖ⁻¹) (fun x => F (g * uh (finitePlaceEmbedding u x))))
      unfold hecke
      simp only [one_mul, map_mul]
    · refine Eq.trans ?_ (fsum (KO u m) _ f1 1 (fun x => F (g * uh (finitePlaceEmbedding u x))))
      unfold hecke
      simp only [one_mul]

end GeneralLinearForms.Proofs₂.HeckeCosetRepresentatives₅
