import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.DoubleCosets

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

theorem act_smul {H : Type} [Group H] (c : ℂ) (μ : H →₀ ℂ) (θ : H → ℂ) : act (c • μ) θ = c • act μ θ := by
  funext g; simp only [act_lc, map_smul, Pi.smul_apply]
theorem act_smul' {H : Type} [Group H] (c : ℂ) (μ : H →₀ ℂ) (θ : H → ℂ) : act μ (c • θ) = c • act μ θ := (aL μ).map_smul c θ
theorem act_z {H : Type} [Group H] {z : H} (hz : ∀ x, z * x = x * z) (μ : H →₀ ℂ) (θ : H → ℂ) : act μ (fun g => θ (g * z)) = fun g => act μ θ (g * z) := by
  funext g
  simp only [act, mul_assoc, hz]

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def SphericalFunctionSpace (v : Pl k) (n : ℕ) : Submodule ℂ (GL (Fin n) (v.adicCompletion k) → ℂ) where
  carrier := {θ | IsRightInvariant (KO v n) θ}
  add_mem' := fun {a b} ha hb x hx g => by simp only [Pi.add_apply, ha x hx g, hb x hx g]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c a ha x hx g => by simp only [Pi.smul_apply, ha x hx g]

def cn (v : Pl k) (n j : ℕ) : ℂ := ((√(q v) : ℂ) ^ (j * (n - j)))⁻¹

def ww (ϖ : (v.adicCompletion k)ˣ) (w0 : ℕ → GL (Fin n) (v.adicCompletion k) →₀ ℂ) (j : ℕ) : GL (Fin n) (v.adicCompletion k) →₀ ℂ :=
  if j = n + 1 then Finsupp.single (blockScalarDiagonal n ϖ)⁻¹ 1 else cn v n (min j n) • w0 (min j n)

structure BalancedGeneratorWeights (ϖ : (v.adicCompletion k)ˣ) (w0 : ℕ → GL (Fin n) (v.adicCompletion k) →₀ ℂ) : Prop where
  C : AdelicGLComponentProperties k n
  hcm : ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute
  hd : DoubleCosetWeightSums
  hcos : SymmetricFunctions.St_cos
  hϖ : Unif v ϖ
  hw : ∀ j ≤ n, IsLeftBalanced (KO v n) (blockScalarDiagonal j ϖ) (w0 j) ∧ IsRightBalanced (KO v n) (blockScalarDiagonal j ϖ) (w0 j)

variable {ϖ : (v.adicCompletion k)ˣ} {w0 : ℕ → GL (Fin n) (v.adicCompletion k) →₀ ℂ}

theorem zc (ϖ : (v.adicCompletion k)ˣ) (x : GL (Fin n) (v.adicCompletion k)) : (blockScalarDiagonal n ϖ)⁻¹ * x = x * (blockScalarDiagonal n ϖ)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, scalarMatrix_mul_comm₃, mul_assoc, mul_inv_cancel, mul_one]

theorem a0 (S : BalancedGeneratorWeights ϖ w0) {i : ℕ} (hi : i ≤ n) {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightInvariant (KO v n) θ) :
    act (w0 i) θ = DoubleCosetSum₃ (KO v n) (blockScalarDiagonal i ϖ) θ := funext fun g => lbA (S.hw i hi).1 hθ g

theorem isRightInvariant_act_generator (S : BalancedGeneratorWeights ϖ w0) {i : ℕ} (hi : i ≤ n) {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightInvariant (KO v n) θ) : IsRightInvariant (KO v n) (act (w0 i) θ) := by
  rw [a0 S hi hθ]; exact (heckeOperators_rightInvariant_and_comm S.hcm S.C S.hϖ hi hθ).1

theorem a0_comm (S : BalancedGeneratorWeights ϖ w0) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightInvariant (KO v n) θ) :
    act (w0 i) (act (w0 j) θ) = act (w0 j) (act (w0 i) θ) := by
  rw [a0 S hi (isRightInvariant_act_generator S hj hθ), a0 S hj (isRightInvariant_act_generator S hi hθ), a0 S hi hθ, a0 S hj hθ]
  exact (heckeOperators_rightInvariant_and_comm S.hcm S.C S.hϖ hi hθ).2 j hj

theorem act_ww_succ_eq_translate_dia_inv (θ : GL (Fin n) (v.adicCompletion k) → ℂ) : act (ww ϖ w0 (n + 1)) θ = fun g => θ (g * (blockScalarDiagonal n ϖ)⁻¹) := by
  funext g; rw [ww, if_pos rfl, act_single, one_mul]

theorem act_ww_eq_cn_smul_Hs (S : BalancedGeneratorWeights ϖ w0) {j : ℕ} (hj : j ≠ n + 1) {θ : GL (Fin n) (v.adicCompletion k) → ℂ} (hθ : IsRightInvariant (KO v n) θ) :
    act (ww ϖ w0 j) θ = cn v n (min j n) • DoubleCosetSum₃ (KO v n) (blockScalarDiagonal (min j n) ϖ) θ := by
  rw [ww, if_neg hj, act_smul, a0 S (min_le_right _ _) hθ]

theorem dat (S : BalancedGeneratorWeights ϖ w0) : Dat (SphericalFunctionSpace v n) (ww ϖ w0) where
  st j θ hθ := by
    by_cases hj : j = n + 1
    · subst hj
      rw [act_ww_succ_eq_translate_dia_inv]
      intro x hx g
      show θ (g * x * (blockScalarDiagonal n ϖ)⁻¹) = θ (g * (blockScalarDiagonal n ϖ)⁻¹)
      rw [mul_assoc, ← zc, ← mul_assoc]; exact hθ x hx _
    · rw [act_ww_eq_cn_smul_Hs S hj hθ]
      exact (SphericalFunctionSpace v n).smul_mem _ (heckeOperators_rightInvariant_and_comm S.hcm S.C S.hϖ (min_le_right _ _) hθ).1
  cm i j θ hθ := by
    by_cases hi : i = n + 1
    · subst hi
      rw [act_ww_succ_eq_translate_dia_inv, act_ww_succ_eq_translate_dia_inv, act_z (zc ϖ)]
    · by_cases hj : j = n + 1
      · subst hj
        rw [act_ww_succ_eq_translate_dia_inv, act_ww_succ_eq_translate_dia_inv, act_z (zc ϖ)]
      · simp only [ww, if_neg hi, if_neg hj, act_smul, act_smul']
        rw [a0_comm S (min_le_right _ _) (min_le_right _ _) hθ, smul_comm]

def NormalisedHeckeGenerator (ϖ : (v.adicCompletion k)ˣ) (j : ℕ) (θ : GL (Fin n) (v.adicCompletion k) → ℂ) : GL (Fin n) (v.adicCompletion k) → ℂ :=
  if j = n + 1 then fun g => θ (g * blockScalarDiagonal n ϖ) else cn v n (min j n) • DoubleCosetSum₃ (KO v n) (blockScalarDiagonal (min j n) ϖ)⁻¹ θ

theorem cn_self_eq_one : cn v n n = 1 := by simp [cn]
theorem cn_sub_eq_cn {i : ℕ} (hi : i ≤ n) : cn v n (n - i) = cn v n i := by
  unfold cn; rw [Nat.sub_sub_self hi, mul_comm]

theorem heckeOperator_generator_eq (S : BalancedGeneratorWeights ϖ w0) (j : ℕ) (θ : SphericalFunctionSpace v n) : (PolynomialOperator (dat S) (dl n (MvPolynomial.X j)) θ).1 = NormalisedHeckeGenerator ϖ j θ.1 := by
  have e : dl n (MvPolynomial.X j) = if j = n + 1 then MvPolynomial.X n else MvPolynomial.X (n - j) * MvPolynomial.X (n + 1) := by
    simp [dl]
  rw [e, NormalisedHeckeGenerator]
  by_cases hj : j = n + 1
  · rw [if_pos hj, if_pos hj, Op_X, Wo_val_eq_act, act_ww_eq_cn_smul_Hs S (Nat.lt_succ_self n).ne θ.2, min_self, cn_self_eq_one, one_smul]
    exact funext fun g => hs_cen (scalarMatrix_mul_comm₃ ϖ) θ.2 g
  · rw [if_neg hj, if_neg hj, Op_mul, Op_X, Op_X]
    show act (ww ϖ w0 (n - j)) (act (ww ϖ w0 (n + 1)) θ.1) = _
    have h1 : n - j ≠ n + 1 := by omega
    have h2 : min (n - j) n = n - min j n := by omega
    rw [act_ww_succ_eq_translate_dia_inv, act_z (zc ϖ), act_ww_eq_cn_smul_Hs S h1 θ.2, h2, cn_sub_eq_cn (min_le_right _ _)]
    funext g
    simp only [Pi.smul_apply]
    rw [hs_inv S.hd S.hcos S.C S.hϖ (min_le_right _ _) θ.2]

theorem hadj (S : BalancedGeneratorWeights ϖ w0) (j : ℕ) (θ : SphericalFunctionSpace v n) : act ((ww ϖ w0 j).mapDomain (·⁻¹)) θ.1 = (PolynomialOperator (dat S) (dl n (MvPolynomial.X j)) θ).1 := by
  rw [heckeOperator_generator_eq S, NormalisedHeckeGenerator, ww]
  by_cases hj : j = n + 1
  · rw [if_pos hj, if_pos hj, Finsupp.mapDomain_single, inv_inv]
    funext g; rw [act_single, one_mul]
  · rw [if_neg hj, if_neg hj, Finsupp.mapDomain_smul, act_smul]
    congr 1
    exact funext fun g => lbA (lb_inv (S.hw _ (min_le_right _ _)).2) θ.2 g

def DD (C : AdelicGLComponentProperties k n) : Module.End ℂ (SphericalFunctionSpace v n) where
  toFun θ := ⟨θ.1 ∘ transposeInverse₃, fun x hx g => by
    show θ.1 (transposeInverse₃ (g * x)) = θ.1 (transposeInverse₃ g)
    rw [transposeInv_mul₆]; exact θ.2 _ ((mem_maximalCompact_iff_transposeInv_mem C x).1 hx) _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem DD_square_formula (C : AdelicGLComponentProperties k n) : DD (v := v) C * DD C = 1 := by
  refine LinearMap.ext fun θ => Subtype.ext (funext fun g => ?_)
  show θ.1 (transposeInverse₃ (transposeInverse₃ g)) = θ.1 g
  rw [transposeInv_transposeInv₇]

theorem act_t (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (θ : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) :
    act μ (θ ∘ transposeInverse₃) (transposeInverse₃ g) = act (μ.mapDomain transposeInverse₃) θ g := by
  rw [act_mapDomain₃]
  simp only [act, Function.comp, transposeInv_mul₆, transposeInv_transposeInv₇]

theorem hg (S : BalancedGeneratorWeights ϖ w0) (j : ℕ) : DD S.C * RestrictedTranslateOperator (dat S) j * DD S.C = PolynomialOperator (dat S) (dl n (MvPolynomial.X j)) := by
  refine LinearMap.ext fun θ => Subtype.ext ?_
  rw [heckeOperator_generator_eq S, NormalisedHeckeGenerator]
  funext g
  show act (ww ϖ w0 j) (θ.1 ∘ transposeInverse₃) (transposeInverse₃ g) = _
  rw [act_t, ww]
  by_cases hj : j = n + 1
  · rw [if_pos hj, if_pos hj, Finsupp.mapDomain_single, transposeInv_inv₄, transposeInv_scalarBlock, inv_inv, act_single, one_mul]
  · rw [if_neg hj, if_neg hj, Finsupp.mapDomain_smul, act_smul]
    simp only [Pi.smul_apply]
    congr 1
    have := lbA (lb_aut tH transposeInv_transposeInv₇ (mem_maximalCompact_iff_transposeInv_mem S.C) (S.hw _ (min_le_right j n)).1) θ.2 g
    rw [show tH (blockScalarDiagonal (min j n) ϖ : GL (Fin n) (v.adicCompletion k)) = (blockScalarDiagonal (min j n) ϖ)⁻¹ from transposeInv_scalarBlock _ _] at this
    exact this

end GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
