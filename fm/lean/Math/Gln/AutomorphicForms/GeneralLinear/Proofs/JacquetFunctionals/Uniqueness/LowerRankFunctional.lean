import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.ShearDerivativeIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.ShiftOperators.OperatorBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessLowerRankFunctional
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.CellDerivativeRestriction GeneralLinearForms.Proofs₂.ShearDerivativeIntegral GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

lemma superdiagonalSum_unipotentRow (x : Fin n → 𝕜) : sup 0 (ur x) = ss x := superdiagonal_rowUnipotent x

lemma contDiff_rowSuperdiagonalSum : ContDiff ℝ ω' (ss : (Fin n → 𝕜) → 𝕜) := by
  unfold ss
  refine ContDiff.sum fun b _ => ?_
  split_ifs
  · exact contDiff_apply ℝ 𝕜 b
  · exact contDiff_const

lemma contDiff_ek_mul_sup_ur (c : 𝕜) : ContDiff ℝ ω' fun x : Fin n → 𝕜 => ek (c * sup 0 (ur x)) := by
  simp only [superdiagonalSum_unipotentRow]
  unfold ek
  refine ContDiff.cexp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
  exact (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).contDiff.comp (contDiff_const.mul contDiff_rowSuperdiagonalSum)

lemma bump_neg_of_bump (b : (Fin n → 𝕜) → ℂ) (hb : IsSmoothCompactlySupported b) : IsSmoothCompactlySupported fun x => b (-x) :=
  ⟨hb.1.comp contDiff_neg, hb.2.comp_homeomorph (Homeomorph.neg _)⟩

lemma bp0 (b : (Fin n → 𝕜) → ℂ) (hb : IsSmoothCompactlySupported b) (c : 𝕜) : IsSmoothCompactlySupported fun x => b (-x) * ek (c * sup 0 (ur x)) :=
  ⟨(bump_neg_of_bump b hb).1.mul (contDiff_ek_mul_sup_ur c), (bump_neg_of_bump b hb).2.mul_right⟩

def CellSectionLinearMap (L : List CharacterEntry) (β : (Fin n → 𝕜) → ℂ) : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (GL (Fin (n + 1)) 𝕜 → ℂ) where
  toFun φ := TT L φ β
  map_add' φ φ' := by
    funext g
    simp only [Pi.add_apply]
    unfold TT
    by_cases h : g.val (Fin.last n) 0 = 0
    · simp [h]
    · simp only [dif_neg h, Pi.add_apply]; ring
  map_smul' r φ := by
    funext g
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    unfold TT
    by_cases h : g.val (Fin.last n) 0 = 0
    · simp [h]
    · simp only [dif_neg h, Pi.smul_apply, smul_eq_mul]; ring

lemma additiveCharacter_mul_neg (u : 𝕜) : ek u * ek (-u) = 1 := by
  unfold ek
  rw [← Complex.exp_add]
  simp

theorem main : InducedSpaceStability → SmoothNormPolynomialGrowth → St_cell → CellSectionNormBound → CellSectionDerivative → WhittakerTypeLieAction → WhittakerTypeOfLieType → St_u3 → St_u4 := by
  intro hk1d h3 hcell hcelb hcelE htypL hode hu3 𝕜 _ _ _ μ n c L l b hSD hC hT hb hb1
  haveI := hSD.1
  set β₀ : (Fin n → 𝕜) → ℂ := fun x => b (-x) * ek (c * sup 0 (ur x)) with hβ₀
  have hB0 : IsSmoothCompactlySupported β₀ := bp0 b hb c
  set l₀ := l.comp (CellSectionLinearMap L β₀) with hl₀
  have hl₀f : ∀ φ, l₀ φ = l (TT L φ β₀) := fun φ => rfl
  have hC₀ : Ctk (NormalisedPrincipalSeries (n := n) L) l₀ := by
    obtain ⟨N, C, hN⟩ := hC
    obtain ⟨C', hC'⟩ := hcelb 𝕜 n L 0 N β₀ hB0
    refine ⟨N, C * C', fun φ hφ B hB => ?_⟩
    rw [hl₀f, mul_assoc]
    exact hN _ (hcell 𝕜 n L φ hφ β₀ hB0).1 _ (hC' L (fun i _ => by simp) φ hφ B hB)
  refine ⟨l₀, hl₀f, hC₀, hode 𝕜 n c L l₀ hC₀ ?_⟩
  intro φ hφ a b' z hab
  obtain ⟨c1, -, -, -⟩ := hcell 𝕜 n L φ hφ β₀ hB0
  have hTL := (htypL 𝕜 (n + 1) c L l hC).1 hT
  have h1 := hTL _ c1 a.succ b'.succ z (Fin.succ_lt_succ_iff.mpr hab)
  rw [hcelE 𝕜 n L φ hφ β₀ hB0 a b' z hab, map_add] at h1
  set Dβ : (Fin n → 𝕜) → ℂ := fun x => deriv (fun t : ℝ => β₀ (x + t • (Pi.single b' (x a * z) : Fin n → 𝕜))) 0 with hDβ
  have hDB : IsSmoothCompactlySupported Dβ := bump_deriv_single β₀ hB0 a b' z
  have hzero : l (TT L φ Dβ) = 0 := by
    obtain ⟨d1, d2, -, -⟩ := hcell 𝕜 n L φ hφ Dβ hDB
    obtain ⟨N, K, hu⟩ := hu3 𝕜 μ n c L l b hSD hC hT hb hb1
    obtain ⟨_, _, hk⟩ := h3 𝕜 n L 0 N
    obtain ⟨B, hB⟩ := (hk L (fun i _ => by simp) φ hφ).1
    obtain ⟨C', hC'0, hC'⟩ := cs_bound Dβ hDB.1.continuous hDB.2 K
    have hBn := derivBound_nonneg₂ hB
    rw [hu _ d1 (fun g hg => TT_v0 _ _ _ _ hg) ⟨C' * B, fun y w hw x hx => by
      rw [d2, GeneralLinearForms.Proofs₂.JacquetOperatorBound.wordDeriv_smul₂ hφ.1, Pi.smul_apply, norm_smul]
      calc ‖Dβ y‖ * ‖wordDerivative w φ x‖ ≤ (C' * nx y ^ (-K)) * B := mul_le_mul (hC' y) (hB w hw x hx) (norm_nonneg _) ((norm_nonneg _).trans (hC' y))
        _ = _ := by ring⟩]
    have e : ∀ y, l (TT L (JacquetFunctionals.res (TT L φ Dβ) y) β₀) * ek (-(c * sup 0 (ur y))) = l (TT L φ β₀) * fderiv ℝ (fun x => b (-x)) y (ElementaryLinearMap a b' z y) := by
      intro y
      rw [d2]
      have e1 : TT L (Dβ y • φ) β₀ = Dβ y • TT L φ β₀ := (CellSectionLinearMap L β₀).map_smul (Dβ y) φ
      rw [e1, map_smul, smul_eq_mul, ← der_eq _ (bump_neg_of_bump b hb)]
      have e2 : Dβ y * ek (-(c * sup 0 (ur y))) = deriv (fun t : ℝ => b (-(y + t • ElementaryLinearMap a b' z y))) 0 := by
        simp only [hDβ]
        rw [← deriv_mul_const_field]
        congr 1
        funext t
        have hs : ss (y + t • (Pi.single b' (y a * z) : Fin n → 𝕜)) = ss y := by
          have hb0 : b'.val ≠ 0 := by have : a.val < b'.val := hab; omega
          rw [ss_add_smul, firstCoordinate_single, if_neg hb0, smul_zero, add_zero]
        simp only [hβ₀, superdiagonalSum_unipotentRow, hs]
        rw [mul_assoc, additiveCharacter_mul_neg, mul_one]
        rfl
      rw [mul_right_comm, e2]; ring
    refine (integral_congr_ae (Filter.Eventually.of_forall e)).trans ?_
    rw [integral_const_mul, zero_int μ _ (bump_neg_of_bump b hb) a b' z hab.ne, mul_zero]
  rw [hzero, add_zero] at h1
  rw [hl₀f, hl₀f, h1]
  have : (a.succ.val + 1 = b'.succ.val) ↔ (a.val + 1 = b'.val) := by simp
  simp only [this]

end GeneralLinearForms.Proofs₂.UniquenessLowerRankFunctional
