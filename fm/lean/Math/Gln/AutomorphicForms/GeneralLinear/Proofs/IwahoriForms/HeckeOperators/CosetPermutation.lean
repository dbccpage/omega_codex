import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.ConjugatedEntries
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.LocalField.ValuationNorm
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
open GeneralLinearForms.Proofs₂.TypeSubgroup
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis

section pure
variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

theorem Ig_Ed (i : ℕ) : IsIntegralMatrix₁₄ (TailDiagonalProjector K n i) := fun a b => by
  rw [TailDiagonalProjector, diagonal_apply]; split_ifs <;> simp

theorem Ig_dia_and_inv_and_Lw (i : ℕ) (ε : Kˣ) (h : ‖(ε : K)‖ = 1) :
    IsIntegralMatrix₁₄ (blockScalarDiagonal i ε : GL (Fin n) K).val ∧ IsIntegralMatrix₁₄ (blockScalarDiagonal i ε : GL (Fin n) K).inv ∧ Lw (blockScalarDiagonal i ε : GL (Fin n) K).val := by
  have h' : ‖(↑ε⁻¹ : K)‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b hab => ?_⟩
  · show ‖(diagonal _ : Matrix (Fin n) (Fin n) K) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs <;> simp [h]
  · show ‖(diagonal _ : Matrix (Fin n) (Fin n) K) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs <;> simp [h]
  · show ‖(diagonal _ : Matrix (Fin n) (Fin n) K) a b‖ < 1
    rw [diagonal_apply_ne _ (ne_of_gt hab)]; simp

theorem partialDiagonal_map_mul (i : ℕ) (s t : Kˣ) : (blockScalarDiagonal i (s * t) : GL (Fin n) K) = blockScalarDiagonal i s * blockScalarDiagonal i t := by
  apply Units.ext
  show (Matrix.diagonal _ : Matrix (Fin n) (Fin n) K) = (Matrix.diagonal _ : Matrix (Fin n) (Fin n) K) * (Matrix.diagonal _ : Matrix (Fin n) (Fin n) K)
  rw [diagonal_mul_diagonal]; congr 1; ext a; split_ifs <;> simp

theorem gA {H : Type} [Group H] (t u x b : H) : x * (b * t) = u * t * (t⁻¹ * u⁻¹ * (x * b) * t) := by group
theorem gB {H : Type} [Group H] (t u x b₁ b₂ : H) :
    t⁻¹ * b₂⁻¹ * b₁ * t = (t⁻¹ * u⁻¹ * (x * b₂) * t)⁻¹ * (t⁻¹ * u⁻¹ * (x * b₁) * t) := by group

theorem yP {i : ℕ} (x : GL (Fin n) K) (h1 : IsIntegralMatrix₁₄ x.val) (h2 : IsIntegralMatrix₁₄ x.inv) (h3 : Lw x.val) {β : Blk n i → K}
    (lb : ∀ p, ‖β p‖ ≤ 1) : IsIntegralMatrix₁₄ (x * uni β).val ∧ IsIntegralMatrix₁₄ (x * uni β).inv ∧ Lw (x * uni β).val := by
  have e1 : (x * uni β).val = x.val * (1 + blk β) := rfl
  have e2 : (x * uni β).inv = (1 - blk β) * x.inv := rfl
  rw [e1, e2]
  exact ⟨isIntegralMatrix_mul h1 (integral_one_add_block lb), isIntegralMatrix_mul (Ig_one_sub_blk lb) h2, upperTriangularMod_mul h1 h3 (integral_one_add_block lb) (lowerSmall_one_add_block _)⟩

theorem wInj {i : ℕ} (τ : Kˣ) (x : GL (Fin n) K) (β₁ β₂ β' : Blk n i → K) (hA : IsIntegralMatrix₁₄ (W i τ β' (x * uni β₂)).inv)
    (hB : IsIntegralMatrix₁₄ (W i τ β' (x * uni β₁)).val) : IsIntegralMatrix₁₄ (W i τ β₂ (uni β₁)).val := by
  have ew : W i τ β₂ (uni β₁) = (W i τ β' (x * uni β₂))⁻¹ * W i τ β' (x * uni β₁) := by
    unfold W; exact gB _ _ _ _ _
  rw [ew, Units.val_mul]; exact isIntegralMatrix_mul hA hB

theorem one {i : ℕ} {ρ : Type} (r : ρ → K) (le1 : ∀ o, ‖r o‖ ≤ 1) (ex : ∀ x : K, ‖x‖ ≤ 1 → ∃ o, ‖x - r o‖ < 1)
    (τ : Kˣ) (hτ : ‖(τ : K)‖ < 1) (hs : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(τ : K)‖)
    (y : GL (Fin n) K) (h1 : IsIntegralMatrix₁₄ y.val) (h2 : IsIntegralMatrix₁₄ y.inv) (h3 : Lw y.val) :
    ∃ b' : Blk n i → ρ, IsIntegralMatrix₁₄ (W i τ (fun p => r (b' p)) y).val ∧ IsIntegralMatrix₁₄ (W i τ (fun p => r (b' p)) y).inv ∧
      Lw (W i τ (fun p => r (b' p)) y).val := by
  have := fun p : Blk n i => ex _ (isIntegralMatrix_mul (isIntegralMatrix_mul h1 (Ig_Ed i)) h2 p.1.1 p.1.2)
  choose o ho using this
  exact ⟨o, clA τ hτ hs y h1 h3 h2 (β := fun p => r (o p)) (fun p => le1 _) (fun p => by rw [norm_sub_rev]; exact ho p)⟩

theorem exists_perm_heckeCosetRepresentatives {ρ : Type} (r : ρ → K) (le1 : ∀ o, ‖r o‖ ≤ 1) (ex : ∀ x : K, ‖x‖ ≤ 1 → ∃ o, ‖x - r o‖ < 1)
    (inj : ∀ o o', ‖r o - r o'‖ < 1 → o = o') (τ : Kˣ) (hτ : ‖(τ : K)‖ < 1) (hs : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(τ : K)‖)
    (i : ℕ) (x : GL (Fin n) K) (h1 : IsIntegralMatrix₁₄ x.val) (h2 : IsIntegralMatrix₁₄ x.inv) (h3 : Lw x.val) :
    ∃ σ : (Blk n i → ρ) → (Blk n i → ρ), Function.Injective σ ∧
      ∀ b, ∃ w : GL (Fin n) K, IsIntegralMatrix₁₄ w.val ∧ IsIntegralMatrix₁₄ w.inv ∧ Lw w.val ∧
        x * (uni (fun p => r (b p)) * blockScalarDiagonal i τ) = uni (fun p => r (σ b p)) * blockScalarDiagonal i τ * w := by
  have A : ∀ b : Blk n i → ρ, _ := fun b =>
    have Y := yP x h1 h2 h3 (β := fun p => r (b p)) (fun p => le1 _)
    one (i := i) r le1 ex τ hτ hs (x * uni (fun p => r (b p))) Y.1 Y.2.1 Y.2.2
  choose σ A using A
  refine ⟨σ, fun b₁ b₂ e => ?_, fun b => ⟨W i τ (fun p => r (σ b p)) (x * uni (fun p => r (b p))),
    (A b).1, (A b).2.1, (A b).2.2, ?_⟩⟩
  · have A2 := (A b₂).2.1
    rw [← e] at A2
    have ig := wInj τ x (fun p => r (b₁ p)) (fun p => r (b₂ p)) (fun p => r (σ b₁ p)) A2 (A b₁).1
    funext p
    exact inj _ _ (lt_of_le_of_lt (clB τ _ _ ig p) hτ)
  · unfold W; exact gA _ _ _ _
end pure

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem nrm_unif (B : AdeleComponentProperties k) {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by
  have := ((B.nrm v ϖ.val).2.1 1).1 h
  rwa [_root_.zpow_neg_one] at this

theorem apply_mul_eq_of_iwahoriFixed (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {F : G k n → ℂ} (hF : IsIwahoriFixed v F) (w : GL (Fin n) (v.adicCompletion k))
    (h1 : IsIntegralMatrix₁₄ w.val) (h2 : IsIntegralMatrix₁₄ w.inv) (h3 : Lw w.val) (g : G k n) : F (g * finitePlaceEmbedding v w) = F g :=
  hF w ((C.ko v w).2 fun a b => ⟨h1 a b, h2 a b⟩) (fun a b hab => (GeneralLinearForms.Proofs₂.IwahoriBlockMatrices.vlt B _).2 (h3 a b hab)) g

theorem perm (B : AdeleComponentProperties k) (R : St_res) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (i : ℕ)
    (x : GL (Fin n) (v.adicCompletion k)) (h1 : IsIntegralMatrix₁₄ x.val) (h2 : IsIntegralMatrix₁₄ x.inv) (h3 : Lw x.val) :
    ∃ σ : (Blk n i → 𝓞 k ⧸ v.asIdeal) → (Blk n i → 𝓞 k ⧸ v.asIdeal), Function.Injective σ ∧
      ∀ b, ∃ w : GL (Fin n) (v.adicCompletion k), IsIntegralMatrix₁₄ w.val ∧ IsIntegralMatrix₁₄ w.inv ∧ Lw w.val ∧
        x * (uni (lf v b) * blockScalarDiagonal i ϖ) = uni (lf v (σ b)) * blockScalarDiagonal i ϖ * w := by
  obtain ⟨-, le1, ex, inj, sm⟩ := R k v
  have hτ : ‖ϖ.val‖ < 1 := by
    rw [nrm_unif B hϖ]
    exact inv_lt_one_of_one_lt₀ (by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  exact exists_perm_heckeCosetRepresentatives (fun o : 𝓞 k ⧸ v.asIdeal => algebraMap (𝓞 k) (v.adicCompletion k) o.out) (fun o => le1 _) ex inj ϖ hτ
    (fun t ht => sm ϖ t hϖ ht) i x h1 h2 h3

end GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors
