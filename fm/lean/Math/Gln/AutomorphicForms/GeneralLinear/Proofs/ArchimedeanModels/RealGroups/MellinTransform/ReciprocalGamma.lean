import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerMellinTransforms

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels

theorem exists_norm_le_on_ball_of_recursion {V : Type} [AddCommGroup V] [Module ℂ V] (δ a₀ : ℝ) (J : ℕ) (k : ℤ) (D : ℕ → V →ₗ[ℂ] V) (H : ℤ → V →ₗ[ℂ] (ℂ → ℂ))
    (u : ℤ → ℂ → ℂ) (𝔫 : ℕ → V → ℝ → Prop) (δ0 : 0 < δ) (cu : ∀ i, Continuous (u i))
    (rec : ∀ i v s, H i v s = ∑ j ∈ Finset.range (J + 1), u i s ^ j * H (i + k) (D j v) (s + δ))
    (dn : ∀ N v B, 𝔫 (N + 1) v B → 𝔫 N v B)
    (nD : ∀ j N, ∃ (N' : ℕ) (c : ℝ), ∀ v B, 𝔫 N' v B → 𝔫 N (D j v) (c * B))
    (base : ∀ i ρ, ∃ (N : ℕ) (C : ℝ), ∀ v B, 𝔫 N v B → ∀ s : ℂ, ‖s‖ ≤ ρ → a₀ ≤ s.re → ‖H i v s‖ ≤ C * B) :
    ∀ (i : ℤ) (ρ : ℝ), ∃ (N : ℕ) (C : ℝ), ∀ v B, 𝔫 N v B → ∀ s : ℂ, ‖s‖ ≤ ρ → ‖H i v s‖ ≤ C * B := by
  have dn' : ∀ v B M N, M ≤ N → 𝔫 N v B → 𝔫 M v B := fun v B M N h => by
    induction N, h using Nat.le_induction with
    | base => exact id
    | succ N _ ih => exact fun h => ih (dn N v B h)
  have key : ∀ (K : ℕ) (i : ℤ) (ρ : ℝ), ∃ (N : ℕ) (C : ℝ), ∀ v B, 𝔫 N v B → ∀ s : ℂ, ‖s‖ ≤ ρ → a₀ - K * δ ≤ s.re →
      ‖H i v s‖ ≤ C * B := by
    intro K
    induction K with
    | zero => simpa using base
    | succ K ih =>
      intro i ρ
      obtain ⟨N1, C1, h1⟩ := ih (i + k) (ρ + δ)
      choose N' c hc using fun j => nD j N1
      obtain ⟨U, hU⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn (cu i).continuousOn
      refine ⟨∑ j ∈ Finset.range (J + 1), N' j, ∑ j ∈ Finset.range (J + 1), U ^ j * (C1 * c j), fun v B hv s hs hr => ?_⟩
      rw [rec, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have e1 := hU s (by simpa using hs)
      have e2 := h1 _ _ (hc j v B (dn' v B _ _ (Finset.single_le_sum (f := N') (fun _ _ => Nat.zero_le _) hj) hv)) (s + δ)
        ((norm_add_le _ _).trans (by rw [norm_real, Real.norm_of_nonneg δ0.le]; linarith))
        (by rw [add_re, ofReal_re]; push_cast at hr; linarith)
      rw [norm_mul, norm_pow]
      calc ‖u i s‖ ^ j * ‖H (i + k) (D j v) (s + δ)‖ ≤ U ^ j * (C1 * (c j * B)) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e1 j) e2 (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans e1) j)
        _ = _ := by ring
  intro i ρ
  obtain ⟨N, C, h⟩ := key ⌈(a₀ + ρ) / δ⌉₊ i ρ
  refine ⟨N, C, fun v B hv s hs => h v B hv s hs ?_⟩
  have h1 := Nat.le_ceil ((a₀ + ρ) / δ)
  rw [div_le_iff₀ δ0] at h1
  have h2 := (abs_le.1 ((abs_re_le_norm s).trans hs)).1
  linarith

def gp (p : Multiset ℂ) (w : ℂ) : ℂ := (p.map fun z => (Gamma (w + z))⁻¹).prod

theorem gp_eq_prod_mul_gp_add_one (p : Multiset ℂ) (w : ℂ) : gp p w = (p.map (w + ·)).prod * gp p (w + 1) := by
  unfold gp
  induction p using Multiset.induction_on with
  | empty => simp
  | cons a p ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [ih, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (w + a), add_right_comm w 1 a]
    ring

theorem differentiable_gp (p : Multiset ℂ) : Differentiable ℂ (gp p) := by
  unfold gp
  induction p using Multiset.induction_on with
  | empty => simp
  | cons a p ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_one_div_Gamma.comp (differentiable_id.add_const a)).mul ih

def mkL {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (f : V → W)
    (h : ∀ (a : ℂ) v v', f (a • v + v') = a • f v + f v') : V →ₗ[ℂ] W where
  toFun := f
  map_add' v v' := by simpa using h 1 v v'
  map_smul' a v := by
    have h0 : f 0 = 0 := by simpa using h 1 0 0
    simpa [h0] using h a v 0

theorem realDim_eq_one_or_two (𝕜 : Type) [RCLike 𝕜] : dd 𝕜 = 1 ∨ dd 𝕜 = 2 := by
  have h1 := RCLike.finrank_le_two 𝕜
  have h2 : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  unfold dd; omega

theorem reciprocalGammaFactor_eq (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (p p' : Multiset ℂ) (ξ : CharacterEntry) :
    ReciprocalGammaProduct 𝕜 l p p' ξ = gp p (rA 𝕜 ξ + (l : ℂ) / 2) * if dd 𝕜 = 1 then 1 else gp p' (rB 𝕜 ξ + (l : ℂ) / 2) := rfl

theorem Gf_eq_prod_mul_Gf_add_e1 (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (p p' : Multiset ℂ) (ξ : CharacterEntry) :
    ReciprocalGammaProduct 𝕜 l p p' ξ = (p.map (rA 𝕜 ξ + (l : ℂ) / 2 + ·)).prod * ReciprocalGammaProduct 𝕜 l p p' (ξ + e1 𝕜) := by
  have ea : rA 𝕜 (ξ + e1 𝕜) = rA 𝕜 ξ + 1 := by
    rcases realDim_eq_one_or_two 𝕜 with h | h <;> simp [rA, e1, h] <;> ring
  rw [reciprocalGammaFactor_eq, reciprocalGammaFactor_eq, gp_eq_prod_mul_gp_add_one, ea, add_right_comm _ 1, mul_assoc]
  congr 2
  rcases realDim_eq_one_or_two 𝕜 with h | h
  · simp [h]
  · have eb : rB 𝕜 (ξ + e1 𝕜) = rB 𝕜 ξ := by simp [rB, e1, h]; ring
    rw [eb]

theorem differentiable_reciprocalGammaFactor (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (p p' : Multiset ℂ) (i : ℤ) : Differentiable ℂ fun s => ReciprocalGammaProduct 𝕜 l p p' (i, s) := by
  simp only [reciprocalGammaFactor_eq, rA, rB]
  refine ((differentiable_gp p).comp ((differentiable_id.add_const _).add_const _)).mul ?_
  split_ifs
  · exact differentiable_const _
  · exact (differentiable_gp p').comp ((differentiable_id.sub_const _).add_const _)

end GeneralLinearForms.Proofs₂.MellinContinuation
