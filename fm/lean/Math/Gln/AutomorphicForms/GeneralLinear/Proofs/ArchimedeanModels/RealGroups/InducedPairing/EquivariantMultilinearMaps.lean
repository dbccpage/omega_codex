import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.Multilinearity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem sum_prod_prod_bool (g : Fin n × Fin n × Bool → E) : ∑ p, g p = ∑ a, ∑ b, (g (a, b, false) + g (a, b, true)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool, add_comm]

theorem eps (δ : ℝ) (hδ : 0 < δ) (X : Matrix (Fin n) (Fin n) 𝕜) (h : ∀ a b, ‖X a b‖ ≤ δ / ((n : ℝ) * n + 1)) :
    ∑ a, ∑ b, ‖X a b‖ ≤ δ ∧ ∀ a b, ‖X a b‖ ≤ ∑ a, ∑ b, ‖X a b‖ := by
  constructor
  · calc ∑ a, ∑ b, ‖X a b‖ ≤ ∑ _a : Fin n, ∑ _b : Fin n, δ / ((n : ℝ) * n + 1) := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
      _ = (n : ℝ) * n * δ / ((n : ℝ) * n + 1) := by simp; ring
      _ ≤ δ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  · exact fun a b => (Finset.single_le_sum (f := fun b => ‖X a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖X a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))

theorem core (hk6 : JacquetFunctionals.FirstOrderTaylorSmoothNorm) (L : ι → List CharacterEntry) (P : (ι → Fn 𝕜 n) → E) (R : ι → GL (Fin n) 𝕜 → E → E)
    (hBd : ∃ (N : ℕ) (C : ℝ), ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) → ∀ B : ι → ℝ, (∀ i, PBk N (φ i) (B i)) → ‖P φ‖ ≤ C * ∏ i, B i)
    (hEq : ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) → ∀ (i : ι) (g : GL (Fin n) 𝕜), P (Function.update φ i fun y => φ i (y * g)) = R i g (P φ))
    (hLin : ∀ φ, (∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) → ∀ (i : ι), ∀ φ' ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (L i), ∀ a : ℂ, P (Function.update φ i (a • φ i + φ')) = a • P φ + P (Function.update φ i φ'))
    {φ : ι → Fn 𝕜 n} (hφ : ∀ i, φ i ∈ NormalisedPrincipalSeries (L i)) (i : ι) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ y : GL (Fin n) 𝕜, (∀ a b, ‖(y.val - 1) a b‖ ≤ δ) →
      ‖R i y (P φ) - P φ - ∑ a, ∑ b, ((RCLike.re ((y.val - 1) a b) : ℂ) • P (Function.update φ i (fld (a, b, false) (φ i))) + (RCLike.im ((y.val - 1) a b) : ℂ) • P (Function.update φ i (fld (a, b, true) (φ i))))‖ ≤ C * (∑ a, ∑ b, ‖(y.val - 1) a b‖) ^ 2 := by
  obtain ⟨N, C, hB⟩ := hBd
  obtain ⟨A, δ, hδ, h6⟩ := hk6 𝕜 n (L i) 0 N
  have hNr : ∀ j, JacquetFunctionals.IsNearExponentList n (L j) 0 (L j) := fun j _ _ => ⟨rfl, by simp⟩
  have hex : ∀ j, ∃ B, PBk (N + 2) (φ j) B := fun j => by
    obtain ⟨_, _, h⟩ := k3 𝕜 n (L j) 0 (N + 2)
    exact (h _ (hNr j) _ (hφ j)).1
  choose B hBk using hex
  refine ⟨C * (A * B i * ∏ j ∈ Finset.univ \ {i}, B j), δ / ((n : ℝ) * n + 1), by positivity, fun y hy => ?_⟩
  obtain ⟨hεδ, hent⟩ := eps δ hδ (y.val - 1) hy
  set ε := ∑ a, ∑ b, ‖(y.val - 1) a b‖ with hε
  have hε0 : 0 ≤ ε := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set ρ : Fn 𝕜 n := fun x => φ i (x * y) - φ i x - JacquetFunctionals.li (y.val - 1) (φ i) x with hρ
  have hρB := h6 (L i) (hNr i) (φ i) (hφ i) (B i) y ε hε0 hεδ hent (hBk i)
  set c : Fin n × Fin n × Bool → ℂ := fun p => ((if p.2.2 then (RCLike.im ((y.val - 1) p.1 p.2.1) : ℝ) else RCLike.re ((y.val - 1) p.1 p.2.1) : ℝ) : ℂ) with hc
  have hψ : ∀ p, fld p (φ i) ∈ NormalisedPrincipalSeries (L i) := fun p => (k1d 𝕜 n (L i) _ _ (hφ i) (hφ i)).2.1 _
  have hli : JacquetFunctionals.li (y.val - 1) (φ i) = ∑ p, c p • fld p (φ i) := by
    funext x
    rw [GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference.lieDeriv_eq_sum_basisField k1b (hφ i).1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc]
  obtain ⟨hS1, hS2⟩ := T_sum L P hLin hφ i Finset.univ c (fun p => fld p (φ i)) hψ
  have htr : (fun x => φ i (x * y)) ∈ NormalisedPrincipalSeries (L i) := (k1d 𝕜 n (L i) _ _ (hφ i) (hφ i)).2.2.2.2 y
  have hm2 : ((-1 : ℂ) • φ i + fun x => φ i (x * y)) ∈ NormalisedPrincipalSeries (L i) := (k1d 𝕜 n (L i) _ _ (hφ i) htr).1 _
  have hρe : ρ = (-1 : ℂ) • (∑ p, c p • fld p (φ i)) + ((-1 : ℂ) • φ i + fun x => φ i (x * y)) := by
    rw [← hli]; funext x; simp only [hρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hρm : ρ ∈ NormalisedPrincipalSeries (L i) := by rw [hρe]; exact (k1d 𝕜 n (L i) _ _ hS1 hm2).1 _
  have key : R i y (P φ) - P φ - ∑ a, ∑ b, ((RCLike.re ((y.val - 1) a b) : ℂ) • P (Function.update φ i (fld (a, b, false) (φ i))) + (RCLike.im ((y.val - 1) a b) : ℂ) • P (Function.update φ i (fld (a, b, true) (φ i)))) = P (Function.update φ i ρ) := by
    rw [hρe, T_lin L P hLin hφ i hS1 hm2, T_lin L P hLin hφ i (hφ i) htr, hS2, Function.update_eq_self, hEq φ hφ, sum_prod_prod_bool]
    simp only [hc, neg_smul, one_smul, if_true, if_false, Bool.false_eq_true]
    abel
  rw [key]
  have hb := hB _ (update_mem_induced hφ i hρm) (Function.update B i (A * ε ^ 2 * B i)) (fun j => by
    by_cases h : j = i
    · subst h; rw [Function.update_self, Function.update_self]; exact hρB
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact fun w hw => hBk j w (by omega))
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)] at hb
  refine hb.trans (le_of_eq ?_)
  ring

end GeneralLinearForms.Proofs₂.InducedPairingSmoothness
