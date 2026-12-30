import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.CompactAverageFiniteSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.LaurentPolynomials
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdentityCharacterSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocallyConstantCompactMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.FactorisationAtPlaces GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
open GeneralLinearForms.Proofs₂.RationalSeriesExtension

theorem fin_set (m : ℕ) (C j : ℤ) : {l : Fin m → ℤ | ∑ i, l i = j ∧ ∀ a b : Fin (m + 1), a.val + 1 = b.val → -C ≤ ex l a - ex l b}.Finite := by
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = |C| := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact abs_nonneg _
  have DC : C ≤ D := by rw [hD]; exact le_abs_self _
  refine (Set.finite_Icc (fun _ : Fin m => -(m * D)) (fun _ => j + m * (m * D))).subset fun l hl => ?_
  obtain ⟨hs, hl⟩ := hl
  have key : ∀ n : ℕ, ∀ a : Fin (m + 1), a.val + n = m → -(n * D) ≤ ex l a := by
    intro n
    induction n with
    | zero => intro a ha; simp [ex, show ¬ a.val < m by omega]
    | succ n ih =>
      intro a ha
      have h1 := hl a ⟨a.val + 1, by omega⟩ rfl
      have h2 := ih ⟨a.val + 1, by omega⟩ (by simp <;> omega)
      push_cast; linarith
  have lo : ∀ a : Fin m, -(m * D) ≤ l a := fun a => by
    have h := key (m - a.val) ⟨a.val, by omega⟩ (by simp <;> omega)
    have e : ex l ⟨a.val, by omega⟩ = l a := by simp [ex]
    rw [e] at h
    have : ((m - a.val : ℕ) : ℤ) * D ≤ m * D := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) D0
    linarith
  refine ⟨fun a => lo a, fun a => ?_⟩
  have h1 := Finset.single_le_sum (f := fun b => l b + m * D) (fun b _ => by have := lo b; linarith) (Finset.mem_univ a)
  rw [Finset.sum_add_distrib, hs] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have : 0 ≤ (m : ℤ) * D := by positivity
  show l a ≤ j + m * (m * D)
  linarith

theorem up_ent (hm : St_mat) {R : Type} [CommRing R] (κ : GL (Fin m) R) (a b : Fin (m + 1)) :
    ((up m.le_succ κ).val - 1) a b = if e : a.val < m ∧ b.val < m then (κ.val - 1) ⟨a, e.1⟩ ⟨b, e.2⟩ else 0 := by
  rw [Matrix.sub_apply, ((hm R (m + 1)).up m m.le_succ κ).2.2.2.2 a b]
  split_ifs with e h
  · rw [Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    congr 2
    simp [Fin.ext_iff]
  · subst h; simp
  · simp [Matrix.one_apply, h]

theorem lp_congr {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (h : ∀ β ∈ Tor n, f β = g β) (hg : LPf g) : LPf f := by
  obtain ⟨p, N, hp⟩ := hg
  exact ⟨p, N, fun β hβ => by rw [h β hβ]; exact hp β hβ⟩

theorem main : ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → UniformWhittakerSupportBound → LaurentCoefficientsWhittakerType := by
  intro hom _ hb hc hm _ hws k _ _ _ u m c ϖ t F w' hc0 _ hϖ ht hF hLP hw' j
  obtain ⟨C, hC⟩ := hws k u (m + 1) c ϖ t hc0 hϖ ht
  obtain ⟨ι, T, κ, a, hmK⟩ := compactAverage_eq_finite_sum (m := m) hom hb hc u ht
  have hfin : {l : {l : Fin m → ℤ // ∑ i, l i = j} | ∀ a b : Fin (m + 1), a.val + 1 = b.val → -C ≤ ex l.1 a - ex l.1 b}.Finite := by
    refine ((fin_set m C j).preimage (Subtype.val_injective.injOn)).subset fun l hl => ⟨l.2, hl⟩
  refine lp_congr (g := fun β => ∑ l ∈ hfin.toFinset, (q u : ℂ) ^ twoRhoPairing l.1 * ∑ r ∈ T, a r * (F β (up m.le_succ (dg (fun j => ϖ ^ l.1 j) * κ r)) * w' (dg (fun j => ϖ ^ l.1 j) * κ r) * 1))
    (fun β hβ => ?_) (lp_sum _ _ fun l _ => lp_mul (lp_const _) (lp_sum _ _ fun r _ => lp_mul (lp_const _) (lp_mul (lp_mul (hLP _) (lp_const _)) (lp_const 1))))
  obtain ⟨hW, hS⟩ := hF β hβ
  unfold GammaMultiplicativity.Lc
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [hmK _ fun κ' hκ' g => ?_]
    rw [← mul_assoc]
    beta_reduce
    rw [map_mul, hS _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ'.1) (fun a b => ?_), hw' _ hκ'.1 hκ'.2]
    rw [up_ent hm]
    split_ifs with e
    · exact hκ'.2 _ _
    · simp
  · intro l hl
    rw [Finset.mem_coe, hfin.mem_toFinset]
    by_contra hn
    apply hl
    beta_reduce
    rw [compactMean_eq_zero hc u fun κ' hκ' => ?_, mul_zero]
    have : F β (up m.le_succ (dg (fun j => ϖ ^ l.1 j) * κ')) = 0 := by
      by_contra hne
      rw [map_mul, upperLeftEmbedding_diagonal_zpow hm] at hne
      exact hn fun a b hab => hC (F β) hW hS (ex l.1) _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ') hne a b hab
    rw [this]; ring

end GeneralLinearForms.Proofs₂.LocallyConstantCompactMean
