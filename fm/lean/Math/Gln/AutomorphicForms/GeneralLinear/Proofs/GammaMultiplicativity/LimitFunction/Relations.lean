import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.Level

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.L_k37

namespace GeneralLinearForms.Proofs₂.GammaLimitFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def Rel (φ : G k n → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop :=
  ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∀ g, m.sum (fun x a => a * φ (g * finitePlaceEmbedding v x)) = 0) → ∀ g, m.sum (fun x a => a * F (g * x)) = 0

theorem mid_of_rel (hactl : TranslatesPreserveLocalWhittaker) {φ : G k n → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hr : Rel φ F) {t : v.adicCompletion k} (ht : t ≠ 0)
    (hφ : HasLevelAlong v (finitePlaceEmbedding v) t φ) : Mid F := by
  have hs : IsCongruenceRightInvariant v t F := by
    intro κ hκ hk g
    have := hr (Finsupp.single κ 1 + Finsupp.single 1 (-1)) (fun g => by
      rw [Finsupp.sum_add_index' (by simp) (by intro a b c; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        hφ κ ⟨hκ, hk⟩ g]
      simp) g
    rw [Finsupp.sum_add_index' (by simp) (by intro a b c; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at this
    simp only [mul_one, one_mul, neg_mul] at this
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)
  intro g
  obtain ⟨t', ht', -, h⟩ := (hactl k v n 0 t F (Finsupp.single g 1) ht).2.2 hs
  refine ⟨t', ht', fun κ hκ x => ?_⟩
  have := h κ hκ.1 hκ.2 x
  simpa [act] using this

theorem relations_of_limitFunction (hlc : AdicCompletionProperMeasure) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {φ : G k n → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hF : Mid F) (hr : Rel φ F) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {F' : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hL : IsEventualValue P ρ (ak v μ ϖ i F) F') : Rel φ F' := by
  intro m hmφ g
  refine tr hρ hL m.support (fun x => m x) (fun x => g * x) ⟨0, fun j _ => sum_mul_unitMean_eq_zero hlc hc hm μ hF ϖ i _ _ _ j fun u _ => ?_⟩
  have := hr m hmφ (ai n i (ϖ ^ j * u) * g)
  simpa [Finsupp.sum, mul_assoc] using this

theorem limitFunction_shellIntegral_eigen (hball : St_ball) (hfs : TruncatedOperatorFiniteSum) (hlc : AdicCompletionProperMeasure) (hb : St_bas) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F) (ϖ : (v.adicCompletion k)ˣ) (i l : ℕ) (h : i + (l + 1) = n) {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0)
    {F' : GL (Fin n) (v.adicCompletion k) → ℂ} (hF' : Mid F') (hL : IsEventualValue P ρ (ak v μ ϖ i F) F') {ρ₀ : ℝ} (hch : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ₀) (c : ℤ → ℂ)
    (hser : ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h F g) x = c e * NormalizedBlockRestriction v h F g x) :
    ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h F' g) x = c e * NormalizedBlockRestriction v h F' g x := by
  intro g
  obtain ⟨t₁, ht₁, hl₁⟩ := hF g
  obtain ⟨t₂, ht₂, hl₂⟩ := hF' g
  obtain ⟨t, ht, le1, le2⟩ : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ ≤ ‖t₁‖ ∧ ‖t‖ ≤ ‖t₂‖ := by
    rcases le_total ‖t₁‖ ‖t₂‖ with h | h
    · exact ⟨t₁, ht₁, le_rfl, h⟩
    · exact ⟨t₂, ht₂, h, le_rfl⟩
  have L1 : HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h F g) := lj_La_of_invariant hb hc h F g t fun κ hκ => hl₁ κ ⟨hκ.1, fun a b => (hκ.2 a b).trans le1⟩
  have L2 : HasLevelAlong v (MonoidHom.id _) t (NormalizedBlockRestriction v h F' g) := lj_La_of_invariant hb hc h F' g t fun κ hκ => hl₂ κ ⟨hκ.1, fun a b => (hκ.2 a b).trans le2⟩
  filter_upwards [hser g, eventually_gt_atTop 0] with R hR hR0
  intro e x
  have hTs : TruncatedTraceCharacter₂ v (l + 1) R ∈ TsF (v.adicCompletion k) (l + 1) := (hball k v (l + 1) _ ρ₀ 1 R hch norm_one.le hR0).1
  obtain ⟨m, -, hmm⟩ := hfs k v (l + 1) μ t e ht _ hTs
  rw [hmm _ _ _ L2 x]
  have hX : ∀ X, (m.sum fun y a => a * NormalizedBlockRestriction v h F g (X * y)) = c e * NormalizedBlockRestriction v h F g X := fun X => by
    rw [← hR e X, hmm _ _ _ L1 X]; rfl
  have key := tr hρ hL (Finset.insertNone m.support)
    (fun o => o.elim (-(c e * dd i x)) fun y => m y * dd i (x * y)) (fun o => o.elim (lo h x * g) fun y => lo h (x * y) * g)
    ⟨0, fun j _ => sum_mul_unitMean_eq_zero hlc hc hm μ hF ϖ i _ _ _ j fun u _ => by
      have h1 := hX (blockScalarDiagonal 1 (ϖ ^ j * u) * x)
      simp only [Finset.sum_insertNone, Option.elim]
      have h2 : ∀ z : GL (Fin (l + 1)) (v.adicCompletion k), NormalizedBlockRestriction v h F g (blockScalarDiagonal 1 (ϖ ^ j * u) * z) = dd i (blockScalarDiagonal 1 (ϖ ^ j * u) : GL (Fin (l + 1)) (v.adicCompletion k)) * (dd i z * F (ai n i (ϖ ^ j * u) * (lo h z * g))) := by
        intro z
        show dd i (blockScalarDiagonal 1 (ϖ ^ j * u) * z) * F (lo h (blockScalarDiagonal 1 (ϖ ^ j * u) * z) * g) = _
        rw [limitFactor_mul, lo_mul, lowerBlock_diagonal_eq_singleEntry, mul_assoc, mul_assoc]
      simp only [mul_assoc, h2, Finsupp.sum] at h1
      have hD := limitFactor_ne_zero (v := v) i (blockScalarDiagonal 1 (ϖ ^ j * u) : GL (Fin (l + 1)) (v.adicCompletion k))
      refine mul_left_cancel₀ hD ?_
      rw [mul_zero, mul_add, Finset.mul_sum]
      have h3 : ∀ y, dd i (blockScalarDiagonal 1 (ϖ ^ j * u) : GL (Fin (l + 1)) (v.adicCompletion k)) * (m y * dd i (x * y) * F (ai n i (ϖ ^ j * u) * (lo h (x * y) * g))) =
          m y * (dd i (blockScalarDiagonal 1 (ϖ ^ j * u) : GL (Fin (l + 1)) (v.adicCompletion k)) * (dd i (x * y) * F (ai n i (ϖ ^ j * u) * (lo h (x * y) * g)))) := fun y => by ring
      simp only [h3]
      rw [h1]; ring⟩
  simp only [Finset.sum_insertNone, Option.elim] at key
  show (∑ y ∈ m.support, m y * (dd i (x * y) * F' (lo h (x * y) * g))) = c e * (dd i x * F' (lo h x * g))
  have h4 : ∀ y, m y * (dd i (x * y) * F' (lo h (x * y) * g)) = m y * dd i (x * y) * F' (lo h (x * y) * g) := fun y => by ring
  simp only [h4]
  linear_combination key

end GeneralLinearForms.Proofs₂.GammaLimitFunction
