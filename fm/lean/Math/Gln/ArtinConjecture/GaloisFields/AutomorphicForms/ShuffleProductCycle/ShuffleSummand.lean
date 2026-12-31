import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.Pullback
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

def shuffleSummand {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ)
    (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v : X.δ → ℂ) : ℂ :=
  ∑ A ∈ Finset.powersetCard X.q (Finset.range (X.q + X.q')),
    (-1) ^ ((Finset.range (X.q + X.q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card *
    ArtinSoluble.Z.K.gauss (fun i => X.form (X.vx c'.2 (A.filter (· < (o i).val)).card)
      (X.vx c.2 ((o i).val - (A.filter (· < (o i).val)).card))) (X.frac P φ c'.1 c.1 v' v)

theorem shuffle_summand_eq {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') :
    X.shuffleCocycle o P φ z' z = z'.sum fun c' v' => z.sum fun c v => shuffleSummand X o P φ c' v' c v := rfl

def Side : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N) b₀' o₀,
  ∃ ε : ℤˣ, ∀ (X : Setup K N) b o, Fix X X₀ → HEq b (b₀' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit) →
    HEq o (o₀ : X₀.ι ≃ Fin (X₀.q + X₀.q' + 1)) → ∀ P φ, X.IsPol P → X.IsTest φ →
    ∃ (Tl : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H) → (X.δ → ℂ) → FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.H) → X.δ → ℂ)
      (Tr : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H) → (X.δ → ℂ) → FiniteAdelicGeneralLinear₂ K N → (Fin X.q' → X.H) → X.δ → ℂ),
      (∀ c v, (∀ i, c.2 i ∈ X.cone) → ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        Tl c v (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ Tl c v a y) ∧
      (∀ c' v', (∀ i, c'.2 i ∈ X.cone) → ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        Tr c' v' (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ true g *ᵥ Tr c' v' a y) ∧
      ∀ c' v' c v, (∀ i, c'.2 i ∈ X.cone) → (∀ i, c.2 i ∈ X.cone) →
        X.cell b φ c' c v' v - ((ε : ℤ) : ℂ) * shuffleSummand X o P φ c' v' c v =
          (if 0 < X.q then ∑ i : Fin (X.q + 1), (-1) ^ i.val * (Tl c v c'.1 (c'.2 ∘ i.succAbove) ⬝ᵥ v') else 0) +
          (if 0 < X.q' then ∑ j : Fin (X.q' + 1), (-1) ^ j.val * (Tr c' v' c.1 (c.2 ∘ j.succAbove) ⬝ᵥ v) else 0)

theorem cyc2M_of_side (hS : Side) : ArtinGalois.Z.LinearConeReplacementOfHasSum := by
  unfold ArtinGalois.Z.LinearConeReplacementOfHasSum
  intro h1 h2 h3 h4 K _ _ N X₀ b₀' o₀
  obtain ⟨ε, hε⟩ := hS h1 h2 h3 h4 K N X₀ b₀' o₀
  refine ⟨ε, fun X b o hF hb ho => ⟨(h4 K N X).1, fun P z' z φ hP hz' hz hφ => ?_⟩⟩
  obtain ⟨Tl, Tr, hl, hr, hrel⟩ := hε X b o hF hb ho P φ hP hφ
  rw [shuffle_summand_eq]
  rw [← sub_eq_zero]
  have key : X.productChainIntegral b φ z' z - ((ε : ℤ) : ℂ) * (z'.sum fun c' v' => z.sum fun c v => shuffleSummand X o P φ c' v' c v) =
      (z'.sum fun c' v' => z.sum fun c v =>
        (if 0 < X.q then ∑ i : Fin (X.q + 1), (-1) ^ i.val * (Tl c v c'.1 (c'.2 ∘ i.succAbove) ⬝ᵥ v') else 0)) +
      (z'.sum fun c' v' => z.sum fun c v =>
        (if 0 < X.q' then ∑ j : Fin (X.q' + 1), (-1) ^ j.val * (Tr c' v' c.1 (c.2 ∘ j.succAbove) ⬝ᵥ v) else 0)) := by
    unfold Setup.productChainIntegral
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c' hc' => Finset.sum_congr rfl fun c hc => ?_
    exact hrel c' (z' c') c (z c) (hz'.1 c' hc') (hz.1 c hc)
  rw [key]
  have hL : (z'.sum fun c' v' => z.sum fun c v =>
      (if 0 < X.q then ∑ i : Fin (X.q + 1), (-1) ^ i.val * (Tl c v c'.1 (c'.2 ∘ i.succAbove) ⬝ᵥ v') else 0)) = 0 := by
    by_cases hq : 0 < X.q
    · simp only [hq, if_true]
      unfold Finsupp.sum
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c hc => ?_
      have := hz'.2 (Tl c (z c)) hq (fun g a u hu y hy => hl c (z c) (hz.1 c hc) g a u hu y hy)
      simpa [Finsupp.sum] using this
    · simp [hq]
  have hR : (z'.sum fun c' v' => z.sum fun c v =>
      (if 0 < X.q' then ∑ j : Fin (X.q' + 1), (-1) ^ j.val * (Tr c' v' c.1 (c.2 ∘ j.succAbove) ⬝ᵥ v) else 0)) = 0 := by
    by_cases hq : 0 < X.q'
    · simp only [hq, if_true]
      unfold Finsupp.sum
      refine Finset.sum_eq_zero fun c' hc' => ?_
      have := hz.2 (Tr c' (z' c')) hq (fun g a u hu y hy => hr c' (z' c') (hz'.1 c' hc') g a u hu y hy)
      simpa [Finsupp.sum] using this
    · simp [hq]
  rw [hL, hR, add_zero]

end ArtinGaloisProofs.z6cyc2
