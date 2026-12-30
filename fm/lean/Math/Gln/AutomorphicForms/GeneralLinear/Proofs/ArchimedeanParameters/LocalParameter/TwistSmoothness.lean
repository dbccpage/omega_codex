import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.TwistProductRule

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ} (A : UniformInfinitePlaces k 𝕜 ι)

abbrev XX (p : ι × Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) 𝕜 := single p.2.1 p.2.2.1 (if p.2.2.2 then RCLike.I else 1)

theorem archVectorFieldWord_cons (p : ι × Fin n × Fin n × Bool) (w : List (ι × Fin n × Fin n × Bool)) (v : G k n → ℂ) :
    archVectorFieldWord A (p :: w) v = lie (jA A p.1) (XX p) (archVectorFieldWord A w v) := rfl

theorem archVectorFieldWord_append_singleton (p : ι × Fin n × Fin n × Bool) (w : List (ι × Fin n × Fin n × Bool)) (v : G k n → ℂ) :
    archVectorFieldWord A (w ++ [p]) v = archVectorFieldWord A w (lie (jA A p.1) (XX p) v) := by
  unfold archVectorFieldWord; rw [List.foldr_append]; rfl

theorem smooth_lie₂ {u : G k n → ℂ} (h : IsSmoothAtInfinity₄ A u) (p : ι × Fin n × Fin n × Bool) : IsSmoothAtInfinity₄ A (lie (jA A p.1) (XX p) u) :=
  fun w => by rw [← archVectorFieldWord_append_singleton]; exact h _

theorem archVectorFieldWord_add_mul {u u' : G k n → ℂ} (h : IsSmoothAtInfinity₄ A u) (h' : IsSmoothAtInfinity₄ A u') (b : ℂ) (w : List (ι × Fin n × Fin n × Bool)) :
    archVectorFieldWord A w (fun g => u g + b * u' g) = fun g => archVectorFieldWord A w u g + b * archVectorFieldWord A w u' g := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [archVectorFieldWord_cons, ih, lie_lin _ ((h w).2.2 p.1) ((h' w).2.2 p.1)]; rfl

theorem smooth_add_const_mul {u u' : G k n → ℂ} (h : IsSmoothAtInfinity₄ A u) (h' : IsSmoothAtInfinity₄ A u') (b : ℂ) : IsSmoothAtInfinity₄ A fun g => u g + b * u' g := by
  intro w
  rw [archVectorFieldWord_add_mul A h h']
  obtain ⟨a1, ⟨C, a2⟩, a3⟩ := h w
  obtain ⟨b1, ⟨C', b2⟩, b3⟩ := h' w
  refine ⟨a1.add (continuous_const.mul b1), ⟨C + ‖b‖ * C', fun g => ?_⟩, fun i g => ?_⟩
  · refine (norm_add_le _ _).trans (add_le_add (a2 g) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (b2 g) (norm_nonneg _)
  · obtain ⟨Φ, c1, c2⟩ := a3 i g
    obtain ⟨Φ', d1, d2⟩ := b3 i g
    exact ⟨fun y => Φ y + b * Φ' y, c1.add (contDiffOn_const.mul d1), fun y => by
      show archVectorFieldWord A w u (g * jA A i y) + b * archVectorFieldWord A w u' (g * jA A i y) = Φ y.val + b * Φ' y.val
      rw [c2, d2]⟩

theorem smooth_mul_character {c : G k n → ℂ} {κ : ι → GL (Fin n) 𝕜 → ℂ} (hcc : Continuous c) (hcb : ∀ g, ‖c g‖ ≤ 1)
    (hκ : ∀ i, SmoothAt (MonoidHom.id _) (κ i)) (h1 : ∀ i, κ i 1 = 1) (hc : ∀ i g y, c (g * jA A i y) = c g * κ i y)
    {u : G k n → ℂ} (h : IsSmoothAtInfinity₄ A u) : IsSmoothAtInfinity₄ A fun g => u g * c g := by
  intro w
  induction w using List.reverseRecOn generalizing u with
  | nil =>
    obtain ⟨a1, ⟨C, a2⟩, a3⟩ := h []
    refine ⟨a1.mul hcc, ⟨C, fun g => ?_⟩, fun i g => ?_⟩
    · show ‖u g * c g‖ ≤ C
      rw [norm_mul]
      calc _ ≤ ‖u g‖ * 1 := mul_le_mul_of_nonneg_left (hcb g) (norm_nonneg _)
        _ ≤ C := by rw [mul_one]; exact a2 g
    · obtain ⟨Φ, c1, c2⟩ := a3 i g
      obtain ⟨Φ', d1, d2⟩ := hκ i 1
      exact ⟨fun y => Φ y * (c g * Φ' y), c1.mul (contDiffOn_const.mul d1), fun y => by
        show u (g * jA A i y) * c (g * jA A i y) = Φ y.val * (c g * Φ' y.val)
        rw [hc, ← d2 y, one_mul]
        congr 1
        exact c2 y⟩
  | append_singleton w p ih =>
    have hu : SmoothAt (jA A p.1) u := (h []).2.2 p.1
    rw [archVectorFieldWord_append_singleton, lie_chr (jA A p.1) hu (hκ p.1) (h1 p.1) (hc p.1)]
    exact ih (smooth_add_const_mul A (smooth_lie₂ A h p) h _)

end GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
