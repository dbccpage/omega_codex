import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.ArgumentsAndSign
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem cell_eq (hpull : PullbackHasSum) (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (hP : X.IsPol P) (hφ : X.IsTest φ) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H))
    (v' v : X.δ → ℂ) (hc' : ∀ i, c'.2 i ∈ X.cone) (hc : ∀ i, c.2 i ∈ X.cone) :
    X.cell b φ c' c v' v = sgn X * rayCell X b P φ c' c v' v := by
  have hp := ((hpull K N X).2 P φ c'.1 c.1 v' v hP hφ).2
  unfold Setup.cell rayCell
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_simp _) fun t ht => ?_
  try dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_simp _) fun t' ht' => ?_
  try dsimp only
  unfold ray
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  try dsimp only
  have hx := pt_mem X c'.2 hc' t ht
  have hx' := smul_mem X _ (pt_mem X c.2 hc t' ht') r hr
  rw [((hp _ hx _ hx').2 _).tsum_eq, sgn]
  congr 2
  · exact form_smul X _ _ r
  · exact slots_eq X b c' c t t' r

def SideRay : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X₀ : Setup K N) b₀' o₀,
  ∃ ε : ℤˣ, ∀ (X : Setup K N) b o, Fix X X₀ → HEq b (b₀' : X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit) →
    HEq o (o₀ : X₀.ι ≃ Fin (X₀.q + X₀.q' + 1)) → ∀ P φ, X.IsPol P → X.IsTest φ →
    ∃ (Tl : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H) → (X.δ → ℂ) → FiniteAdelicGeneralLinear₂ K N → (Fin X.q → X.H) → X.δ → ℂ)
      (Tr : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H) → (X.δ → ℂ) → FiniteAdelicGeneralLinear₂ K N → (Fin X.q' → X.H) → X.δ → ℂ),
      (∀ c v, (∀ i, c.2 i ∈ X.cone) → ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        Tl c v (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ Tl c v a y) ∧
      (∀ c' v', (∀ i, c'.2 i ∈ X.cone) → ∀ g a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
        Tr c' v' (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ true g *ᵥ Tr c' v' a y) ∧
      ∀ c' v' c v, (∀ i, c'.2 i ∈ X.cone) → (∀ i, c.2 i ∈ X.cone) →
        sgn X * rayCell X b P φ c' c v' v - ((ε : ℤ) : ℂ) * shuffleSummand X o P φ c' v' c v =
          (if 0 < X.q then ∑ i : Fin (X.q + 1), (-1) ^ i.val * (Tl c v c'.1 (c'.2 ∘ i.succAbove) ⬝ᵥ v') else 0) +
          (if 0 < X.q' then ∑ j : Fin (X.q' + 1), (-1) ^ j.val * (Tr c' v' c.1 (c.2 ∘ j.succAbove) ⬝ᵥ v) else 0)

theorem side_of_sideRay (h : SideRay) : Side := by
  intro h1 h2 h3 h4 K _ _ N X₀ b₀' o₀
  obtain ⟨ε, hε⟩ := h h1 h2 h3 h4 K N X₀ b₀' o₀
  refine ⟨ε, fun X b o hF hb ho P φ hP hφ => ?_⟩
  obtain ⟨Tl, Tr, hl, hr, hrel⟩ := hε X b o hF hb ho P φ hP hφ
  refine ⟨Tl, Tr, hl, hr, fun c' v' c v hc' hc => ?_⟩
  rw [cell_eq h4 X b P φ hP hφ c' c v' v hc' hc]
  exact hrel c' v' c v hc' hc

theorem cyc2M_of_sideRay (h : SideRay) : ArtinGalois.Z.LinearConeReplacementOfHasSum := cyc2M_of_side (side_of_sideRay h)

end ArtinGaloisProofs.z6cyc2
