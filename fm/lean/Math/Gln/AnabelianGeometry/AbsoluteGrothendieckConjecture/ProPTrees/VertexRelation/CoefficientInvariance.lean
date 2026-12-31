import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.CoefficientRatio
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V]
variable {W : Subgroup F} [W.Normal] {k k' : ℕ} {c : Fin k → F} {y : Fin k' → W}
  {η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c}

theorem coeff_eq_of_class_eq (hp : p ≠ 2) (hRoot : PadicIntNoPPowerRootsOfUnity p) (hP : ProP p F) (hWo : IsOpen (W : Set F))
    {o t : procyclicCosetSpace c → V} (hT : isProfiniteTreeModP p c V o t) (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e)
    (U : Fin k' → ℤ_[p]ˣ)
    (hrel : ∀ H, IsEquivariantVertexHomSystem p W H → ∑ j, (U j : ℤ_[p]) * systemJump p W c o t H (η (baseEdge y j)) = 0)
    (huniq : ∀ z : Fin k' → ℤ_[p], (∀ H, IsEquivariantVertexHomSystem p W H →
      ∑ j, z j * systemJump p W c o t H (η (baseEdge y j)) = 0) → ∀ j j', z j * U j' = z j' * U j) :
    ∀ j j', (η (baseEdge y j)).1 = (η (baseEdge y j')).1 → U j = U j' := by
  have hfix : ∀ σ : F, ∀ e, (U (η.symm (σ • e)).1 : ℤ_[p]) = U (η.symm e).1 := by
    intro σ e
    let Ut : procyclicCosetSpace c → ℤ_[p] := fun e => (U (η.symm e).1 : ℤ_[p])
    let χ : ℤ_[p] := Ut (σ • e) * (((U (η.symm e).1)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
    have hinv : (U (η.symm e).1 : ℤ_[p]) * (((U (η.symm e).1)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hχ : ∀ e', Ut (σ • e') = χ * Ut e' := by
      intro e'
      have r := coeff_smul_mul_eq_coeff_smul_mul p hWo hT hη U hrel huniq σ e' e
      show (U (η.symm (σ • e')).1 : ℤ_[p]) = Ut (σ • e) * (((U (η.symm e).1)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
        U (η.symm e').1
      linear_combination (((U (η.symm e).1)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * r -
        (U (η.symm (σ • e')).1 : ℤ_[p]) * hinv
    have hpow : ∀ n : ℕ, ∀ e', Ut (σ ^ n • e') = χ ^ n * Ut e' := by
      intro n
      induction n with
      | zero => intro e'; simp
      | succ n ih => intro e'; rw [pow_succ, mul_smul, ih, hχ, pow_succ]; ring
    obtain ⟨a, ha⟩ := hP W hWo ‹W.Normal›
    have hmem : σ ^ W.index ∈ W := Subgroup.pow_index_mem W σ
    have h1 : Ut (σ ^ W.index • e) = Ut e := by
      show (U (η.symm (((⟨σ ^ W.index, hmem⟩ : W) : F) • e)).1 : ℤ_[p]) = _
      rw [symm_smul_fst_eq hη]
    have h2 := hpow W.index e
    rw [h1, ha] at h2
    have hne : Ut e ≠ 0 := Units.ne_zero _
    have h3 : χ ^ (p ^ a) = 1 := mul_right_cancel₀ hne (by rw [one_mul]; exact h2.symm)
    have h4 := hRoot hp χ a h3
    show Ut (σ • e) = Ut e
    rw [hχ e, h4, one_mul]
  intro j j' h
  obtain ⟨σ, hσ⟩ := exists_translate_edge_of_fst_eq _ _ h
  have := hfix σ (η (baseEdge y j))
  rw [hσ, symm_apply_baseEdge_fst, symm_apply_baseEdge_fst] at this
  exact Units.ext this.symm
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
