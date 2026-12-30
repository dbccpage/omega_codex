import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.Statement

namespace PadicSections
namespace B

section Form
variable {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] {δ : WordDerivationPair Λ r} {v j : ℕ}
  {G : Type} [Group G] {α : G →* MulAut F}

def IsCocycleNormalForm (Φ : WordSymbolFiltration Λ r F) (s : PencilAction Φ δ v j G α) (i N k : ℕ) (c : G → F) : Prop :=
  (∀ g, c g ∈ Φ.S N) ∧
  (∀ g, s.Test g → ∃ (μ : ℤ) (f : F), f ∈ Φ.S (N - v) ∧ (p : ℤ) ^ (N - v - w₁ - i) ∣ μ ∧
    Φ.sg N (c g) - δ.D v j (s.u g) (s.a g) (Φ.sg (N - v) f + μ • vec Λ.x (s.u g)) ∈
      Fil p Λ.wt (N + (r - i))) ∧
  (∀ g d, 2 ≤ d → prj d (Φ.sg N (c g)) ∈ Fil p Λ.wt (N + k))

end Form

structure RankThreeNumericalBounds (p w₁ r v j i i₁ : ℕ) : Prop where
  p5 : 5 ≤ p
  hv : v = w₁ + j
  hw : r + j + 1 ≤ w₁
  hi : 3 * i + 1 ≤ r
  hi₁ : i + i₁ + 1 ≤ r

def NormalFormAtDepthZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ wmax : ℕ) (Λ : WeightedWordData p w₁), RankThreeNumericalBounds p w₁ r v j i i₁ →
    (∀ e, Λ.wt e ≤ wmax) → ∀ (F : Type) [Group F] (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r),
    CConst δ i i₁ → ∀ (G : Type) [Group G] (α : G →* MulAut F) (s : PencilAction Φ δ v j G α)
    (c : G → F), IsCocycle α c → (∀ m, Covers α c (p ^ r) (Φ.S m)) →
    ∀ N, v + r + wmax ≤ N → (∀ g, c g ∈ Φ.S N) → IsCocycleNormalForm Φ s i N 0 c

def NormalFormDigitStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ wmax : ℕ) (Λ : WeightedWordData p w₁), RankThreeNumericalBounds p w₁ r v j i i₁ →
    (∀ e, Λ.wt e ≤ wmax) → ∀ (F : Type) [Group F] (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r),
    CConst δ i i₁ → ∀ (G : Type) [Group G] (α : G →* MulAut F) (s : PencilAction Φ δ v j G α)
    (c : G → F), IsCocycle α c → ∀ N k, v + r + wmax ≤ N → k < r - i →
    IsCocycleNormalForm Φ s i N k c → ∃ f, IsCocycleNormalForm Φ s i N (k + 1) (tw α c f)

def NormalFormDegreeOneStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ wmax : ℕ) (Λ : WeightedWordData p w₁), RankThreeNumericalBounds p w₁ r v j i i₁ →
    (∀ e, Λ.wt e ≤ wmax) → ∀ (F : Type) [Group F] (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r),
    CConst δ i i₁ → ∀ (G : Type) [Group G] (α : G →* MulAut F) (s : PencilAction Φ δ v j G α)
    (c : G → F), IsCocycle α c → ∀ N, v + r + wmax ≤ N →
    IsCocycleNormalForm Φ s i N (r - i) c → ∀ g, c g ∈ Φ.S (N + 1)

def CocycleConjugateNextLevel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ wmax : ℕ) (Λ : WeightedWordData p w₁), RankThreeNumericalBounds p w₁ r v j i i₁ →
    (∀ e, Λ.wt e ≤ wmax) → ∀ (F : Type) [Group F] (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r),
    CConst δ i i₁ → ∀ (G : Type) [Group G] (α : G →* MulAut F) (_ : Nonempty (PencilAction Φ δ v j G α))
    (c : G → F), IsCocycle α c → (∀ m, Covers α c (p ^ r) (Φ.S m)) →
    ∀ N, v + r + wmax ≤ N → (∀ g, c g ∈ Φ.S N) → ∃ f, ∀ g, tw α c f g ∈ Φ.S (N + 1)

section Twist
variable {F : Type} [Group F] {G : Type} [Group G] (α : G →* MulAut F)

theorem tw_one_eq_self (c : G → F) : tw α c 1 = c := by
  funext g; simp [tw]

theorem tw_tw_eq_tw_mul (c : G → F) (f f' : F) : tw α (tw α c f) f' = tw α c (f * f') := by
  funext g; simp [tw, map_mul, mul_assoc]

theorem isCocycle_tw (c : G → F) (hc : IsCocycle α c) (f : F) : IsCocycle α (tw α c f) := by
  intro g h
  simp only [tw, hc g h, map_mul, map_inv, MulAut.mul_apply, mul_assoc, mul_inv_cancel_left]

end Twist

section Covers
variable {F : Type} [Group F] {G : Type} [Group G] (α : G →* MulAut F)

theorem covers_tw_of_normal (c : G → F) (q : ℕ) (U : Subgroup F) (hU : U.Normal)
    (h : Covers α c q U) (f : F) : Covers α (tw α c f) q U := by
  intro H h1 h2 h3 g
  have h3' : ∀ g, Small α c U g → g ∈ H := by
    intro g hg
    refine h3 g ⟨?_, hg.2⟩
    have e : tw α c f g = f⁻¹ * c g * f⁻¹⁻¹ * dev α g f := by
      simp [tw, dev, mul_assoc]
    rw [e]
    exact mul_mem (hU.conj_mem _ hg.1 f⁻¹) (hg.2 f)
  obtain ⟨g', ⟨f₁, hf₁⟩, hg'⟩ := h H h1 h2 h3' g
  refine ⟨g', ⟨f₁ * f, ?_⟩, hg'⟩
  simp [tw, dev, hf₁, map_mul, mul_assoc]

end Covers

theorem wordSymbolFiltration_normal {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] (Φ : WordSymbolFiltration Λ r F)
    (m : ℕ) : (Φ.S m).Normal := by
  refine ⟨fun y hy f => ?_⟩
  have h0 := Φ.comm m (Subgroup.commutator_mem_commutator (Subgroup.mem_top f) hy)
  rw [commutatorElement_def] at h0
  have h2 := mul_mem (Φ.anti (Nat.le_add_right m r) h0) hy
  simpa [mul_assoc] using h2

theorem cocycleConjugateNextLevel_of_normalForm_steps (h1 : NormalFormAtDepthZero) (h2 : NormalFormDigitStep) (h3 : NormalFormDegreeOneStep) : CocycleConjugateNextLevel := by
  intro p _ w₁ r v j i i₁ wmax Λ hn hw F _ Φ δ hδ G _ α hs c hc hcov N hN hcN
  obtain ⟨s⟩ := hs
  have key : ∀ k, k ≤ r - i → ∃ f, IsCocycleNormalForm Φ s i N k (tw α c f) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, ?_⟩
      rw [tw_one_eq_self]
      exact h1 p w₁ r v j i i₁ wmax Λ hn hw F Φ δ hδ G α s c hc hcov N hN hcN
    | succ k ih =>
      intro hk
      obtain ⟨f, hf⟩ := ih (by omega)
      obtain ⟨f', hf'⟩ := h2 p w₁ r v j i i₁ wmax Λ hn hw F Φ δ hδ G α s (tw α c f)
        (isCocycle_tw α c hc f) N k hN (by omega) hf
      refine ⟨f * f', ?_⟩
      rw [← tw_tw_eq_tw_mul]
      exact hf'
  obtain ⟨f, hf⟩ := key (r - i) le_rfl
  exact ⟨f, h3 p w₁ r v j i i₁ wmax Λ hn hw F Φ δ hδ G α s (tw α c f)
    (isCocycle_tw α c hc f) N hN hf⟩

theorem rankThreeCocycleTheorem_of_conjugateNextLevel (hs : CocycleConjugateNextLevel) : RankThreeCocycleTheorem := by
  intro p _ hp w₁ r v j i i₁ wmax Λ hwm hv hw hi hi₁ F _ Φ δ hδ G _ α hs' c hc hcov hc0
  have hn : RankThreeNumericalBounds p w₁ r v j i i₁ := ⟨hp, hv, hw, hi, hi₁⟩
  have key : ∀ n, ∃ f, ∀ g, tw α c f g ∈ Φ.S (v + r + wmax + n) := by
    intro n
    induction n with
    | zero => exact ⟨1, by rw [tw_one_eq_self]; exact hc0⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨f', hf'⟩ := hs p w₁ r v j i i₁ wmax Λ hn hwm F Φ δ hδ G α hs' (tw α c f)
        (isCocycle_tw α c hc f)
        (fun m => covers_tw_of_normal α c _ _ (wordSymbolFiltration_normal Φ m) (hcov m) f)
        (v + r + wmax + n) (by omega) hf
      refine ⟨f * f', ?_⟩
      rw [← tw_tw_eq_tw_mul]
      simpa [Nat.add_assoc] using hf'
  intro m
  obtain ⟨f, hf⟩ := key m
  exact ⟨f, fun g => Φ.anti (by omega) (hf g)⟩

theorem rankThreeCocycleTheorem_of_normalForm_steps (h1 : NormalFormAtDepthZero) (h2 : NormalFormDigitStep) (h3 : NormalFormDegreeOneStep) : RankThreeCocycleTheorem :=
  rankThreeCocycleTheorem_of_conjugateNextLevel (cocycleConjugateNextLevel_of_normalForm_steps h1 h2 h3)

end B
end PadicSections
