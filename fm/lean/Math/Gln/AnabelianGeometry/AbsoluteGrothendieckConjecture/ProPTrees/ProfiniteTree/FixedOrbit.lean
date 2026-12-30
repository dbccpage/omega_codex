import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.OpenNormalOrbits

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction F X] [ContinuousSMul F X]
  [Finite (orbitRel.Quotient F X)]

open Classical in
def tr_ind (W : Subgroup F) [W.Normal] (hWo : IsOpen (W : Set F)) (q : tr_Q X W) : locallyConstantModP p X where
  toFun x := if tr_q W x = q then 1 else 0
  isLocallyConstant := (tr_q_lc W hWo).comp (fun y => if y = q then (1 : ZMod p) else 0)

open Classical in
theorem tr_ind_apply (W : Subgroup F) [W.Normal] (hWo : IsOpen (W : Set F)) (q : tr_Q X W) (x : X) :
    tr_ind p W hWo q x = if tr_q W x = q then 1 else 0 := rfl

theorem tr_fp (hP : ProP p F) (W : Subgroup F) [hW : W.Normal] (hWo : IsOpen (W : Set F))
    (Γ : Subgroup F) (μ : measureModP p X)
    (hμ : ∀ g ∈ Γ, ∀ f, μ (LocallyConstant.comap (smulContinuousMap g) f) = μ f) (φ : locallyConstantModP p X)
    (hφ : ∀ g ∈ Γ, ∀ x, φ (g • x) = φ x) (h0 : μ φ ≠ 0) :
    ∃ x, φ x ≠ 0 ∧ ∀ g ∈ Γ, ∃ w ∈ W, w • x = g • x := by
  classical
  have := tr_Q_finite (X := X) W hWo
  have := Fintype.ofFinite (tr_Q X W)
  let ψ : tr_Q X W → ZMod p := fun q => μ (φ * tr_ind p W hWo q)
  have hsum : ∑ q, ψ q = μ φ := by
    rw [← map_sum]
    congr 1
    ext x
    show (LocallyConstant.evalₗ (ZMod p) x) (∑ q, φ * tr_ind p W hWo q) = φ x
    rw [map_sum]
    simp [tr_ind_apply]
  have hψ : ∀ (g : Γ) q, ψ (g • q) = ψ q := by
    rintro ⟨g, hg⟩ q
    obtain ⟨x, rfl⟩ := tr_q_surj W q
    show μ (φ * tr_ind p W hWo (g • tr_q W x)) = μ (φ * tr_ind p W hWo (tr_q W x))
    rw [← hμ g hg (φ * tr_ind p W hWo (g • tr_q W x))]
    congr 1
    ext y
    change (φ * tr_ind p W hWo (g • tr_q W x)) (g • y) = _
    simp only [LocallyConstant.coe_mul, Pi.mul_apply, tr_ind_apply, hφ g hg, ← tr_q_smul,
      smul_left_cancel_iff]
  have hG : ∀ g : Γ, ∃ n : ℕ, ∀ q : tr_Q X W, g ^ (p ^ n) • q = q := by
    intro g
    obtain ⟨n, hn⟩ := hP W hWo hW
    refine ⟨n, fun q => ?_⟩
    obtain ⟨x, rfl⟩ := tr_q_surj W q
    have hm : (g : F) ^ (p ^ n) ∈ W := by rw [← hn]; exact W.pow_index_mem _
    show ((g : F) ^ (p ^ n)) • tr_q W x = tr_q W x
    rw [tr_q_smul, tr_q_eq]
    exact ⟨_, hm, rfl⟩
  obtain ⟨q, hq, hfix⟩ := exists_fixed_ne_zero_of_sum_ne_zero p hG ψ hψ (hsum ▸ h0)
  have hx : ∃ x, (φ * tr_ind p W hWo q) x ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hq
    have e : φ * tr_ind p W hWo q = 0 := by
      ext x
      exact hne x
    show μ (φ * tr_ind p W hWo q) = 0
    rw [e, map_zero]
  obtain ⟨x, hx⟩ := hx
  have hxq : tr_q W x = q := by
    by_contra hne
    apply hx
    simp [tr_ind_apply, hne]
  refine ⟨x, fun h => hx (by simp [h]), fun g hg => ?_⟩
  have h1 := hfix ⟨g, hg⟩
  rw [← hxq] at h1
  exact (tr_q_eq W _ _).1 h1
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
