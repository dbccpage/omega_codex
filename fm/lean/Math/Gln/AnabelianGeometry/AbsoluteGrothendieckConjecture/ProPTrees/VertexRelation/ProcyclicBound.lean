import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.PadicLimit
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem cyc_self (γ : F) : γ ∈ Cyc γ := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)

theorem isHom_zpow₂ {H : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p H l) {γ : F} (hγ : γ ∈ H) (n : ℤ) :
    l (γ ^ n) = n * l γ := by
  have h1 : l 1 = 0 := by
    have e := hl.2 1 H.one_mem 1 H.one_mem
    rw [mul_one] at e
    linear_combination -e
  have hn : ∀ m : ℕ, l (γ ^ m) = m * l γ := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hl.2 _ (H.pow_mem hγ m) _ hγ, ih]
      push_cast; ring
  rcases n with m | m
  · simp [hn m]
  · have e := hl.2 (γ ^ (m + 1)) (H.pow_mem hγ _) (γ ^ (m + 1))⁻¹ (H.inv_mem (H.pow_mem hγ _))
    rw [mul_inv_cancel, h1, hn] at e
    rw [zpow_negSucc]
    push_cast at e ⊢
    linear_combination -e

theorem isHom_proportional_on_cyc₂ {H H0 : Subgroup F} {l l0 : F → ℤ_[p]} (hl : IsHom p H l) (hl0 : IsHom p H0 l0)
    {γ : F} (h1 : Cyc γ ≤ H) (h2 : Cyc γ ≤ H0) : ∀ x ∈ Cyc γ, l x * l0 γ = l0 x * l γ := by
  have hs : ((Subgroup.zpowers γ : Subgroup F) : Set F) ⊆ (Cyc γ : Set F) :=
    Subgroup.le_topologicalClosure _
  have hts : (Cyc γ : Set F) ⊆ closure (Subgroup.zpowers γ : Set F) := by
    rw [Cyc, Subgroup.topologicalClosure_coe]
  have hγH : γ ∈ H := h1 (cyc_self γ)
  have hγH0 : γ ∈ H0 := h2 (cyc_self γ)
  have heq : Set.EqOn (fun x => l x * l0 γ) (fun x => l0 x * l γ) (Subgroup.zpowers γ : Set F) := by
    rintro x ⟨n, rfl⟩
    show l (γ ^ n) * l0 γ = l0 (γ ^ n) * l γ
    rw [isHom_zpow₂ p hl hγH, isHom_zpow₂ p hl0 hγH0]
    ring
  intro x hx
  exact heq.of_subset_closure ((hl.1.mono h1).mul continuousOn_const)
    ((hl0.1.mono h2).mul continuousOn_const) hs hts hx

theorem norm_hom_le_of_mem_cyc {H0 : Subgroup F} {l0 : F → ℤ_[p]} (hl0 : IsHom p H0 l0) {y : F}
    (h2 : Cyc y ≤ H0) : ∀ x ∈ Cyc y, ‖l0 x‖ ≤ ‖l0 y‖ := by
  have hC : IsClosed ((Cyc y : Subgroup F) : Set F) := Subgroup.isClosed_topologicalClosure _
  have hcl := (hl0.1.mono h2).norm.preimage_isClosed_of_isClosed hC
    (isClosed_Iic (a := ‖l0 y‖))
  have hsub : ((Subgroup.zpowers y : Subgroup F) : Set F) ⊆
      (Cyc y : Set F) ∩ (fun x => ‖l0 x‖) ⁻¹' Set.Iic ‖l0 y‖ := by
    rintro x ⟨n, rfl⟩
    refine ⟨Subgroup.le_topologicalClosure _ ⟨n, rfl⟩, ?_⟩
    show ‖l0 (y ^ n)‖ ≤ ‖l0 y‖
    rw [isHom_zpow₂ p hl0 (h2 (cyc_self y)), norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  intro x hx
  have hts : (Cyc y : Set F) ⊆ closure (Subgroup.zpowers y : Set F) := by
    rw [Cyc, Subgroup.topologicalClosure_coe]
  exact (closure_minimal hsub hcl (hts hx)).2
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
