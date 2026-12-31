import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.Basic
namespace AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {G : Subgroup F} {n : ℕ}
  (cf : Fin n → F) (hcf : ∀ e, cf e ∈ G) (ε : Fin n → ℤ_[p]ˣ)
  (E : Fin n → Multiplicative ℤ_[p] →* G) (hEc : ∀ e, Continuous (E e))
  (hE1 : ∀ e, E e (Multiplicative.ofAdd 1) = ⟨cf e, hcf e⟩)
include hEc hE1

theorem sum_hom_edge_padic_pow_eq_zero (hREL : ∀ l, IsHom p G l → ∑ e, (ε e : ℤ_[p]) * l (cf e) = 0) :
    ∀ l, IsHom p (⊤ : Subgroup G) l → ∑ e, l (E e (Multiplicative.ofAdd (ε e : ℤ_[p]))) = 0 := by
  intro l hl
  have hc : Continuous l := by
    have := hl.1
    rwa [Subgroup.coe_top, continuousOn_univ] at this
  have hadd : ∀ a b : G, l (a * b) = l a + l b := fun a b =>
    hl.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _)
  calc ∑ e, l (E e (Multiplicative.ofAdd (ε e : ℤ_[p])))
      = ∑ e, (ε e : ℤ_[p]) * extendByZeroFromSubgroup G l (cf e) := Finset.sum_congr rfl fun e _ => by
        rw [hom_padicPow_eq_mul p (E e) (hEc e) l hc hadd, hE1 e]
        exact congrArg _ (extendByZeroFromSubgroup_coe G l ⟨cf e, hcf e⟩).symm
    _ = 0 := hREL _ (ext_isHom p G l hl)

theorem modP_character_edge_padic_pow (l : G → ZMod p) (hl : ∀ a b, l (a * b) = l a + l b) (e : Fin n) :
    l (E e (Multiplicative.ofAdd (ε e : ℤ_[p]))) = PadicInt.toZMod (ε e : ℤ_[p]) * l ⟨cf e, hcf e⟩ := by
  rw [hom_fp p (E e) l hl, hE1 e]

theorem edge_relation_modP_of_padic [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {R : ℕ}
    (v : Fin R → (⊤ : Subgroup G)) (hv : FreeSys p ⊤ R v)
    (hREL : ∀ l, IsHom p G l → ∑ e, (ε e : ℤ_[p]) * l (cf e) = 0) :
    ∀ h : F → ZMod p, isLocallyConstantHomZMod p G h → ∑ e, PadicInt.toZMod (ε e : ℤ_[p]) * h (cf e) = 0 := by
  intro h hh
  set y : Fin n → G := fun e => E e (Multiplicative.ofAdd (ε e : ℤ_[p]))
  have hw : ∀ l, IsHom p (⊤ : Subgroup G) l → l (List.ofFn y).prod = 0 := by
    intro l hl
    rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_add_prod l (fun a b => hl.2 a (Subgroup.mem_top _) b (Subgroup.mem_top _))]
    exact sum_hom_edge_padic_pow_eq_zero p cf hcf ε E hEc hE1 hREL l hl
  have hres := restrict_mem_modPHom p G h hh
  have h0 := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_ab_H p _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_free_of_sys p v hv) _ hw (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_abP p) _ hres
  rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_add_prod (fun z : G => h z) hres.2] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact (modP_character_edge_padic_pow p cf hcf ε E hEc hE1 (fun z : G => h z) hres.2 e).symm
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
