import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.OpenSubgroupSurface
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {V : Type} [MulAction F V]

def IsEquivariantVertexHomSystem (W : Subgroup F) (H : V → F → ℤ_[p]) : Prop :=
  (∀ v, IsHom p (stabilizer F v ⊓ W) (H v)) ∧
    ∀ u ∈ W, ∀ v, ∀ x ∈ stabilizer F v ⊓ W, H (u • v) (u * x * u⁻¹) = H v x

theorem additive_on_subgroup_apply_one {G : Type} [Group G] {S : Subgroup G} {l : G → ℤ_[p]}
    (hl : ∀ x ∈ S, ∀ y ∈ S, l (x * y) = l x + l y) : l 1 = 0 := by
  have e := hl 1 S.one_mem 1 S.one_mem
  rw [mul_one] at e
  linear_combination -e

theorem additive_on_subgroup_apply_conj {G : Type} [Group G] {S : Subgroup G} {l : G → ℤ_[p]}
    (hl : ∀ x ∈ S, ∀ y ∈ S, l (x * y) = l x + l y) {n a : G} (hn : n ∈ S) (ha : a ∈ S) :
    l (n * a * n⁻¹) = l a := by
  have h1 := additive_on_subgroup_apply_one p hl
  have e1 := hl (n * a) (S.mul_mem hn ha) n⁻¹ (S.inv_mem hn)
  have e2 := hl n hn a ha
  have e3 := hl n hn n⁻¹ (S.inv_mem hn)
  rw [mul_inv_cancel, h1] at e3
  rw [e1, e2]
  linear_combination -e3

theorem coe_mem_stabilizer_inf (W : Subgroup F) (v : V) (x : W) (hx : x ∈ stabilizer W v) :
    (x : F) ∈ stabilizer F v ⊓ W := ⟨hx, x.2⟩

theorem sys_fam {W : Subgroup F} {H : V → F → ℤ_[p]} (hH : IsEquivariantVertexHomSystem p W H) (v : V) :
    IsHom p (stabilizer W v) (fun x : W => H v x) := by
  refine ⟨(hH.1 v).1.comp continuous_subtype_val.continuousOn (fun x hx => coe_mem_stabilizer_inf W v x hx),
    fun x hx y hy => ?_⟩
  show H v ((x : F) * y) = _
  exact (hH.1 v).2 _ (coe_mem_stabilizer_inf W v x hx) _ (coe_mem_stabilizer_inf W v y hy)

theorem sys_eval {W : Subgroup F} {H : V → F → ℤ_[p]} (hH : IsEquivariantVertexHomSystem p W H) (v : V) (x : F)
    (hxW : x ∈ W) (a : F) (ha : a ∈ stabilizer F (x • v) ⊓ W) :
    H (x • v) a = H v (x⁻¹ * a * x) := by
  have hm : x⁻¹ * a * x ∈ stabilizer F v ⊓ W := by
    refine ⟨show x⁻¹ * a * x ∈ stabilizer F v from ?_, W.mul_mem (W.mul_mem (W.inv_mem hxW) ha.2) hxW⟩
    have ha1 : a • x • v = x • v := ha.1
    rw [mem_stabilizer_iff, mul_smul, mul_smul, ha1, inv_smul_smul]
  have e := hH.2 x hxW v _ hm
  have e2 : x * (x⁻¹ * a * x) * x⁻¹ = a := by group
  rw [e2] at e
  exact e
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
