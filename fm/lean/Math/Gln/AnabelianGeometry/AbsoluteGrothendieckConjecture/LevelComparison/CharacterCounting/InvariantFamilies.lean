import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.SubgroupFamily

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {F : Type} [Group F] {a b : ℕ} {N : Subgroup F}
theorem characterCount_key {S : Set (Subgroup F)} {V : Fin a → Subgroup F} (h : IsConjugacyRepresentatives S N V)
    (ha : ∀ s ∈ N, ∀ X ∈ S, cj s X ∈ S) {i i' : Fin a} {g g' : N} :
    cj (g : F) (V i) = cj (g' : F) (V i') ↔ i = i' ∧ g⁻¹ * g' ∈ (nz (V i)).subgroupOf N := by
  have k : g⁻¹ * g' ∈ (nz (V i)).subgroupOf N ↔ cj (g : F) (V i) = cj (g' : F) (V i) := by
    rw [Subgroup.mem_subgroupOf, mem_normaliser_iff_conj_eq, ← cj_eq_cj_iff (f := (g : F)), ← cj_mul_left, eq_comm]; simp
  refine ⟨fun e => ?_, by rintro ⟨rfl, e⟩; exact k.1 e⟩
  obtain rfl : i = i' := (h.2 _ (ha g g.2 _ (h.1 i))).unique ⟨g, g.2, rfl⟩ ⟨g', g'.2, e⟩
  exact ⟨rfl, k.2 e⟩
def GraphActionData.e1 (D : GraphActionData N a b) (V : Fin a → Subgroup F) (j : Fin b) : Subgroup F := cj (D.n1 j : F) (V (D.i1 j))
def GraphActionData.e2 (D : GraphActionData N a b) (V : Fin a → Subgroup F) (j : Fin b) : Subgroup F := cj (D.n2 j : F) (V (D.i2 j))
structure Sp (S T : Set (Subgroup F)) (V : Fin a → Subgroup F) (C : Fin b → Subgroup F) (D : GraphActionData N a b) : Prop where
  rv : IsConjugacyRepresentatives S N V
  rc : IsConjugacyRepresentatives T N C
  av : ∀ s ∈ N, ∀ X ∈ S, cj s X ∈ S
  ac : ∀ s ∈ N, ∀ X ∈ T, cj s X ∈ T
  st : ∀ i : Fin a, D.St i = (nz (V i)).subgroupOf N
  r : ∀ j : Fin b, D.R j = (nz (C j)).subgroupOf N
  ne : ∀ j : Fin b, D.e1 V j ≠ D.e2 V j
  l1 : ∀ j : Fin b, C j ≤ D.e1 V j
  l2 : ∀ j : Fin b, C j ≤ D.e2 V j
  un : ∀ j : Fin b, ∀ W ∈ S, C j ≤ W → W = D.e1 V j ∨ W = D.e2 V j
variable {S T : Set (Subgroup F)} {V : Fin a → Subgroup F} {C : Fin b → Subgroup F}
theorem exists_Dt_Sp_of_invariant_families (rv : IsConjugacyRepresentatives S N V) (rc : IsConjugacyRepresentatives T N C) (av : ∀ s ∈ N, ∀ X ∈ S, cj s X ∈ S) (ac : ∀ s ∈ N, ∀ X ∈ T, cj s X ∈ T)
    (h : ∀ X ∈ T, ∃ V1 ∈ S, ∃ V2 ∈ S, V1 ≠ V2 ∧ X ≤ V1 ∧ X ≤ V2 ∧ ∀ W ∈ S, X ≤ W → W = V1 ∨ W = V2) :
    ∃ D : GraphActionData N a b, Sp S T V C D := by
  choose V1 h1 V2 h2 h3 h4 h5 h6 using fun j : Fin b => h _ (rc.1 j)
  choose i1 n1 m1 e1 using fun j : Fin b => (rv.2 _ (h1 j)).exists
  choose i2 n2 m2 e2 using fun j : Fin b => (rv.2 _ (h2 j)).exists
  refine ⟨⟨_, _, i1, i2, fun j => ⟨n1 j, m1 j⟩, fun j => ⟨n2 j, m2 j⟩⟩, rv, rc, av, ac, fun _ => rfl, fun _ => rfl,
    ?_, ?_, ?_, ?_⟩ <;> simp only [GraphActionData.e1, GraphActionData.e2, ← e1, ← e2] <;> assumption
variable {D : GraphActionData N a b}
namespace Sp
variable (H : Sp S T V C D)
include H
theorem m1 (j : Fin b) : D.e1 V j ∈ S := H.av _ (D.n1 j).2 _ (H.rv.1 _)
theorem m2 (j : Fin b) : D.e2 V j ∈ S := H.av _ (D.n2 j).2 _ (H.rv.1 _)
theorem key {i i' : Fin a} {g g' : N} : cj (g : F) (V i) = cj (g' : F) (V i') ↔ i = i' ∧ g⁻¹ * g' ∈ D.St i := by
  rw [H.st]; exact characterCount_key H.rv H.av
theorem fx {j : Fin b} {t : N} : D.FixesEnds j t ↔ cj (t : F) (D.e1 V j) = D.e1 V j ∧ cj (t : F) (D.e2 V j) = D.e2 V j := by
  simp only [GraphActionData.e1, GraphActionData.e2, ← cj_mul_left, ← Subgroup.coe_mul, GraphActionData.FixesEnds, mul_assoc]
  rw [eq_comm, H.key, eq_comm (b := cj _ _), H.key]; simp
theorem swapsEnds_iff {j : Fin b} {t : N} : D.SwapsEnds j t ↔ cj (t : F) (D.e2 V j) = D.e1 V j ∧ cj (t : F) (D.e1 V j) = D.e2 V j := by
  simp only [GraphActionData.e1, GraphActionData.e2, ← cj_mul_left, ← Subgroup.coe_mul, GraphActionData.SwapsEnds, mul_assoc]
  rw [eq_comm (b := cj _ _), H.key, eq_comm (b := cj _ _), H.key]
  exact ⟨fun ⟨e, h1, h2⟩ => ⟨⟨e, h1⟩, e.symm, e ▸ h2⟩, fun ⟨⟨e, h1⟩, _, h2⟩ => ⟨e, h1, e ▸ h2⟩⟩
theorem mem_edgeStabiliser_iff_conj_eq {j : Fin b} {t : N} : t ∈ D.R j ↔ cj (t : F) (C j) = C j := by
  rw [H.r, Subgroup.mem_subgroupOf, mem_normaliser_iff_conj_eq]
theorem fixes_or_swaps {j : Fin b} {t : N} (ht : t ∈ D.R j) : D.FixesEnds j t ∨ D.SwapsEnds j t := by
  rw [H.fx, H.swapsEnds_iff]
  have e := H.mem_edgeStabiliser_iff_conj_eq.1 ht
  have k1 := H.un j _ (H.av t t.2 _ (H.m1 j)) (by rw [← e]; exact cj_le_cj_iff.2 (H.l1 j))
  have k2 := H.un j _ (H.av t t.2 _ (H.m2 j)) (by rw [← e]; exact cj_le_cj_iff.2 (H.l2 j))
  have k3 : cj (t : F) (D.e1 V j) ≠ cj (t : F) (D.e2 V j) := fun h => H.ne j (cj_eq_cj_iff.1 h)
  grind
theorem ends (j : Fin b) (g : N) {W : Subgroup F} (hW : W ∈ S) (h : cj (g : F) (C j) ≤ W) :
    W = cj (g : F) (D.e1 V j) ∨ W = cj (g : F) (D.e2 V j) := by
  rcases H.un j _ (H.av _ (N.inv_mem g.2) _ hW) (by rw [← cj_le_cj_iff (f := (g : F)), cj_cj_inv₂]; exact h) with e | e
  · left; rw [← e, cj_cj_inv₂]
  · right; rw [← e, cj_cj_inv₂]
theorem exists_eq_conj_vertex {W : Subgroup F} (hW : W ∈ S) : ∃ (i : Fin a) (g : N), W = cj (g : F) (V i) :=
  have ⟨i, g, hg, e⟩ := (H.rv.2 W hW).exists
  ⟨i, ⟨g, hg⟩, e⟩
theorem exc {W : Subgroup F} (hW : W ∈ T) : ∃ (j : Fin b) (g : N), W = cj (g : F) (C j) :=
  have ⟨i, g, hg, e⟩ := (H.rc.2 W hW).exists
  ⟨i, ⟨g, hg⟩, e⟩
theorem fn {Z : Type} [Nonempty Z] (f : Fin a → N → Z) (hf : ∀ (i : Fin a) (g : N), ∀ s ∈ D.St i, f i (g * s) = f i g) :
    ∃ f' : Subgroup F → Z, ∀ (i : Fin a) (g : N), f' (cj (g : F) (V i)) = f i g := by
  refine ⟨fun W => Classical.epsilon fun z => ∃ (i : Fin a) (g : N), W = cj (g : F) (V i) ∧ z = f i g, fun i g => ?_⟩
  obtain ⟨i', g', e, e'⟩ := Classical.epsilon_spec
    (p := fun z => ∃ (i' : Fin a) (g' : N), cj (g : F) (V i) = cj (g' : F) (V i') ∧ z = f i' g') ⟨_, i, g, rfl, rfl⟩
  obtain ⟨rfl, k⟩ := H.key.1 e
  refine e'.trans ?_
  rw [← hf i g _ k, mul_inv_cancel_left]
end Sp
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
