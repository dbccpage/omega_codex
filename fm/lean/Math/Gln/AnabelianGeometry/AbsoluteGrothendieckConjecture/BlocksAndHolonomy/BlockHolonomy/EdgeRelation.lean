import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower.Holo
open Pointwise

section
variable {G X Ω : Type} [Group G] [MulAction G X] [MulAction G Ω] (ed : X → Ω → Prop)

def ho_R (x x' : X) : Prop := ∃ y, ed x y ∧ ed x' y

def edgeBlock (x : X) : Set X := {z | Relation.EqvGen (ho_R ed) x z}

theorem mem_edgeBlock_self (x : X) : x ∈ edgeBlock ed x := Relation.EqvGen.refl x

theorem isUnionOfBlocks_edgeBlock (x : X) : IsUnionOfBlocks ed (edgeBlock ed x) := by
  intro z hz z' y h1 h2
  exact Relation.EqvGen.trans _ _ _ hz (Relation.EqvGen.rel _ _ ⟨y, h1, h2⟩)

theorem edgeBlock_eq_of_mem {x z : X} (h : z ∈ edgeBlock ed x) : edgeBlock ed z = edgeBlock ed x := by
  ext w; constructor
  · intro hw; exact Relation.EqvGen.trans _ _ _ h hw
  · intro hw; exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hw

theorem edgeBlock_subset_of_isUnionOfBlocks {S : Set X} (hS : IsUnionOfBlocks ed S) {x : X} (hx : x ∈ S) : edgeBlock ed x ⊆ S := by
  have key : ∀ a b, Relation.EqvGen (ho_R ed) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b h
    induction h with
    | rel a b hr =>
      obtain ⟨y, h1, h2⟩ := hr
      exact ⟨fun ha => hS a ha b y h1 h2, fun hb => hS b hb a y h2 h1⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  intro z hz; exact (key x z hz).1 hx

theorem ho_eqv_smul (hinv : ∀ (g : G) x y, ed (g • x) (g • y) ↔ ed x y) (g : G) {a b : X}
    (h : Relation.EqvGen (ho_R ed) a b) : Relation.EqvGen (ho_R ed) (g • a) (g • b) := by
  induction h with
  | rel a b hr =>
    obtain ⟨y, h1, h2⟩ := hr
    exact .rel _ _ ⟨g • y, (hinv g a y).2 h1, (hinv g b y).2 h2⟩
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem image_smul_edgeBlock (hinv : ∀ (g : G) x y, ed (g • x) (g • y) ↔ ed x y) (g : G) (x : X) :
    (fun z => g • z) '' edgeBlock ed x = edgeBlock ed (g • x) := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact ho_eqv_smul ed hinv g hz
  · intro hw
    refine ⟨g⁻¹ • w, ?_, by simp⟩
    have := ho_eqv_smul ed hinv g⁻¹ hw
    rw [inv_smul_smul] at this
    exact this

theorem ho_cl_empty : IsUnionOfBlocks ed (∅ : Set X) := by
  intro x hx; simp at hx

theorem ho_nu_empty (ν : Set X → ℕ)
    (hadd : ∀ S S', IsUnionOfBlocks ed S → IsUnionOfBlocks ed S' → Disjoint S S' → ν (S ∪ S') = ν S + ν S') : ν ∅ = 0 := by
  have := hadd ∅ ∅ (ho_cl_empty ed) (ho_cl_empty ed) (Set.empty_disjoint ∅)
  rw [Set.union_self] at this; omega

theorem ho_cl_biUnion (F : Finset (Set X)) (hF : ∀ t ∈ F, IsUnionOfBlocks ed t) : IsUnionOfBlocks ed (⋃ t ∈ F, t) := by
  intro x hx x' y h1 h2
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨t, ht, hxt⟩ := hx
  exact ⟨t, ht, hF t ht x hxt x' y h1 h2⟩

theorem ho_nu_sum (ν : Set X → ℕ)
    (hadd : ∀ S S', IsUnionOfBlocks ed S → IsUnionOfBlocks ed S' → Disjoint S S' → ν (S ∪ S') = ν S + ν S') (v : ℕ)
    (F : Finset (Set X)) (hF : ∀ t ∈ F, IsUnionOfBlocks ed t ∧ ν t = v)
    (hd : ∀ t ∈ F, ∀ t' ∈ F, t ≠ t' → Disjoint t t') : ν (⋃ t ∈ F, t) = F.card * v := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [ho_nu_empty ed ν hadd]
  | insert a F ha ih =>
    have hF' : ∀ t ∈ F, IsUnionOfBlocks ed t ∧ ν t = v := fun t ht => hF t (Finset.mem_insert_of_mem ht)
    have hd' : ∀ t ∈ F, ∀ t' ∈ F, t ≠ t' → Disjoint t t' := fun t ht t' ht' hne =>
      hd t (Finset.mem_insert_of_mem ht) t' (Finset.mem_insert_of_mem ht') hne
    have hdis : Disjoint a (⋃ t ∈ F, t) := by
      refine Set.disjoint_left.2 (fun z hz hz' => ?_)
      simp only [Set.mem_iUnion] at hz'
      obtain ⟨t, ht, hzt⟩ := hz'
      exact Set.disjoint_left.1 (hd a (Finset.mem_insert_self a F) t (Finset.mem_insert_of_mem ht)
        (by rintro rfl; exact ha ht)) hz hzt
    rw [Finset.set_biUnion_insert, hadd _ _ (hF a (Finset.mem_insert_self a F)).1
      (ho_cl_biUnion ed F (fun t ht => (hF' t ht).1)) hdis, ih hF' hd',
      (hF a (Finset.mem_insert_self a F)).2, Finset.card_insert_of_notMem ha]
    ring

end
end AbsoluteGrothendieck.HolonomyTower.Holo
