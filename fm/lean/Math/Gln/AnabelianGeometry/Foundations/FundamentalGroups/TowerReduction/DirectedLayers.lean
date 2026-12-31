import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.PrimePowerComposita

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def IsUnramifiedGaloisLExtension (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) (E : IntermediateField L A) : Prop :=
  FiniteDimensional L E ∧ IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧
    twUnramOff k L A S E

theorem towerLayersDirected_le {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} {E : IntermediateField L A}
    (h : IsUnramifiedGaloisLExtension k L A l S E) : E ≤ twT k L A l S :=
  le_iSup (fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E} => E.1) ⟨E, h⟩

theorem towerLayersDirected_bot {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} (hB : twBase k L A l) (S : Set (HPlace k L)) :
    IsUnramifiedGaloisLExtension k L A l S ⊥ :=
  ⟨inferInstance, inferInstance, ⟨0, by simp⟩,
    ((towerUnramifiedOutside_holds k L A l S hB).1 ⊥ bot_le inferInstance).1⟩

theorem towerLayersDirected_sup {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} (hB : twBase k L A l) (S : Set (HPlace k L))
    {E1 E2 : IntermediateField L A} (h1 : IsUnramifiedGaloisLExtension k L A l S E1)
    (h2 : IsUnramifiedGaloisLExtension k L A l S E2) : IsUnramifiedGaloisLExtension k L A l S (E1 ⊔ E2) := by
  obtain ⟨f1, g1, ⟨a, ha⟩, u1⟩ := h1
  obtain ⟨f2, g2, ⟨b, hb⟩, u2⟩ := h2
  haveI := f1
  haveI := f2
  haveI := g1
  haveI := g2
  obtain ⟨c, hc⟩ := exists_finrank_sup_eq_prime_pow hB.2.2.2.2.1 E1 E2 ha hb
  have hfin : FiniteDimensional L ↥(E1 ⊔ E2) := inferInstance
  have hgal : IsGalois L ↥(E1 ⊔ E2) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  exact ⟨hfin, hgal, ⟨c, hc⟩,
    ((towerUnramifiedOutside_holds k L A l S hB).1 _ (sup_le (towerLayersDirected_le ⟨f1, g1, ⟨a, ha⟩, u1⟩)
      (towerLayersDirected_le ⟨f2, g2, ⟨b, hb⟩, u2⟩)) hfin).1⟩

theorem towerLayersDirected_mem {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} (hB : twBase k L A l) (S : Set (HPlace k L)) {x : A}
    (hx : x ∈ twT k L A l S) : ∃ E, IsUnramifiedGaloisLExtension k L A l S E ∧ x ∈ E := by
  let ι := {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}
  have hne : Nonempty ι := ⟨⟨⊥, towerLayersDirected_bot hB S⟩⟩
  have hdir : Directed (· ≤ ·) (fun E : ι => E.1) := by
    rintro ⟨E1, h1⟩ ⟨E2, h2⟩
    exact ⟨⟨E1 ⊔ E2, towerLayersDirected_sup hB S h1 h2⟩, le_sup_left, le_sup_right⟩
  have h := hx
  unfold twT at h
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir] at h
  obtain ⟨E, hE⟩ := Set.mem_iUnion.1 h
  exact ⟨E.1, E.2, hE⟩

theorem towerLayersDirected_main : TowerLayersDirected := by
  intro k L A _ _ _ _ _ l hB S s
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨h1, h2, h3, h4⟩ := towerLayersDirected_bot hB S
    exact ⟨⊥, h1, h2, h3, h4, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x s _ ih =>
    intro hs
    obtain ⟨E, f0, g0, d0, u0, hsE⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    obtain ⟨E', hE', hxE'⟩ := towerLayersDirected_mem hB S (hs x (Finset.mem_insert_self x s))
    obtain ⟨h1, h2, h3, h4⟩ := towerLayersDirected_sup hB S ⟨f0, g0, d0, u0⟩ hE'
    refine ⟨E ⊔ E', h1, h2, h3, h4, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (le_sup_right : E' ≤ E ⊔ E') hxE'
    · exact (le_sup_left : E ≤ E ⊔ E') (hsE y hy)

end G
end PadicSections
