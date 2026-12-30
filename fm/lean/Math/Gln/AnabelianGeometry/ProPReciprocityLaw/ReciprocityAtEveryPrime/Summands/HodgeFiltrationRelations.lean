import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.PeriodFramesAndColumns
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.Relations

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Function ProP.Count ProP.Count.Relations
open Eigenforms.Summands (HasLineOrHyperplane exists_edgesHaveDegree)

theorem exists_conj_not_keeps {ι : ℂ ≃+* ℂ_[2]} {κ : ℂ ≃+* ℂ_[3]} {g n r : ℕ} {Ω : Mat g ℂ} {M : Monodromy 3 Ω n}
    {f : ℕ → Mat (g + g) ℂ} {τ : ℂ ≃+* ℂ} {V : Type} [Finite V] {R : V → Summand Ω r} {i : V → Fin (n + 1)} (hr : 3 ≤ r)
    (dense : M.IsDenseOn κ R i) (hf : AreFrames ∅ Ω τ n f) (columns : HasCrystallineColumns ι M f (Nat.card V)) :
    ∃ c : ℂ ≃+* ℂ, ∀ (W : Summand Ω r) (w : Fin (2 * r ^ 2 + 3) → V) (Z : Mat r ℂ), Injective w → (∀ x, R (w x) = W) →
      ¬HasLineOrHyperplane (decomposition ι) ((W.conj c).rep ι) → (∀ z : ℂ, Z ≠ z • 1) →
      ¬∀ x, (W.conj c).Keeps (f (i (w x))) Z ∧ ∃ X, ¬(W.conj c).Keeps (f (i (w x))) X := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨centre, hR, hc⟩ : ∃ centre : V → V, (∀ v, R (centre v) = R v) ∧ ∀ v w, R v = R w → centre v = centre w :=
    ⟨fun v => Set.rangeSplitting R ⟨R v, v, rfl⟩, fun v => Set.apply_rangeSplitting R _,
      fun v w h => congrArg _ (Subtype.ext h)⟩
  obtain ⟨P, b, entries, bound⟩ :=
    columns.2 {v // centre v ≠ v} (fun v => i (centre v)) (fun v => i v) (Finite.card_subtype_le _)
  obtain ⟨c, lower⟩ := Two.Count.columnsAreIndependent 3 κ g r n _ Ω M ∅ τ f V R i centre P _ hr (fun v => hc _ _ (hR v)) hR
    (by rwa [Finset.coe_empty]) columns.1 (fun v => (entries v).1) bound dense
  refine ⟨c, fun W w Z injective hw lines hZ keeps => ?_⟩
  let crystalline (v : V) := ¬HasLineOrHyperplane (decomposition ι) (((R v).conj c).rep ι)
  let centre' (v : Subtype crystalline) : Subtype crystalline := ⟨centre v, by simpa only [crystalline, hR] using v.2⟩
  let w' (x) : Subtype crystalline := ⟨w x, by simpa only [crystalline, hw] using lines⟩
  obtain ⟨t, ⟨T, card, hT⟩, upper⟩ := exists_edgesHaveDegree (fun v : Subtype crystalline => (R v).conj c) (fun v => i v)
    (centre := centre') (w := w') (o := centre' (w' 0)) (by omega) (fun v => by simp only [centre', hR]) hf
    (.of_comp (f := Subtype.val) injective) (fun x => Subtype.ext (hc _ _ ((hw x).trans (hw 0).symm))) hZ
    (fun x => by simpa only [w', hw] using (keeps x).1) fun x => by simpa only [w', hw] using (keeps x).2
  let rest : Finset {v // centre v ≠ v} := {v | ¬crystalline v}
  choose U cardU hU using fun v : {v // centre v ≠ v} =>
    Two.Count.Forest.exists_isProjOver_edge hf (i (centre v)).is_le (i v).is_le (entries v).2.1 ((R v).conj c)
  have low := lower (T ∪ rest.biUnion U) (Finset.empty_subset _) fun v => by
    by_cases h : crystalline v
    · obtain ⟨z, hz, k⟩ := hT ⟨v, h⟩ (mt Subtype.mk.inj v.2)
      rw [mul_assoc (f _), ← Matrix.mul_assoc (b v), (entries v).2.2 r _ h, Matrix.one_mul]
      exact ⟨z, hz, fun x y => mem_hull.1 (hull_mono (by grind) (mem_hull.2 (k x y)))⟩
    · obtain ⟨z, hz, k⟩ := hU v
      have : U v ⊆ rest.biUnion U := Finset.subset_biUnion_of_mem U (by simpa [rest])
      exact ⟨z, hz, fun x y => mem_hull.1 (hull_mono (by grind) (k x y))⟩
  have edges : Nat.card {v // centre v ≠ v} = Nat.card {v // centre' v ≠ v} + rest.card := by
    rw [← Nat.card_congr (Equiv.sumCompl fun v : {v // centre v ≠ v} => crystalline v), Nat.card_sum]
    refine congrArg₂ _ (Nat.card_congr ?_) (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
    exact ⟨fun v => ⟨⟨v.1, v.2⟩, mt Subtype.mk.inj v.1.2⟩, fun v => ⟨⟨v.1, fun h => v.2 (Subtype.ext h)⟩, v.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  grw [Finset.card_union_le, Finset.card_biUnion_le_card_mul rest U _ fun v _ => cardU v,
    edges, add_mul] at low
  omega

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
