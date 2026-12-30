import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.Circle
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.ProjectiveLine
noncomputable section
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness
open Function Set
open scoped unitInterval

variable (b : K (ComplexProjectiveSpace (Fin 2)))

def bottMap (X : Type) [TopologicalSpace X] : K X × K X →+ K (X × ComplexProjectiveSpace (Fin 2)) :=
  .mk' (fun x => pull .fst x.1 + pull .fst x.2 * pull .snd b) fun x y => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring

variable (hb : ∀ X : CompHaus.{0}, Bijective (bottMap b X))
include hb

theorem exists_reduced : ∃ e : ∀ X : CompHaus.{0}, RelativeKTheory.H (range (slice X pole)) ≃+ K X,
    ∀ (X Y : CompHaus.{0}) (f : C(X, Y)) r, e X (RelativeKTheory.map _ _ _ (mapsTo_slice f pole) r) = pull f (e Y r) := by
  have := compact_line
  have key (X : CompHaus.{0}) : ∃ e : RelativeKTheory.H (range (slice X pole)) ≃+ K X, ∀ r x, bottMap b X x = fg r → e r = x.2 := by
    let ε := AddEquiv.ofBijective _ (hb X)
    let φ : RelativeKTheory.H (range (slice X pole)) →+ K X := (AddMonoidHom.snd _ _).comp (ε.symm.toAddMonoidHom.comp fg)
    have hφ r x (h : bottMap b X x = fg r) : φ r = x.2 := congrArg Prod.snd (ε.symm_apply_eq.2 h.symm)
    have hs x : pull (slice X pole) (bottMap b X x) = x.1 + x.2 * pull (slice X pole) (pull .snd b) := by
      simp [bottMap, pull_cancel (slice X pole) .fst fun _ => rfl]
    refine ⟨.ofBijective φ ⟨(injective_iff_map_eq_zero _).2 fun r h => ?_, fun x => ?_⟩, hφ⟩
    · obtain ⟨x, hx⟩ := (hb X).2 (fg r)
      rw [hφ r x hx] at h
      obtain rfl : x = 0 := Prod.ext (by simpa [hx, pull_fg, h] using (hs x).symm) h
      exact fg_inj (slice X pole) .fst (fun _ => rfl) (by simp [← hx])
    · obtain ⟨r, hr⟩ := exists_fg (slice X pole) (fun _ _ => congrArg Prod.fst)
        (bottMap b X (-(x * pull (slice X pole) (pull .snd b)), x)) (by simp [hs])
      exact ⟨r, hφ r _ hr.symm⟩
  choose e he using key
  refine ⟨e, fun X Y f r => ?_⟩
  obtain ⟨x, hx⟩ := (hb Y).2 (fg r)
  rw [he Y r x hx]
  refine he X _ (pull f x.1, pull f x.2) ?_
  rw [fg_map, ← hx]
  simp only [bottMap, AddMonoidHom.mk'_apply, map_add, map_mul, pull_pull']
  rfl

theorem nonempty_link : Nonempty (Link RelativeKTheory RelativeKTheory.loop) := by
  have := compact_line
  obtain ⟨e, he⟩ := exists_reduced b hb
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ∀ X : CompHaus.{0}, RelativeKTheory.H (range (slice X pole)) ≃+ RelativeKTheory.loop.loop.Abs X,
      ∀ (X Y : CompHaus.{0}) (f : C(X, Y)) r, ρ X (RelativeKTheory.map _ _ _ (mapsTo_slice f pole) r) = RelativeKTheory.loop.loop.out f (ρ Y r) := by
    obtain ⟨q, h1, h2, h3⟩ := exists_square
    let m (X : CompHaus.{0}) : C(I × I × X, X × ComplexProjectiveSpace (Fin 2)) := ⟨fun z => (z.2.2, q (z.1, z.2.1)), by fun_prop⟩
    have hm (X : CompHaus.{0}) z : m X z ∈ range (slice X pole) ↔ z ∈ bd (bd ∅) := by rw [mem_slice]; simp [m, h1, bd]
    have hM X : MapsTo (m X) (bd (bd ∅)) (range (slice X pole)) := fun z => (hm X z).2
    have hr X : Bijective (RelativeKTheory.map _ _ _ (hM X)) := by
      refine RelativeKTheory.excision ⟨(isCompact_range (map_continuous _)).isClosed, fun z => (hm X z).1, fun x y h k => ?_, fun z h => ?_⟩
      · have := h2 (x.1, x.2.1) (y.1, y.2.1) (fun k => h ((hm X x).1 (mem_slice.2 k))) (congrArg (·.2) k)
        exact Prod.ext (congrArg (·.1) this :) (Prod.ext (congrArg (·.2) this) (congrArg (·.1) k))
      · obtain ⟨x, hx⟩ := h3 z.2 (mem_slice.not.1 h)
        exact ⟨(x.1, x.2, z.1), Prod.ext rfl hx⟩
    exact ⟨fun X => (AddEquiv.ofBijective _ (hr X) :), fun X Y f r =>
      RelativeKTheory.square (hf := hM X) (hg' := hM Y) (hf' := mapsTo_bd (mapsTo_bd (mapsTo_empty f ∅))) fun _ => rfl⟩
  refine ⟨RelativeKTheory.loop.link.transport (fun X => ((AddEquiv.ofBijective _ (fg_bij X)).trans (e X).symm).trans (ρ X)) fun X Y f y => ?_⟩
  simp only [AddEquiv.trans_apply, AddEquiv.ofBijective_apply]
  rw [← hρ, (ρ X).injective.eq_iff, AddEquiv.symm_apply_eq, he, AddEquiv.apply_symm_apply, fg_map]

theorem cohomology : Nonempty Cohomology := by
  obtain ⟨T, h0, hL, hp⟩ : ∃ T : ℤ → PairTheory, T 0 = RelativeKTheory ∧ (∀ i, Nonempty (Link (T i) (T (i + 1)))) ∧ ∀ i, T i = RelativeKTheory ∨ T i = RelativeKTheory.loop := by
    refine ⟨fun i => if Even i then RelativeKTheory else RelativeKTheory.loop, by simp, fun i => ?_, fun i => ite_eq_or_eq ..⟩
    by_cases h : Even i <;> simp only [Int.even_add_one, h, not_true, not_false_iff, if_true, if_false]
    exacts [nonempty_link b hb, ⟨RelativeKTheory.link⟩]
  obtain ⟨z, hz⟩ : ∃ z : ∀ X : CompHaus.{0}, (T 0).Abs X ≃+ K X,
      ∀ (X Y : CompHaus.{0}) (f : C(X, Y)) x, z X ((T 0).out f x) = pull f (z Y x) := by
    rw [h0]; exact ⟨fun X => .ofBijective _ (fg_bij X), fun _ _ f x => fg_map f ∅ ∅ _ x⟩
  exact ⟨{
    H i X := (T i).Abs X
    map i _ _ f := (T i).out f
    map_id i _ x := (T i).map_id x
    map_map i _ _ _ _ _ x := (T i).map_map x
    homotopic i _ _ _ _ h := AddMonoidHom.ext ((T i).homotopic h)
    empty i X _ := subsingleton_of_forall_eq 0 ((T i).eq_zero isEmptyElim)
    point i X _ := by
      obtain h | h := hp i <;> rw [h]
      · exact .of_surjective ((AddEquiv.ofBijective _ (fg_bij X)).symm.toAddMonoidHom.comp (Int.castAddHom _)).toIntLinearMap
          ((AddEquiv.ofBijective _ (fg_bij X)).symm.surjective.comp point'.2)
      · have : Subsingleton (RelativeKTheory.loop.Abs X) := subsingleton_of_forall_eq 0 <| loop_eq_zero fun x => by
          obtain ⟨n, hn⟩ := circle'.2 (pull ⟨fun s => ((default : X), s), by fun_prop⟩ x)
          refine ⟨n, ?_⟩
          rw [map_intCast, ← map_intCast (pull (.snd : C(X × Circle, Circle))), hn]
          exact pull_cancel _ _ (fun _ => Prod.ext (Subsingleton.elim _ _) rfl) x
        infer_instance
    δ s i := (hL i).some.δ s
    δ_natural s _ _ _ _ s' a b c d h1 h2 h3 i := (hL i).some.natural s s' a b c d h1 h2 h3
    exact₁ s i := (hL i).some.exact₁ s
    exact₂ s i := (hL i).some.exact₂ s
    exact₃ s i := (hL i).some.exact₃ s
    zero := z
    zero_natural := hz _ _ }⟩

end ArtinAllFields.ComplexKTheory.KTheoryExactness
