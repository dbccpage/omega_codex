import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart05

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

theorem completionMap_of {G H : Type} [Group G] [Group H] (f : G →* H) (g : G) :
    Hat.map f (Hat.of g) = Hat.of (f g) := Hat.lift_of _ _

theorem completionMap_comp {G H L : Type} [Group G] [Group H] [Group L] (f : G →* H) (k : H →* L)
    (g : Hat G) : Hat.map k (Hat.map f g) = Hat.map (k.comp f) g :=
  congrFun (Hat.ext (f := fun g => Hat.map k (Hat.map f g))
    ((Hat.map k).continuous.comp (Hat.map f).continuous) (Hat.map (k.comp f)).continuous
    fun x => by simp only [completionMap_of]; exact (completionMap_of (k.comp f) x).symm) g

theorem completionMap_id {G : Type} [Group G] (g : Hat G) : Hat.map (MonoidHom.id G) g = g :=
  congrFun (Hat.ext (g := id) (Hat.map (MonoidHom.id G)).continuous continuous_id
    fun _ => completionMap_of _ _) g

theorem exists_conj_loop_iff_isConj (hFrP : FrP) {I : Type} [Finite I] (a : PlaneConfiguration I) {b x : PuncturedLine a} (γ : Path b b)
    {w : FreeGroup I} (h : IsConj w (fw a (discretePathClass γ))) (c : G (PuncturedLine a)) :
    (∃ t ∈ P b x, c = t * cls γ * t⁻¹) ↔ c ∈ P x x ∧ IsConj (Hat.of w) (Hat.map (fw a) c) := by
  have h' : IsConj (Hat.of w) (Hat.map (fw a) (cls γ)) := by
    rw [cls, completionMap_of]; exact MonoidHom.map_isConj _ h
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨P.mul (P.mul ht (cls_mem γ)) (P.inv ht), h'.trans (isConj_iff.2 ⟨Hat.map (fw a) t, ?_⟩)⟩
    rw [map_mul, map_mul, map_inv]
  · rintro ⟨hc, k⟩
    obtain ⟨s, e⟩ := isConj_iff.1 (h'.symm.trans k)
    obtain ⟨t, ht, rfl⟩ := (hFrP I a b x).surjOn (mem_univ s)
    refine ⟨t, ht, (hFrP I a x x).injOn hc (P.mul (P.mul ht (cls_mem γ)) (P.inv ht)) ?_⟩
    rw [map_mul, map_mul, map_inv, e]

theorem isCuspLoop_iff_isConj_generator (hFrP : FrP) (hFrV : FrV) {I : Type} [Finite I] (a : PlaneConfiguration I) (i : I) (x : PuncturedLine a)
    (c : G (PuncturedLine a)) :
    IsCuspLoop a i x c ↔ c ∈ P x x ∧ IsConj (Hat.of (FreeGroup.of i)) (Hat.map (fw a) c) := by
  have k : ∀ (b : PuncturedLine a) (γ : Path b b), (∀ k, k ≠ i → ‖b.1 - a.1 i‖ < ‖a.1 k - a.1 i‖) →
      Circ (a.1 i) γ → IsConj (FreeGroup.of i) (fw a (discretePathClass γ)) := fun b γ h1 h2 =>
    (hFrV I a _ b γ h2).1 i fun k => ⟨fun l => by_contra fun e => lt_asymm l (h1 k e), fun e => by
      rw [e, sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
      exact fun h => b.2 ⟨i, h.symm⟩⟩
  constructor
  · rintro ⟨b, γ, h1, h2, h⟩
    exact (exists_conj_loop_iff_isConj hFrP a γ (k b γ h1 h2) c).1 h
  · intro h
    obtain ⟨b, γ, h1, h2⟩ := exists_circ_around_point a i
    exact ⟨b, γ, h1, h2, (exists_conj_loop_iff_isConj hFrP a γ (k b γ h1 h2) c).2 h⟩

theorem isO_of_freeWord_eq_ordered_prod (hFrP : FrP) (hFrV : FrV) {I : Type} [Finite I] (a : PlaneConfiguration I) (x : PuncturedLine a)
    (c : G (PuncturedLine a)) (hc : c ∈ P x x) (h : Hat.map (fw a) c =
      Hat.of ((List.ofFn (rk (Finite.equivFin I) a).symm).map FreeGroup.of).prod) :
    IsO a x c := by
  obtain ⟨b, γ, h1, h2⟩ := exists_circ_enclosing_all a
  have k := (hFrV I a _ b γ h2).2.1 (by simpa using h1)
  have l : ∀ k, lx (a.1 k) < lx (0 + (‖b.1 - 0‖ : ℝ)) := fun k =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (by simpa using (Complex.re_le_norm _).trans_lt (h1 k)))
  simp only [xp, l, decide_true, List.filter_true] at k
  exact ⟨b, γ, h1, fun s => by simpa using h2 s, (exists_conj_loop_iff_isConj hFrP a γ k c).2 ⟨hc, h ▸ IsConj.refl _⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.T
