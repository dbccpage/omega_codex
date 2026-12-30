import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart06

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

private theorem drop {I G : Type} [Group G] (f : I → G) (p : I → Prop) (h : ∀ i, ¬ p i → f i = 1)
    (L : List I) : ((L.filter fun i => p i).map f).prod = (L.map f).prod := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases c : p i
    · simp [c, ih]
    · simp [c, ih, h i c]

private theorem lift_extend_word_eq_word_forget {I J : Type} [Finite I] [Finite J] (j : J ↪ I) (a : PlaneConfiguration I) (z : ℂ) :
    FreeGroup.lift (Function.extend j FreeGroup.of 1) (xp a z) = xp (forgetConfiguration j a) z := by
  obtain ⟨L, m, s, e⟩ := exists_sorted_list_prefixWord a
  obtain ⟨K, m', s', e'⟩ := exists_sorted_list_prefixWord (forgetConfiguration j a)
  have nd : ∀ {M : List I}, M.Pairwise (fun i k => lx (a.1 i) < lx (a.1 k)) → M.Nodup :=
    fun h => h.imp fun g e => by subst e; exact lt_irrefl _ g
  have s1 := (s.filter fun i => lx (a.1 i) < lx z).filter fun i => i ∈ range j
  have s2 : ((K.filter fun i => lx ((forgetConfiguration j a).1 i) < lx z).map j).Pairwise
      (fun i k => lx (a.1 i) < lx (a.1 k)) := List.pairwise_map.2 (s'.filter _)
  have q := List.Perm.eq_of_pairwise (fun _ _ _ _ g g' => (g.not_gt g').elim) s1 s2
    ((List.perm_ext_iff_of_nodup (nd s1) (nd s2)).2 fun i => by
      simp only [List.mem_filter, List.mem_map, m, m', true_and, decide_eq_true_eq]
      exact ⟨fun ⟨h, k, hk⟩ => ⟨k, by subst hk; exact h, hk⟩,
        fun ⟨k, h, hk⟩ => ⟨by subst hk; exact h, k, hk⟩⟩)
  rw [e, e', map_list_prod, List.map_map, ← drop _ (· ∈ range j), q, List.map_map]
  · congr 2
    funext k
    simp [j.injective.extend_apply]
  · intro i hi
    simp [Function.extend_apply' _ _ _ hi]

theorem fibre_free_forget_of (hHolNat : HolNat) (hFrC : FrC) (hHol : Hol) :
    FreenessFact1 := by
  intro I J _ _ j a
  have H := hHolNat _ _ _ _ (auxCountIdentity a) (auxCountIdentity (forgetConfiguration j a)) (fw a) (fw (forgetConfiguration j a)) (fill j a)
    (FreeGroup.lift (Function.extend j FreeGroup.of 1)) (fun _ => 1)
    (hHol _ _ _ (hFrC I a)) (hHol _ _ _ (hFrC J _)) (fun p => Eventually.of_forall fun q => by
      change (if lx q.1 < lx p.1 then (xp (forgetConfiguration j a) q.1)⁻¹ * xp (forgetConfiguration j a) p.1 else 1) = _
      unfold auxCountIdentity
      split_ifs
      · rw [map_mul, map_inv, lift_extend_word_eq_word_forget, lift_extend_word_eq_word_forget]; simp
      · simp)
  refine PresentedGroup.ext (rels := pRel _) fun g => ?_
  have := H _ _ _ ⟨g.2.2, rfl⟩
  rw [one_mul, inv_one, mul_one] at this
  exact this

end PadicSections.GrothendieckTeichmullerTheory.T
