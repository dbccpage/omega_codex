import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TargetSmoothness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.RankInduction₂.Summands₂ ArtinSoluble ArtinSoluble.CA Gal IsLocalRing

section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n c k : ℕ} {R R' : Type} [CommRing R] [CommRing R']

omit [CommRing R] [CommRing R'] in
theorem loc_map_map (P : Loc F n R) (f : R → R') {R'' : Type} (g : R' → R'') : (P.map f).map g = P.map (g ∘ f) := rfl

theorem loc_sub_map (f : R →+* R') [IsLocalHom f] (P : Loc F n R) : (P.sub c k).map f = (P.map f).sub c k :=
  Loc.ext rfl rfl (map_blockParameter f _) (funext₂ fun _ _ => map_submatrixElement f _)

theorem loc_sub_mem [IsLocalRing R] {P : Loc F n R} (m : ∀ a, P.co a ∈ maximalIdeal R) (h : c + k ≤ n) (a) :
    (P.sub c k).co a ∈ maximalIdeal R := by
  simp only [← residue_eq_zero_iff, ← Rep.loc_co_map] at m ⊢
  have o (n) : ElementCoordinate.of (fun _ : ElementCoordinate n => (0 : ResidueField R)) = 1 := by ext <;> simp [ElementCoordinate.of]
  have v (a : ElementCoordinate k) : a.val (1 : El k (ResidueField R)) = 0 := by rw [← o, Rep.val_of]
  rw [loc_sub_map, ← Rep.loc_of_co (P.map _), funext m]
  rcases a with (_ | _) | _ | _ <;>
    simp [Loc.co, Par.co, Loc.of, Par.of, Loc.sub, Par.sub, o, submatrixElement_one h, v, blockParameter_eq h]

theorem isLoc_sub [IsLocalRing R] {P : Loc F n R} (s : IsLoc P) (m : ∀ a, P.co a ∈ maximalIdeal R) (h : c + k ≤ n)
    (z : Ends c k P.t) : IsLoc (P.sub c k) where
  chr v _ := s.chr v _
  comp v := isHom_sub (s.comp v) (fun g a => m (.c v g a)) h z
  tors v g a := z.tors h (s.tors v g a)
end

theorem val_eq_edge_of_mem_ends {n : ℕ} (C : Cut n) (j : Fin n) (hj : j.1 ∈ ends C.c C.k) : j.1 = C.edge := by
  have := j.2
  obtain ⟨k, k', _ | _, e⟩ := C <;> simp only [ends, Cut.c, Cut.edge, Set.mem_ofPred_eq, cond_false, cond_true] at hj ⊢ <;> omega

theorem ends_other {n : ℕ} (C : Cut n) (j : Fin n) (hj : j.1 ∈ ends C.c' C.k') : j.1 = C.edge := by
  have := j.2
  obtain ⟨k, k', _ | _, e⟩ := C <;> simp only [ends, Cut.c', Cut.edge, Set.mem_ofPred_eq, cond_false, cond_true] at hj ⊢ <;> omega

end ArtinAllFieldsProofs.TargetSmoothness
