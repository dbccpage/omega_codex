import Gln.ArtinConjecture.GaloisFields.LFunctions.LineShift.PairAnalyticity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourShiftStep
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

lemma prod_pairs_split {J : Type} [Fintype J] [LinearOrder J] [DecidableEq J] [∀ a b : J, Decidable (a < b)]
    (bb : J) (F : J → J → ℂ) :
    ∏ a, ∏ b, (if a < b then F a b else 1) =
      (∏ a ∈ Finset.univ.erase bb, ∏ b ∈ Finset.univ.erase bb, (if a < b then F a b else 1)) *
        ∏ x ∈ Finset.univ.erase bb, (if x < bb then F x bb else F bb x) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bb)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bb)]
  have e : ∀ a ∈ Finset.univ.erase bb, ∏ b, (if a < b then F a b else 1) =
      (if a < bb then F a bb else 1) * ∏ b ∈ Finset.univ.erase bb, (if a < b then F a b else 1) :=
    fun a _ => (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ bb)).symm
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib]
  have e2 : ∏ x ∈ Finset.univ.erase bb, (if x < bb then F x bb else F bb x) =
      (∏ x ∈ Finset.univ.erase bb, (if bb < x then F bb x else 1)) *
        ∏ x ∈ Finset.univ.erase bb, (if x < bb then F x bb else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x hx
    have hx' : x ≠ bb := Finset.ne_of_mem_erase hx
    rcases lt_or_gt_of_ne hx' with h | h
    · simp [h, not_lt.2 h.le]
    · simp [h, not_lt.2 h.le]
  rw [e2]
  simp only [lt_irrefl, if_false, one_mul]
  ring

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

lemma listRank_members_eq_kindRank₂ (ξ : KindPoint B) : rkL (kindPointMembers ξ) = kindRank ξ.1 := by
  obtain ⟨κ, s⟩ := ξ
  cases κ with
  | inl π => simp [rkL, kindPointMembers, kindRank]
  | inr p => obtain ⟨π, π', z⟩ := p; simp [rkL, kindPointMembers, kindRank]

lemma listRank_flatMap_members_eq_sum (l : List (KindPoint B)) : rkL (l.flatMap kindPointMembers) = (l.map fun ξ => kindRank ξ.1).sum := by
  induction l with
  | nil => simp [rkL]
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, ← listRank_members_eq_kindRank₂]
    simp [rkL, List.map_append, List.sum_append]

variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}

lemma sort_perm (bb : Fr mt) (f g : Fr mt → KindPoint B) (hfg : ∀ a, a ≠ bb → f a = g a) :
    List.Perm (((Finset.univ.sort).map f).flatMap kindPointMembers) (kindPointMembers (f bb) ++ (((Finset.univ.erase bb).sort).map g).flatMap kindPointMembers) := by
  have hp : List.Perm (Finset.univ.sort : List (Fr mt)) (bb :: (Finset.univ.erase bb).sort) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
    · refine List.nodup_cons.2 ⟨?_, Finset.sort_nodup _ _⟩
      simp [Finset.mem_sort]
    · ext a; simp
  have h2 := (hp.map f).flatMap (f := kindPointMembers) (g := kindPointMembers) (fun _ _ => List.Perm.refl _)
  refine h2.trans ?_
  rw [List.map_cons, List.flatMap_cons]
  have : ((Finset.univ.erase bb).sort).map f = ((Finset.univ.erase bb).sort).map g := by
    apply List.map_congr_left
    intro a ha
    exact hfg a (by simpa [Finset.mem_sort] using ha)
  rw [this]

lemma rk_total (hPM : IsReachedMatchingState W c i M π S mt) : ∑ a : Fr mt, kindRank (kindOf W c i π mt a) ≤ ∑ j, B.rank (π j) := by
  have hsplit : ∀ a : Fr mt, kindRank (kindOf W c i π mt a) ≤
      B.rank (π a.1) + ∑ j ∈ Finset.univ.filter (fun j => mt j = some a.1), B.rank (π j) := by
    intro a
    rcases kind_cases W c i hPM a with ⟨hk, _⟩ | ⟨b', z, hb', _, _, hk⟩
    · rw [hk]; simp [kindRank]
    · rw [hk]; simp only [kindRank]
      gcongr
      exact Finset.single_le_sum (f := fun j => B.rank (π j)) (fun _ _ => Nat.zero_le _)
        (by simp [hb'])
  refine le_trans (Finset.sum_le_sum fun a _ => hsplit a) ?_
  rw [Finset.sum_add_distrib]
  have e1 : ∑ a : Fr mt, B.rank (π a.1) = ∑ j ∈ Finset.univ.filter (fun j => mt j = none), B.rank (π j) :=
    (Finset.sum_subtype _ (by simp) (fun j => B.rank (π j))).symm
  have e2 : ∑ a : Fr mt, ∑ j ∈ Finset.univ.filter (fun j => mt j = some a.1), B.rank (π j) ≤
      ∑ a : Fin m, ∑ j ∈ Finset.univ.filter (fun j => mt j = some a), B.rank (π j) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j => mt j = none)) (by simp)
      (fun a => ∑ j ∈ Finset.univ.filter (fun j => mt j = some a), B.rank (π j))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have e3 : ∑ a : Fin m, ∑ j ∈ Finset.univ.filter (fun j => mt j = some a), B.rank (π j) =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ mt j = none), B.rank (π j) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases h : mt j with
    | none => simp
    | some a0 => simp [eq_comm]
  rw [e1]
  calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => mt j = none), B.rank (π j) +
        ∑ j ∈ Finset.univ.filter (fun j => ¬ mt j = none), B.rank (π j) := by
        gcongr; exact e3 ▸ e2
    _ = _ := Finset.sum_filter_add_sum_filter_not _ _ _

end ArtinGaloisProofs.ContourShiftStep
