import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.PairProduct
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.ContourWeightMass (Gd IsZeroInRegion ee qq)

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma listRank_flatMap_members (l : List (KindPoint B)) : rkL (l.flatMap kindPointMembers) = (l.map fun ξ => kindRank ξ.1).sum := by
  induction l with
  | nil => simp [rkL]
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    unfold rkL
    rw [List.map_append, List.sum_append]
    congr 1
    obtain ⟨κ, s⟩ := x
    cases κ with
    | inl π => simp [kindPointMembers, kindRank]
    | inr p => obtain ⟨p, p', w⟩ := p; simp [kindPointMembers, kindRank]

lemma sum_sort {α : Type*} [Fintype α] [LinearOrder α] (f : α → ℕ) :
    ((Finset.univ.sort).map f).sum = ∑ a, f a := by
  have e : (Finset.univ : Finset α).val = ((Finset.univ.sort (fun a b : α => a ≤ b) : List α) : Multiset α) :=
    (Finset.sort_eq _ _).symm
  show _ = ((Finset.univ : Finset α).val.map f).sum
  rw [e, Multiset.map_coe, Multiset.sum_coe]

lemma rk_free {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) (M : Set B.Form)
    (hm : Matching W c i M π mt) :
    ∑ a : Fr mt, kindRank (kindOf W c i π mt a) ≤ ∑ j, B.rank (π j) := by
  set P : Fr mt → Prop := fun a => ∃ x : Fin m × ℂ, mt x.1 = some a.1 ∧ Couple W c i (π a.1) (π x.1) x.2
  set bf : Fr mt → Fin m := fun a => if h : P a then h.choose.1 else a.1
  have e1 : ∀ a, kindRank (kindOf W c i π mt a) = B.rank (π a.1) + if P a then B.rank (π (bf a)) else 0 := by
    intro a
    simp only [kindOf, bf]
    by_cases h : P a
    · rw [dif_pos h, if_pos h, dif_pos h]; rfl
    · rw [dif_neg h, if_neg h]; simp [kindRank]
  simp only [e1, Finset.sum_add_distrib]
  have s1 : ∑ a : Fr mt, B.rank (π a.1) = ∑ j ∈ Finset.univ.filter (fun j => mt j = none), B.rank (π j) := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun j => mt j = none)) (p := fun j => mt j = none)
      (by simp)]
  have s2 : ∑ a : Fr mt, (if P a then B.rank (π (bf a)) else 0) ≤
      ∑ j ∈ Finset.univ.filter (fun j => ¬ mt j = none), B.rank (π j) := by
    rw [← Finset.sum_filter]
    have inj : Set.InjOn bf (Finset.univ.filter P : Finset (Fr mt)) := by
      intro a ha a' ha' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
      have h1 := ha.choose_spec.1
      have h2 := ha'.choose_spec.1
      simp only [bf, dif_pos ha, dif_pos ha'] at e
      rw [e, h2] at h1
      exact Subtype.ext (Option.some_injective _ h1).symm
    rw [← Finset.sum_image (f := fun j => B.rank (π j)) inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro j hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨a, ha, rfl⟩ := hj
    simp only [bf, dif_pos ha]
    rw [ha.choose_spec.1]; simp
  rw [s1]
  calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => mt j = none), B.rank (π j) +
        ∑ j ∈ Finset.univ.filter (fun j => ¬ mt j = none), B.rank (π j) := by omega
    _ = _ := Finset.sum_filter_add_sum_filter_not _ _ _

lemma kind_cases {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
    {mt : Fin m → Option (Fin m)} (hM : Choice W c i M) (hP : IsReachedMatchingState W c i M π S mt) (a : Fr mt) :
    kindOf W c i π mt a = .inl (π a.1) ∨
      ∃ p' w, kindOf W c i π mt a = .inr (π a.1, p', w) ∧ Couple W c i (π a.1) p' w ∧ p' ∈ M ∧
        a.1 ∉ S := by
  unfold kindOf
  split_ifs with h
  · right
    have hc := h.choose_spec.2
    have hm := (hP.1.1 _ _ h.choose_spec.1).1
    refine ⟨_, _, rfl, hc, hm, fun hS => ?_⟩
    exact (hM.1 _ _ _ hc).1 (hP.2.1 _ hS) hm
  · left; rfl


section pts
variable {M : Set B.Form} {Φ : List (Ptc B) → ℂ} {b : ℝ} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
  {mt : Fin m → Option (Fin m)} {q : Fr mt}

lemma y_q (t : OtherUnmatchedIndex q → ℝ) (s : ℂ) : Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t)) q s q = s := by
  simp

lemma update_xs_apply_of_ne (t : OtherUnmatchedIndex q → ℝ) (s : ℂ) (a : Fr mt) (h : a ≠ q) :
    Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t)) q s a =
      ((W.ι i + (if a.1 ∈ S then dl W i else 0) : ℝ) : ℂ) + (t ⟨a, h⟩ : ℝ) * I := by
  rw [Function.update_of_ne h]; simp [xs, ArtinGalois.ContourResidueClaims.ext, dif_neg h]

lemma other_members_mem_pool_and_strip {Q : ℝ} (g : Gd W c i Q) (hD : Dat W c i M Φ b π S q) (t : OtherUnmatchedIndex q → ℝ)
    (ht : t ∈ Box' W c i π q) (s : ℂ) (a : Fr mt) (h : a ≠ q) :
    ∀ u ∈ kindPointMembers (kindOf W c i π mt a, Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t)) q s a),
      W.Pool c i u.1 ∧ W.ι i ≤ u.2.re ∧ u.2.re ≤ W.ι i + dl W i ∧ |u.2.im| ≤ 3 * W.H c i := by
  obtain ⟨hM, -, hpool, -, hP, -, -⟩ := hD
  have hta := ht ⟨a, h⟩ (Set.mem_univ _)
  rw [update_xs_apply_of_ne t s a h]
  have e0 := g.e0
  have eb := g.eb
  have ba := g.ba
  rw [← dl_eq_bb] at eb ba
  rcases kind_cases hM hP a with hk | ⟨p', w, hk, hc, hp', hS⟩
  · simp only [hk, kindPointMembers, List.mem_singleton]
    rintro u rfl
    simp only [hk, rng, Set.mem_Icc] at hta
    refine ⟨hpool _, ?_, ?_, ?_⟩
    · simp; split_ifs <;> linarith
    · simp; split_ifs <;> linarith
    · simp; rw [abs_le]; constructor <;> linarith [hta.1, hta.2]
  · simp only [hk, rng, Set.mem_ofPred_eq] at hta
    have hn : w.re < 0 := g.neg _ _ _ hc.2.1 hc.2.2.1 (g.coupleIsZeroInRegion _ _ _ hc)
    have hw : -ee W i ≤ w.re := hc.2.2.2.2.1
    simp only [hk, kindPointMembers, List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl)
    · refine ⟨hpool _, ?_, ?_, ?_⟩ <;> simp [hS]
      · linarith
      · exact hta.1
    · refine ⟨hc.2.2.1, ?_, ?_, ?_⟩ <;> simp [hS]
      · linarith
      · linarith
      · exact hta.2

lemma configuration_mem_strip_and_rank_le {Q : ℝ} (g : Gd W c i Q) (hD : Dat W c i M Φ b π S q) (t : OtherUnmatchedIndex q → ℝ)
    (ht : t ∈ Box' W c i π q) (s : ℂ) (hs1 : W.ι i ≤ s.re) (hs2 : s.re ≤ W.ι i + dl W i) :
    Strip W c i (((Finset.univ.sort).map fun a => (kindOf W c i π mt a,
        Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t)) q s a)).flatMap kindPointMembers) ∧
      rkL (((Finset.univ.sort).map fun a => (kindOf W c i π mt a,
        Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t)) q s a)).flatMap kindPointMembers) ≤ c.R := by
  have hD' := hD
  obtain ⟨hM, -, hpool, hR, hP, -, hq⟩ := hD'
  have e0 := g.e0
  have ba := g.ba
  rw [← dl_eq_bb] at ba
  refine ⟨?_, ?_⟩
  · intro ξ hξ
    simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and] at hξ
    obtain ⟨_, ⟨a, rfl⟩, hu⟩ := hξ
    by_cases h : a = q
    · subst h
      rw [kind_q hM hP a hq, y_q (q := a)] at hu
      simp only [kindPointMembers, List.mem_singleton] at hu
      subst hu
      exact ⟨hpool _, by simp; linarith, by simp; linarith⟩
    · obtain ⟨p1, p2, p3, -⟩ := other_members_mem_pool_and_strip g hD t ht s a h ξ hu
      exact ⟨p1, by linarith, by linarith⟩
  · rw [listRank_flatMap_members, List.map_map]
    refine le_trans (le_of_eq ?_) ((rk_free π mt M hP.1).trans hR)
    exact sum_sort (fun a => kindRank (kindOf W c i π mt a))

end pts

end ArtinGaloisProofs.HorizontalEndsEstimate
