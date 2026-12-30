import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.Defs

noncomputable section

namespace PadicSections
namespace G

open Classical

section Comb

variable {α : Type} (r : α → α → Prop)

private def grdOne2D2Comb_cls (a : α) : Set α := {b | r a b}

private def grdOne2D2Comb_cl (S : Finset α) : Finset (Finset α) :=
  (S.image (grdOne2D2Comb_cls r)).image (fun C => S.filter (fun b => grdOne2D2Comb_cls r b = C))

private def grdOne2D2Comb_mu (S : Finset α) : ℤ :=
  (S.card : ℤ) - ((S.image (grdOne2D2Comb_cls r)).card : ℤ)

variable {r}

private theorem grdOne2D2Comb_cls_eq (hs : ∀ a b, r a b → r b a) (ht : ∀ a b c, r a b → r b c → r a c)
    {a b : α} (h : r a b) : grdOne2D2Comb_cls r a = grdOne2D2Comb_cls r b := by
  ext x
  simp only [grdOne2D2Comb_cls, Set.mem_ofPred_eq]
  exact ⟨fun hx => ht _ _ _ (hs _ _ h) hx, fun hx => ht _ _ _ h hx⟩

private theorem grdOne2D2Comb_prop (hs : ∀ a b, r a b → r b a) (ht : ∀ a b c, r a b → r b c → r a c)
    (S : Finset α) (hS : ∀ a ∈ S, r a a) :
    ((grdOne2D2Comb_cl r S : Set (Finset α))).PairwiseDisjoint id ∧
      (∀ K ∈ grdOne2D2Comb_cl r S, ∀ a ∈ K, ∀ b ∈ K, r a b) ∧
      ∑ K ∈ grdOne2D2Comb_cl r S, ((K.card : ℤ) - 1) = grdOne2D2Comb_mu r S := by
  refine ⟨?_, ?_, ?_⟩
  · intro K1 hK1 K2 hK2 hne
    simp only [grdOne2D2Comb_cl, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hK1 hK2
    obtain ⟨C1, -, rfl⟩ := hK1
    obtain ⟨C2, -, rfl⟩ := hK2
    have hC : C1 ≠ C2 := fun h => hne (by rw [h])
    show Disjoint (S.filter (fun b => grdOne2D2Comb_cls r b = C1)) (S.filter (fun b => grdOne2D2Comb_cls r b = C2))
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hC (hx1.2.symm.trans hx2.2)
  · intro K hK a ha b hb
    simp only [grdOne2D2Comb_cl, Finset.mem_image] at hK
    obtain ⟨C, -, rfl⟩ := hK
    rw [Finset.mem_filter] at ha hb
    have hbb : b ∈ grdOne2D2Comb_cls r b := hS b hb.1
    rw [hb.2, ← ha.2] at hbb
    exact hbb
  · unfold grdOne2D2Comb_cl grdOne2D2Comb_mu
    rw [Finset.sum_image]
    · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_eq_sum_card_image (grdOne2D2Comb_cls r) S]
      push_cast
      simp
    · intro C1 hC1 C2 hC2 h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC1
      have hmem : a ∈ S.filter (fun b => grdOne2D2Comb_cls r b = grdOne2D2Comb_cls r a) :=
        Finset.mem_filter.2 ⟨ha, rfl⟩
      simp only at h
      rw [h] at hmem
      exact (Finset.mem_filter.1 hmem).2

private theorem grdOne2D2Comb_mu_insert (S : Finset α) (a : α) :
    grdOne2D2Comb_mu r S ≤ grdOne2D2Comb_mu r (insert a S) := by
  by_cases ha : a ∈ S
  · rw [Finset.insert_eq_of_mem ha]
  · unfold grdOne2D2Comb_mu
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert]
    have := Finset.card_insert_le (grdOne2D2Comb_cls r a) (S.image (grdOne2D2Comb_cls r))
    push_cast
    omega

private theorem grdOne2D2Comb_mu_insert_rel (hs : ∀ a b, r a b → r b a)
    (ht : ∀ a b c, r a b → r b c → r a c) (S : Finset α) {a b : α} (ha : a ∈ S) (hb : b ∉ S)
    (hab : r a b) : grdOne2D2Comb_mu r S + 1 = grdOne2D2Comb_mu r (insert b S) := by
  unfold grdOne2D2Comb_mu
  rw [Finset.card_insert_of_notMem hb, Finset.image_insert,
    ← grdOne2D2Comb_cls_eq hs ht hab, Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ ha)]
  push_cast
  ring

end Comb

theorem grdOne2D2Comb_holds : ConnectedRelationDisjointFamily := by
  intro ι α _ f r hs ht hc
  have hrefl : ∀ a b, r a b → r a a := fun a b h => ht _ _ _ h (hs _ _ h)
  have step : ∀ k : ℕ, k + 1 ≤ Fintype.card ι → ∃ (I : Finset ι) (S : Finset α), I.card = k + 1 ∧
      (∀ a ∈ S, f a ∈ I) ∧ (∀ a ∈ S, r a a) ∧ (k : ℤ) ≤ grdOne2D2Comb_mu r S := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
      exact ⟨{i}, ∅, by simp, by simp, by simp, by simp [grdOne2D2Comb_mu]⟩
    | succ k ih =>
      intro hk
      obtain ⟨I, S, hI, hSI, hSr, hmu⟩ := ih (by omega)
      have hne : (I : Set ι).Nonempty := by
        rw [Finset.coe_nonempty, ← Finset.card_pos]; omega
      have hcne : (I : Set ι)ᶜ.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff, Finset.coe_eq_univ] at h
        rw [h, Finset.card_univ] at hI; omega
      obtain ⟨a, b, ha, hb, hab⟩ := hc _ hne hcne
      rw [Finset.mem_coe] at ha hb
      have hbS : b ∉ insert a S := by
        intro hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact hb ha
        · exact hb (hSI _ hm)
      refine ⟨insert (f b) I, insert b (insert a S), ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hb, hI]
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_insert_of_mem ha
        · exact Finset.mem_insert_of_mem (hSI _ hx)
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hrefl _ _ (hs _ _ hab)
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hrefl _ _ hab
        · exact hSr _ hx
      · have h1 := grdOne2D2Comb_mu_insert (r := r) S a
        have h2 := grdOne2D2Comb_mu_insert_rel hs ht (insert a S) (Finset.mem_insert_self a S) hbS hab
        push_cast
        linarith
  by_cases h0 : Fintype.card ι = 0
  · exact ⟨∅, by simp, by simp, by simp [h0]⟩
  · obtain ⟨I, S, -, -, hSr, hmu⟩ := step (Fintype.card ι - 1) (by omega)
    obtain ⟨h1, h2, h3⟩ := grdOne2D2Comb_prop hs ht S hSr
    refine ⟨_, h1, h2, ?_⟩
    rw [h3]
    have : ((Fintype.card ι - 1 : ℕ) : ℤ) = (Fintype.card ι : ℤ) - 1 := by omega
    linarith

end G
end PadicSections
