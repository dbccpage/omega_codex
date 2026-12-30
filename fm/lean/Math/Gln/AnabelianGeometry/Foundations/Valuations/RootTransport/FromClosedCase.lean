import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.LocalStatements
import Gln.AnabelianGeometry.Foundations.Valuations.RootTransport.Valuation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem pow_mem_and_map_pow_of_map_mul {E E' : Type} [Field E] [Field E'] (S : Set E) (j : E → E')
    (h1 : (1 : E) ∈ S) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (j1 : j 1 = 1)
    (fh : ∀ a ∈ S, ∀ b ∈ S, j (a * b) = j a * j b) (a : E) (ha : a ∈ S) :
    ∀ m : ℕ, a ^ m ∈ S ∧ j (a ^ m) = j a ^ m := by
  intro m
  induction m with
  | zero => simpa using ⟨h1, j1⟩
  | succ m ih =>
    refine ⟨by rw [pow_succ]; exact hmul _ ih.1 _ ha, ?_⟩
    rw [pow_succ, fh _ ih.1 _ ha, ih.2, pow_succ]

theorem rc1Trans_of (hC : ConstantsClosedUnderRoots) : RootCountTransferAtPlace := by
  intro p _ E E' _ _ _ _ _ _ W j hbij hhom F Q G hF hG hGs hdeg hQc hjQ hclose x n hxW hxF hFx
  classical
  set S : Set E := {a : E | ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a} with hS
  set S' : Set E' := {a : E' | ∃ k, 1 ≤ k ∧ a ^ (p ^ k) = a} with hS'
  have hpk : ∀ k, 1 ≤ k → p ^ k ≠ 0 := fun k _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0S : (0 : E) ∈ S := ⟨1, le_rfl, by rw [zero_pow (hpk 1 le_rfl)]⟩
  have h1S : (1 : E) ∈ S := ⟨1, le_rfl, one_pow _⟩
  have haddS : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := fun a ha b hb => (rc1KRing_holds p E a b ha hb).1
  have hmulS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb => (rc1KRing_holds p E a b ha hb).2.1
  have j0 : j 0 = 0 := by
    have := (hhom 0 h0S 0 h0S).1
    simp only [add_zero] at this
    exact left_eq_add.1 this
  have j1 : j 1 = 1 := by
    have e := (hhom 1 h1S 1 h1S).2
    rw [mul_one] at e
    have hne : j 1 ≠ 0 := fun h => one_ne_zero (hbij.injOn h1S h0S (by rw [h, j0]))
    have := mul_left_cancel₀ hne (e.symm.trans (mul_one (j 1)).symm)
    exact this
  set d := F.natDegree with hd
  have hQz : ∀ k, d < k → Q.coeff k = 0 := by
    intro k hk
    have h := hclose k
    rw [coeff_eq_zero_of_natDegree_lt hk, zero_sub, Valuation.map_neg] at h
    exact eq_zero_of_periodic_of_valuation_lt_one p W _ (hQc k) h
  have hQd : Q.coeff d = 1 := by
    have h := hclose d
    have hFd : F.coeff d = 1 := hF
    rw [hFd] at h
    exact (eq_of_periodic_of_valuation_sub_lt_one p W 1 _ h1S (hQc d) h).symm
  obtain ⟨hQm, hQdeg⟩ := monic_and_natDegree_eq_of_coeff Q d hQd hQz
  have hG0 : G ≠ 0 := hG.ne_zero
  set T := G.roots.toFinset with hTd
  have hTcard : T.card = d := by
    rw [hTd, Multiset.toFinset_card_of_nodup (nodup_roots hGs), IsAlgClosed.card_roots_eq_natDegree,
      ← hdeg]
  have hGc : ∀ k, ∃ r, 1 ≤ r ∧ G.coeff k ^ (p ^ r) = G.coeff k := fun k => by
    rw [← hjQ k]; exact hbij.mapsTo (hQc k)
  have hT : ∀ y, y ∈ T ↔ G.eval y = 0 := fun y => by
    rw [hTd, Multiset.mem_toFinset, mem_roots hG0, IsRoot.def]
  have hTS : ∀ y ∈ T, y ∈ S' := fun y hy => hC p E' G hG0 hGc y ((hT y).1 hy)
  set ji := Function.invFunOn j S with hji
  have hji1 : ∀ y ∈ S', ji y ∈ S ∧ j (ji y) = y := fun y hy =>
    Function.invFunOn_pos (hbij.surjOn hy)
  set Γ := T.image ji with hΓd
  have hjiInj : Set.InjOn ji T := fun y hy y' hy' h => by
    rw [← (hji1 y (hTS y hy)).2, ← (hji1 y' (hTS y' hy')).2, h]
  have hΓcard : Γ.card = d := by rw [hΓd, Finset.card_image_of_injOn hjiInj, hTcard]
  have hΓS : ∀ γ ∈ Γ, γ ∈ S := fun γ hγ => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hγ; exact (hji1 y (hTS y hy)).1
  have hev : ∀ β ∈ S, Q.eval β ∈ S ∧ j (Q.eval β) = G.eval (j β) := by
    intro β hβ
    have := map_sum_mul_pow_of_add_mul_on_set S j h0S h1S haddS hmulS j1 hhom (Finset.range (d + 1)) Q.coeff β hQc hβ
    rw [eval_eq_sum_range, eval_eq_sum_range, hQdeg, ← hdeg]
    refine ⟨this.1, ?_⟩
    rw [this.2]
    exact Finset.sum_congr rfl fun i _ => by rw [hjQ i]
  have hΓroot : ∀ γ ∈ Γ, Q.eval γ = 0 := by
    intro γ hγ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hγ
    have h1 := hji1 y (hTS y hy)
    have h2 := hev _ h1.1
    rw [h1.2, (hT y).1 hy, ← j0] at h2
    exact hbij.injOn h2.1 h0S h2.2
  have hQ0 : Q ≠ 0 := hQm.ne_zero
  have hle : Γ.val ≤ Q.roots := by
    rw [Multiset.le_iff_subset Γ.nodup]
    intro γ hγ
    exact (mem_roots hQ0).2 (hΓroot γ hγ)
  have hroots : Γ.val = Q.roots := Multiset.eq_of_le_of_card_le hle (by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQdeg, Finset.card_val, hΓcard])
  have hQprod : Q = ∏ γ ∈ Γ, (X - C γ) := by
    have hsp : Q.Splits := splits_iff_card_roots.2 IsAlgClosed.card_roots_eq_natDegree
    rw [Finset.prod_eq_multiset_prod, hroots]
    exact hsp.eq_prod_roots_of_monic hQm
  have hFsp : F.Splits := splits_iff_card_roots.2 IsAlgClosed.card_roots_eq_natDegree
  have hval := rc1Val_holds p E W Γ hΓS F hF (by rw [hΓcard]) hFsp
    (fun i => by rw [← hQprod]; exact hclose i) x n hxW hxF hFx
  rw [hval]
  have hA : {y : E' | y ^ (p ^ n) = y ∧ G.eval y = 0} = j '' {γ | γ ∈ Γ ∧ γ ^ (p ^ n) = γ} := by
    ext y; constructor
    · rintro ⟨hq, hy⟩
      have hyT := (hT y).2 hy
      have h1 := hji1 y (hTS y hyT)
      refine ⟨ji y, ⟨Finset.mem_image.2 ⟨y, hyT, rfl⟩, ?_⟩, h1.2⟩
      have hp := pow_mem_and_map_pow_of_map_mul S j h1S hmulS j1 (fun a ha b hb => (hhom a ha b hb).2) _ h1.1 (p ^ n)
      exact hbij.injOn hp.1 h1.1 (by rw [hp.2, h1.2, hq])
    · rintro ⟨γ, ⟨hγ, hq⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hγ
      have h1 := hji1 y (hTS y hy)
      have hp := pow_mem_and_map_pow_of_map_mul S j h1S hmulS j1 (fun a ha b hb => (hhom a ha b hb).2) _ h1.1 (p ^ n)
      refine ⟨?_, ?_⟩
      · rw [← hp.2, hq]
      · rw [h1.2]; exact (hT y).1 hy
  rw [hA, Set.InjOn.ncard_image (hbij.injOn.mono fun γ hγ => hΓS γ hγ.1)]

end G
end PadicSections

end
