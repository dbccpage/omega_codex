import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwistedCocycles.CommonZeroSet

namespace AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
noncomputable section
section
variable {F : Type} [Group F] {K : Type} [Field K] [TopologicalSpace F]
variable {N N1 : Subgroup F} {L : F → K} (hL : isCharacterWithKernel N N1 L)
include hL

theorem twistedCocycle_eq_zero_of_generators {c : F → K} (hc : c ∈ locallyConstantTwistedCocycles N L) {d : ℕ} (s : Fin (d + 1) → F) (j : Fin (d + 1)) (hj : s j ∉ N1)
    (D : Subgroup F) (hD : D ≤ N) (hs : Subgroup.closure (Set.range s) ⊔ twistedCocyclesCommonZeroSet hL = D)
    (h0 : ∀ i : Fin d, (L (s j) - 1) * c (s (j.succAbove i)) - c (s j) * (L (s (j.succAbove i)) - 1) = 0)
    (g : F) (hg : g ∈ D ⊓ N1) : c g = 0 := by
  have hsN : ∀ i : Fin (d + 1), s i ∈ N := fun i =>
    hD (hs ▸ Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩))
  have hc' : isTwistedCocycleOn N L fun g => (L (s j) - 1) * c g - c (s j) * (L g - 1) := fun g hg h hh => by
    simp only
    rw [hc.1 g hg h hh, hL.mul g hg h hh]; ring
  have hle : D ≤ twistedCocycleZeroSet hL hc' := by
    rw [← hs]
    refine sup_le ((Subgroup.closure_le _).2 ?_) fun u hu => ?_
    · rintro _ ⟨i, rfl⟩
      refine ⟨hsN i, ?_⟩
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · simp only; ring
      · exact h0 k
    · rw [mem_commonZeroSubgroup_iff] at hu
      refine ⟨hL.le hu.1, ?_⟩
      simp only
      rw [hu.2 c hc, (hL.ker u (hL.le hu.1)).2 hu.1]; ring
  have h1 := (hle hg.1).2
  simp only at h1
  rw [(hL.ker g (hL.le hg.2)).2 hg.2, sub_self, mul_zero, sub_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left fun h0 => hj ((hL.ker _ (hsN j)).1 (sub_eq_zero.1 h0))

theorem card_twistedCocycles_le_pow_sum [Finite K] (y : F) (hy : Subgroup.zpowers y ⊔ N1 = N) (W : Type) [Fintype W]
    (D : W → Subgroup F) (d : W → ℕ) (h : ∀ w : W, D w ≤ N ∧ ¬ D w ≤ N1 ∧ 0 < d w ∧
      ∃ s : Fin (d w + 1) → F, Subgroup.closure (Set.range s) ⊔ twistedCocyclesCommonZeroSet hL = D w)
    (hB : ∀ B : Subgroup F, twistedCocyclesCommonZeroSet hL ≤ B → N ≤ SubgroupNormaliser B → (∀ w : W, D w ⊓ N1 ≤ B) → N1 ≤ B)
    (w0 : W) (hw0 : D w0 ⊓ N1 ≤ twistedCocyclesCommonZeroSet hL) : Nat.card (locallyConstantTwistedCocycles N L) ≤ Nat.card K ^ ∑ w : W, d w := by
  classical
  choose hD hD1 hd s hs using h
  have hj : ∀ w : W, ∃ j : Fin (d w + 1), s w j ∉ N1 := fun w => by
    by_contra hn
    push Not at hn
    apply hD1 w
    rw [← hs w]
    refine sup_le ((Subgroup.closure_le _).2 ?_) inf_le_left
    rintro _ ⟨i, rfl⟩
    exact hn i
  choose j hj using hj
  let Φ : locallyConstantTwistedCocycles N L → (Σ w : W, Fin (d w)) → K := fun c z => if z.1 = w0 then c.1 y else
    (L (s z.1 (j z.1)) - 1) * c.1 (s z.1 ((j z.1).succAbove z.2)) -
      c.1 (s z.1 (j z.1)) * (L (s z.1 ((j z.1).succAbove z.2)) - 1)
  have hΦ : Function.Injective Φ := by
    intro c c' hcc
    have hc : c.1 - c'.1 ∈ locallyConstantTwistedCocycles N L := (locallyConstantTwistedCocycles N L).sub_mem c.2 c'.2
    have h1 : N1 ≤ twistedCocycleZeroSet hL hc.1 ⊓ N1 := by
      refine hB _ (fun u hu => ?_) (le_normaliser_of_conj_mem _ _ fun g hg u hu => ?_) fun w g hg => ⟨⟨hL.le hg.2, ?_⟩, hg.2⟩
      · rw [mem_commonZeroSubgroup_iff] at hu
        exact ⟨⟨hL.le hu.1, hu.2 _ hc⟩, hu.1⟩
      · have := hL.conj g hg u hu.2
        exact ⟨⟨hL.le this, by rw [twistedCocycle_conj hL hc.1 g hg u hu.2, hu.1.2, mul_zero]⟩, this⟩
      · by_cases hw : w = w0
        · subst hw
          exact ((mem_commonZeroSubgroup_iff hL g).1 (hw0 hg)).2 _ hc
        · refine twistedCocycle_eq_zero_of_generators hL hc (s w) (j w) (hj w) (D w) (hD w) (hs w) (fun i => ?_) g hg
          have := congrFun hcc ⟨w, i⟩
          simp only [Φ, if_neg hw] at this
          simp only [Pi.sub_apply]
          linear_combination this
    have h2 : N ≤ twistedCocycleZeroSet hL hc.1 := by
      refine hy.symm.le.trans (sup_le ?_ (h1.trans inf_le_left))
      rw [Subgroup.zpowers_le]
      refine ⟨hy ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers y), ?_⟩
      have := congrFun hcc ⟨w0, ⟨0, hd w0⟩⟩
      simp only [Φ, if_pos] at this
      exact sub_eq_zero.2 this
    refine Subtype.ext (funext fun g => ?_)
    by_cases hg : g ∈ N
    · exact sub_eq_zero.1 (h2 hg).2
    · rw [c.2.2.1 g hg, c'.2.2.1 g hg]
  have hc := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_fun, Nat.card_sigma] at hc
  simpa only [Nat.card_fin] using hc
end

theorem exists_fixedPointFree_commutative_quotient (p : ℕ) [Fact p.Prime] : Z_Cut p := by
  intro l _ F _ _ _ _ _ _ r e N N1 hl he hN ⟨a, ha⟩ ⟨y, hy⟩
  obtain ⟨m, hm, t, ht⟩ := exists_galoisField_character_with_kernel p l a hl (N : Subgroup F) N1 hN.1 hN.2 ha y hy
  have htl : IsLocallyConstant t := by
    refine gr_lc_inv _ ((N1 : Subgroup F).subgroupOf N) (N1.isOpen.preimage continuous_subtype_val)
      fun f n hn => ?_
    rw [map_mul, (ht n).2 hn, mul_one]
  have hL := chr_L (N : Subgroup F) N1 hN.1 hN.2 t ht
  have := Z_finite e he (N : Subgroup F) N.isOpen t htl
  have hc := card_pow_le_card_twistedCocycles e he (N : Subgroup F) N.isOpen t htl
  have hK := GaloisField.card l m hm
  refine ⟨⟨twistedCocyclesCommonZeroSet hL, isOpen_commonZeroSubgroup hL N.isOpen N1.isOpen⟩,
    ⟨⟨⟨le_trans inf_le_left hN.1, le_normaliser_commonZeroSubgroup hL⟩, fun u hu => ((mem_commonZeroSubgroup_iff hL u).1 hu).1,
      exists_relIndex_commonZeroSubgroup_eq_pow hL l m Fact.out hK⟩, commutator_mem_commonZeroSubgroup hL, mem_commonZeroSubgroup_of_commutator_mem hL⟩, ?_⟩
  intro W _ D d h hs hB w0 hw0
  have h1 := card_twistedCocycles_le_pow_sum hL y hy W D d h hB w0 hw0
  have h2 : 1 < Nat.card (GaloisField l m) := Finite.one_lt_card
  have h3 := (Nat.pow_le_pow_iff_right h2).1 (hc.trans h1)
  omega

end
end AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
