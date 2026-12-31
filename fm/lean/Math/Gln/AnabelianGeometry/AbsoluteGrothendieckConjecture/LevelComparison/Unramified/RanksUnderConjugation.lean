import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.ProPResidual

namespace AbsoluteGrothendieck.LevelTreeComparison.Un
open AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem Rk_unique₂ {O V : Subgroup F} {a b : ℕ} (h : HasCharacterRank p O V a) (h' : HasCharacterRank p O V b) : a = b :=
  Nat.pow_right_injective (Fact.out : p.Prime).two_le (h.symm.trans h')

def conjHomOfLeConj (u : F) (V W : Subgroup F) (h : V ≤ cj u⁻¹ W) : V →* W :=
  ((MulAut.conj u).toMonoidHom.comp V.subtype).codRestrict W fun d => by simpa [mem_cj_iff] using h d.2

theorem Rk_cj_of_mem_nz {O V : Subgroup F} {a : ℕ} (u : F) (hu : u ∈ nz O) (h : HasCharacterRank p O V a) : HasCharacterRank p O (cj u V) a := by
  refine Eq.trans (Nat.card_congr ?_) h
  have h1 : V ≤ cj u⁻¹ (cj u V) := (cj_inv_cj₂ u V).ge
  have h2 : cj u V ≤ cj u⁻¹⁻¹ V := by rw [inv_inv]
  have c : ∀ (u : F) (V W : Subgroup F) (h : V ≤ cj u⁻¹ W), Continuous (conjHomOfLeConj u V W h) := fun u V W h =>
    ((IsTopologicalGroup.continuous_conj u).comp continuous_subtype_val).subtype_mk _
  exact
    { toFun := fun χ => ⟨χ.1.comp (conjHomOfLeConj u _ _ h1), χ.2.1.comp_continuous (c _ _ _ _),
        fun d hd => χ.2.2 _ (conj_mem_of_mem_normaliser₂ hu hd)⟩
      invFun := fun χ => ⟨χ.1.comp (conjHomOfLeConj u⁻¹ _ _ h2), χ.2.1.comp_continuous (c _ _ _ _),
        fun d hd => χ.2.2 _ (conj_mem_of_mem_normaliser₂ (inv_mem hu) hd)⟩
      left_inv := fun χ => Subtype.ext (MonoidHom.ext fun d => congrArg χ.1 (Subtype.ext (by simp [conjHomOfLeConj, mul_assoc])))
      right_inv := fun χ => Subtype.ext (MonoidHom.ext fun d => congrArg χ.1 (Subtype.ext (by simp [conjHomOfLeConj, mul_assoc]))) }

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem relIndex_cj_inf_nz {N V : Subgroup F} {u : F} (hu : u ∈ N) :
    (cj u V).relIndex (N ⊓ nz (cj u V)) = V.relIndex (N ⊓ nz V) := by
  have h : N ⊓ nz (cj u V) = cj u (N ⊓ nz V) := by rw [cj_inf_distrib, cj_eq_self_of_mem hu, cj_nz_comm]
  rw [h]
  exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj u).injective

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem relIndex_le_card_mul_relIndex {N N' W : Subgroup F} (h3 : N ≤ nz N') (hW : W ≤ N') (hf : W.relIndex (N ⊓ nz W) ≠ 0) {ι : Type}
    (S : Finset ι) (V : ι → Subgroup F) (hS : ∀ i ∈ S, ∃ u ∈ N, V i = cj u W)
    (hc : ∀ u ∈ N, ∃ i ∈ S, ∃ a ∈ N', a ∈ N ∧ cj u W = cj a (V i)) :
    N'.relIndex N ≤ S.card * W.relIndex (N ⊓ nz W) := by
  choose! t ht1 ht2 using hS
  have : Finite ((N ⊓ nz W : Subgroup F) ⧸ W.subgroupOf (N ⊓ nz W)) := Nat.finite_of_card_ne_zero hf
  let f : S × ((N ⊓ nz W : Subgroup F) ⧸ W.subgroupOf (N ⊓ nz W)) → N ⧸ N'.subgroupOf N := fun z =>
    ((⟨t z.1 * z.2.out, N.mul_mem (ht1 _ z.1.2) z.2.out.2.1⟩ : N) : N ⧸ N'.subgroupOf N)
  have hs : Function.Surjective f := by
    intro y
    induction y using QuotientGroup.induction_on with | _ u => ?_
    obtain ⟨i, hi, a, ha, haN, e⟩ := hc u u.2
    have h1 : (a * t i)⁻¹ * u ∈ N ⊓ nz W := ⟨N.mul_mem (N.inv_mem (N.mul_mem haN (ht1 i hi))) u.2,
      mem_normaliser_iff_conj_eq.2 (by rw [cj_mul_left, e, ht2 i hi, ← cj_mul_left a, cj_inv_cj₂])⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (W.subgroupOf (N ⊓ nz W)) ⟨_, h1⟩
    refine ⟨(⟨i, hi⟩, QuotientGroup.mk ⟨_, h1⟩), QuotientGroup.eq.2 ?_⟩
    change (t i * _)⁻¹ * (u : F) ∈ N'
    rw [hw]
    have h2 : (w : F) ∈ N' := hW w.2
    have hu : (t i)⁻¹ * u ∈ nz N' := h3 (N.mul_mem (N.inv_mem (ht1 i hi)) u.2)
    have h4 := conj_mem_of_mem_normaliser₂ (h3 (N.inv_mem u.2)) (conj_mem_of_mem_normaliser₂ (h3 (ht1 i hi)) (conj_mem_of_mem_normaliser₂ (h3 (N.inv_mem (ht1 i hi))) ha))
    have h5 := N'.mul_mem (N'.inv_mem h2) h4
    convert h5 using 1
    simp only [Subgroup.coe_mul]
    group
  have h := Nat.card_le_card_of_surjective f hs
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := S), Fintype.card_coe] at h

theorem cover_and_mul_eq_of_sum_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (S : κ → Finset ι) (d' : ι → ℕ) (d e s : κ → ℕ)
    (m : ℕ) (hd : ∀ j j', j ≠ j' → Disjoint (S j) (S j')) (h1 : ∀ i, 1 ≤ d' i) (h2 : ∀ j, ∀ i ∈ S j, d' i = d j)
    (h3 : ∀ j, m ≤ (S j).card * s j) (h4 : ∀ j, s j * e j ≤ d j) (h5 : ∑ i, d' i = m * ∑ j, e j) (hm : m ≠ 0) :
    (∀ i, ∃ j, i ∈ S j) ∧ ∀ j, s j * e j = d j := by
  have k1 : ∑ i ∈ Finset.univ.biUnion S, d' i = ∑ j, (S j).card * d j := by
    rw [Finset.sum_biUnion fun j _ j' _ h => hd j j' h]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_congr rfl (h2 j), Finset.sum_const, smul_eq_mul]
  have k2 : ∀ j, m * e j ≤ (S j).card * (s j * e j) := fun j => by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (h3 j)
  have k3 : ∀ j, (S j).card * (s j * e j) ≤ (S j).card * d j := fun j => Nat.mul_le_mul_left _ (h4 j)
  have k4 : ∑ i ∈ Finset.univ.biUnion S, d' i ≤ ∑ i, d' i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have k5 : ∑ j, m * e j ≤ ∑ j, (S j).card * d j := Finset.sum_le_sum fun j _ => (k2 j).trans (k3 j)
  rw [Finset.mul_sum] at h5
  refine ⟨fun i => by_contra fun hi => ?_, fun j => ?_⟩
  · have := Finset.sum_lt_sum_of_subset (Finset.subset_univ (Finset.univ.biUnion S)) (Finset.mem_univ i)
      (by simpa using hi) (h1 i) (f := d') fun _ _ _ => Nat.zero_le _
    omega
  · have k6 := (Finset.sum_eq_sum_iff_of_le fun j _ => (k2 j).trans (k3 j)).1 (by omega : ∑ j, m * e j = _) j
      (Finset.mem_univ j)
    have k7 : (S j).card ≠ 0 := fun h => by have := h3 j; rw [h, zero_mul] at this; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero k7) (le_antisymm (k3 j) (k6 ▸ k2 j))

end
end AbsoluteGrothendieck.LevelTreeComparison.Un
