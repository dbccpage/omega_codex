import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AbstractFrattiniIndex

def afr (G : Type) [Group G] (l : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => Subgroup.normalClosure ({x | ∃ y ∈ afr G l j, x = y ^ l} ∪
      {x | ∃ a ∈ afr G l j, ∃ c ∈ afr G l j, x = a * c * a⁻¹ * c⁻¹})

instance frattini_series_term_normal (G : Type) [Group G] (l : ℕ) : ∀ j, (afr G l j).Normal
  | 0 => by rw [afr]; infer_instance
  | _ + 1 => by rw [afr]; infer_instance

lemma afr_succ_le_afr (G : Type) [Group G] (l j : ℕ) : afr G l (j + 1) ≤ afr G l j := by
  rw [afr]
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
  · exact Subgroup.pow_mem _ hy _
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hc) (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hc)

lemma pow_mem_afr_succ (G : Type) [Group G] (l j : ℕ) {y : G} (hy : y ∈ afr G l j) :
    y ^ l ∈ afr G l (j + 1) := by
  rw [afr]
  exact Subgroup.subset_normalClosure (Or.inl ⟨y, hy, rfl⟩)

lemma commutator_mem_afr_succ (G : Type) [Group G] (l j : ℕ) {a c : G} (ha : a ∈ afr G l j)
    (hc : c ∈ afr G l j) : a * c * a⁻¹ * c⁻¹ ∈ afr G l (j + 1) := by
  rw [afr]
  exact Subgroup.subset_normalClosure (Or.inr ⟨a, ha, c, hc, rfl⟩)

lemma step_card (G : Type) [Group G] [Finite G] (l j : ℕ) (hl : 0 < l) (T : Finset (afr G l j))
    (hT : Subgroup.closure (T : Set (afr G l j)) = ⊤) :
    Nat.card (afr G l j ⧸ (afr G l (j + 1)).subgroupOf (afr G l j)) ≤ l ^ T.card := by
  classical
  have hmc : ∀ a b : afr G l j ⧸ (afr G l (j + 1)).subgroupOf (afr G l j), a * b = b * a := by
    intro a b
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h := commutator_mem_afr_succ G l j (y⁻¹).2 (x⁻¹).2
    convert h using 1
    simp [mul_assoc]
  let _ : CommGroup (afr G l j ⧸ (afr G l (j + 1)).subgroupOf (afr G l j)) := { (inferInstance : Group (afr G l j ⧸ (afr G l (j + 1)).subgroupOf (afr G l j))) with mul_comm := hmc }
  have hexp : ∀ g : afr G l j ⧸ (afr G l (j + 1)).subgroupOf (afr G l j), g ^ l = 1 := by
    intro g
    induction g using QuotientGroup.induction_on with | H y => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    simpa using pow_mem_afr_succ G l j y.2
  have hcl : Subgroup.closure ((T.image (QuotientGroup.mk' _) : Finset (afr G l j ⧸ (afr G l (j + 1)).subgroupOf (afr G l j))) : Set (afr G l j ⧸ (afr G l (j + 1)).subgroupOf (afr G l j))) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hT, Subgroup.map_top_of_surjective _
      (QuotientGroup.mk'_surjective _)]
  have hr := Group.rank_le hcl
  have hd := Nat.le_of_dvd (pow_pos hl _) (card_dvd_exponent_pow_rank' (afr G l j ⧸ (afr G l (j + 1)).subgroupOf (afr G l j)) hexp)
  exact hd.trans (Nat.pow_le_pow_right hl (hr.trans Finset.card_image_le))

def fb (d l : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => fb d l j * l ^ (fb d l j * d)

theorem index_afr_le_fb (G : Type) [Group G] [Finite G] (l d : ℕ) (hl : 0 < l) (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) (hd : S.card ≤ d) :
    ∀ j, (afr G l j).index ≤ fb d l j
  | 0 => by simp [afr, fb]
  | j + 1 => by
    have ih := index_afr_le_fb G l d hl S hS hd j
    obtain ⟨T, hT, hTc⟩ := Subgroup.exists_finset_card_le_mul (afr G l j) hS
    have hs := step_card G l j hl T hTc
    rw [← Subgroup.relIndex_mul_index (afr_succ_le_afr G l j), fb, mul_comm]
    refine Nat.mul_le_mul ih (le_trans ?_ (Nat.pow_le_pow_right hl
      (hT.trans (Nat.mul_le_mul ih hd))))
    exact hs

end AbstractFrattiniIndex
end G
end PadicSections
