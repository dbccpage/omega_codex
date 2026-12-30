import Gln.AlgebraicGeometry.Flattening.Saturation

open MvPolynomial

universe u

namespace FlatteningTheory

namespace Gen

variable {n r : ℕ} {A : Type u} [CommRing A]

def pos (i : Fin r) (α : Fin n →₀ ℕ) : Fin r ×ₗ Lex (Fin n →₀ ℕ) := toLex (i, toLex α)

def Bd (w : Fr n r A) (i : Fin r) (α : Fin n →₀ ℕ) : Prop :=
  ∀ j β, (w j).coeff β ≠ 0 → pos j β ≤ pos i α

lemma exLead {w : Fr n r A} (hw : w ≠ 0) : ∃ i α, Bd w i α ∧ (w i).coeff α ≠ 0 := by
  have hf : {q : Fin r × (Fin n →₀ ℕ) | (w q.1).coeff q.2 ≠ 0}.Finite :=
    (Set.finite_iUnion fun i => (w i).support.finite_toSet.image fun β => (i, β)).subset
      fun q hq => Set.mem_iUnion.2 ⟨q.1, q.2, mem_support_iff.2 hq, rfl⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hi
  obtain ⟨q, hq, h⟩ := Set.exists_max_image _ (fun q => pos q.1 q.2) hf ⟨(i, α), hα⟩
  exact ⟨q.1, q.2, fun j β hj => h (j, β) hj, hq⟩

lemma shift {l : Fr n r A} {i : Fin r} {β : Fin n →₀ ℕ} (h : Bd l i β) (γ : Fin n →₀ ℕ) :
    Bd ((monomial γ 1 : MvPolynomial (Fin n) A) • l) i (γ + β) := by
  intro j δ hq
  rw [Pi.smul_apply, smul_eq_mul, coeff_monomial_mul'] at hq
  split_ifs at hq with hγ
  · obtain ⟨ε, rfl⟩ := exists_add_of_le hγ
    rw [add_tsub_cancel_left, one_mul] at hq
    refine Prod.Lex.toLex_le_toLex.2 ((Prod.Lex.toLex_le_toLex.1 (h j ε hq)).imp_right
      fun hh => ⟨hh.1, ?_⟩)
    exact add_le_add_right hh.2 (toLex γ)
  · exact absurd rfl hq

lemma pure_of_monic {L : Sub n r A} (H : ∀ w ∈ L, ∀ i α, Bd w i α → (w i).coeff α ≠ 0 →
    ∃ l ∈ L, Bd l i α ∧ (l i).coeff α = 1) : Pure L := by
  intro 𝔞 w hw hc
  by_cases h0 : w = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨i, α, hb, hn⟩ := exLead h0
  clear h0
  induction hp : pos i α using WellFoundedLT.induction generalizing w i α with
  | ind p ih =>
  subst hp
  obtain ⟨l, hl, lb, l1⟩ := H w hw i α hb hn
  have hm : (w i).coeff α • l ∈ (𝔞.map (C : A →+* MvPolynomial (Fin n) A)) • L := by
    rw [← C_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ (hc i α)) hl
  have cf : ∀ j β, ((w - (w i).coeff α • l) j).coeff β =
      (w j).coeff β - (w i).coeff α * (l j).coeff β := fun j β => by simp
  rw [← sub_add_cancel w ((w i).coeff α • l)]
  refine add_mem ?_ hm
  by_cases h0 : w - (w i).coeff α • l = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨j, β, hb', hn'⟩ := exLead h0
  refine ih (pos j β) (lt_of_le_of_ne ?_ fun e => ?_) _ (sub_mem hw (const_smul_mem₂ _ hl))
    (fun j β => ?_) j β hb' hn' rfl
  · by_contra hlt
    rw [cf, not_not.1 fun h => hlt (hb j β h), not_not.1 fun h => hlt (lb j β h)] at hn'
    simp at hn'
  · obtain ⟨rfl, rfl⟩ : j = i ∧ β = α := by simpa [pos] using e
    rw [cf, l1] at hn'
    simp at hn'
  · rw [cf]
    exact sub_mem (hc j β) (Ideal.mul_mem_right _ _ (hc i α))

lemma exists_g [IsDomain A] (L : Sub n r A) : ∃ g : A, g ≠ 0 ∧ ∀ w ∈ L, ∀ i α, Bd w i α →
    (w i).coeff α ≠ 0 → ∃ l ∈ L, Bd l i α ∧ (l i).coeff α ∣ g := by
  classical
  let S : Fin r → (Fin n →₀ ℕ) → Prop := fun i α => ∃ l ∈ L, Bd l i α ∧ (l i).coeff α ≠ 0
  have hf : ∀ i, {α | Minimal (S i) α}.Finite := fun i =>
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain (S i))
  have hc : ∀ i α, S i α → ∃ l ∈ L, Bd l i α ∧ (l i).coeff α ≠ 0 := fun _ _ h => h
  choose! l hl lb ln using hc
  refine ⟨∏ i, ∏ α ∈ (hf i).toFinset, (l i α i).coeff α, ?_, fun w hw i α hb hn => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun α hα =>
      ln i α ((hf i).mem_toFinset.1 hα).prop
  obtain ⟨β, hβ, hm⟩ := exists_minimal_le_of_wellFoundedLT (S i) α ⟨w, hw, hb, hn⟩
  obtain ⟨γ, rfl⟩ := exists_add_of_le hβ
  rw [add_comm β γ]
  refine ⟨_, L.smul_mem _ (hl i β hm.prop), shift (lb i β hm.prop) γ, ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, coeff_monomial_mul, one_mul]
  exact (Finset.dvd_prod_of_mem (fun α => (l i α i).coeff α) ((hf i).mem_toFinset.2 hm)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ α ∈ (hf i).toFinset, (l i α i).coeff α) (Finset.mem_univ i))

end Gen

open Gen in
theorem rowGen (hP : RowPure.{u}) (hL : RowLoc.{u}) : RowGen.{u} := by
  intro n r D _ _ L
  obtain ⟨g, hg, H⟩ := exists_g L
  refine ⟨g, hg, (hP _ _ _ _).2 (pure_of_monic fun v hv i α hb hn => ?_)⟩
  obtain ⟨h1, h2, -⟩ := hL n r D L
  obtain ⟨k, w, e⟩ := h2 g v
  obtain ⟨m, hm⟩ := (h1 g w).1 (e ▸ const_smul_mem₂ _ hv)
  have hu : IsUnit (algebraMap D (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  have hi : Function.Injective (algebraMap D (Localization.Away g)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  have cf : ∀ (z : Fr n r D) j β, (fmap (algebraMap D (Localization.Away g)) z j).coeff β =
      algebraMap D _ ((z j).coeff β) := fun z j β => coeff_map _ _ _
  have key : ∀ j β, ((g ^ m • w) j).coeff β = 0 ↔ (v j).coeff β = 0 := fun j β => by
    rw [← map_eq_zero_iff _ hi, ← cf, fmap_const_smul, ← e, map_pow, smul_smul, ← pow_add,
      Pi.smul_apply, coeff_smul, smul_eq_mul, (hu.pow _).mul_right_eq_zero]
  obtain ⟨l, hl, lb, ld⟩ := H _ hm i α (fun j β h => hb j β (mt (key j β).2 h)) (mt (key i α).1 hn)
  obtain ⟨c, hc⟩ := (isUnit_of_dvd_unit (map_dvd (algebraMap D (Localization.Away g)) ld)
    hu).exists_left_inv
  refine ⟨_, const_smul_mem₂ c (freeMap_mem_baseChange _ hl), fun j β h => lb j β fun z => h ?_, ?_⟩
  · rw [Pi.smul_apply, coeff_smul, cf, z, map_zero, smul_zero]
  · rw [Pi.smul_apply, coeff_smul, cf, smul_eq_mul, hc]

end FlatteningTheory
