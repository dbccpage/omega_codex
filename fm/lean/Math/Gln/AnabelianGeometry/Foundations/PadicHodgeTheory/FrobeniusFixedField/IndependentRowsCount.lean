import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.SquareFixedElements
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace IndependentRowsCount

theorem exists_maximal_independent_rows_span {I n S K : Type} [Fintype I] [Field K] [CommRing S] (al : K →+* S) (y : I → n → S) :
    ∃ J : Finset I, (∀ c : I → K, (∀ a, ∑ i ∈ J, al (c i) * y i a = 0) → ∀ i ∈ J, c i = 0) ∧
      ∀ i, ∃ γ : I → K, ∀ a, y i a = ∑ j ∈ J, al (γ j) * y j a := by
  set Ind : Finset I → Prop := fun J => ∀ c : I → K, (∀ a, ∑ i ∈ J, al (c i) * y i a = 0) → ∀ i ∈ J, c i = 0 with hInd
  have h0 : Ind ∅ := fun c _ i hi => absurd hi (Finset.notMem_empty i)
  obtain ⟨J, hJm, hJmax⟩ := Finset.exists_max_image (Finset.univ.filter Ind) Finset.card ⟨∅, by simp [h0]⟩
  have hJ : Ind J := (Finset.mem_filter.mp hJm).2
  refine ⟨J, hJ, fun i => ?_⟩
  by_cases hi : i ∈ J
  · refine ⟨fun j => if j = i then 1 else 0, fun a => ?_⟩
    simp only [apply_ite al, map_one, map_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' J i, if_pos hi]
  · have hnot : ¬ Ind (insert i J) := by
      intro hI
      have := hJmax (insert i J) (by simp [hI])
      rw [Finset.card_insert_of_notMem hi] at this
      omega
    simp only [hInd, not_forall] at hnot
    obtain ⟨c, hc, j, hj, hcj⟩ := hnot
    have hci : c i ≠ 0 := by
      intro hci0
      have hrel : ∀ a, ∑ i ∈ J, al (c i) * y i a = 0 := fun a => by
        have := hc a
        rw [Finset.sum_insert hi, hci0, map_zero, zero_mul, zero_add] at this
        exact this
      rcases Finset.mem_insert.mp hj with rfl | hjJ
      · exact hcj hci0
      · exact hcj (hJ c hrel j hjJ)
    refine ⟨fun j => -(c j / c i), fun a => ?_⟩
    have h := hc a
    rw [Finset.sum_insert hi] at h
    have hinv : al (c i)⁻¹ * al (c i) = 1 := by rw [← map_mul, inv_mul_cancel₀ hci, map_one]
    have e : ∑ j ∈ J, al (-(c j / c i)) * y j a = -(al (c i)⁻¹ * ∑ j ∈ J, al (c j) * y j a) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_neg, div_eq_mul_inv, map_mul]; ring
    rw [e]
    have h' : ∑ j ∈ J, al (c j) * y j a = -(al (c i) * y i a) := by linear_combination h
    rw [h']
    calc y i a = al (c i)⁻¹ * al (c i) * y i a := by rw [hinv, one_mul]
      _ = _ := by ring

theorem count {l : ℕ} [Fact l.Prime] {I n S K : Type} [Fintype I] [Field K] [Algebra ℚ_[l] K] [CommRing S]
    (al : K →+* S) (y : I → n → S) (J : Finset I) (β : I → I → K) (d₀ : K) (a b : I → I → ℚ_[l])
    (hab : ∀ i, ∀ j ∈ J, β i j = algebraMap ℚ_[l] K (a i j) + algebraMap ℚ_[l] K (b i j) * d₀)
    (hrep : ∀ i a', y i a' = ∑ j ∈ J, al (β i j) * y j a')
    (h2 : ∀ c : I → ℚ_[l], (∀ a', ∑ i, al (algebraMap ℚ_[l] K (c i)) * y i a' = 0) → c = 0) :
    Fintype.card I ≤ 2 * J.card := by
  let Λ : (I → ℚ_[l]) →ₗ[ℚ_[l]] ((J → ℚ_[l]) × (J → ℚ_[l])) :=
    (Matrix.vecMulLinear (fun i (j : J) => a i j)).prod (Matrix.vecMulLinear (fun i (j : J) => b i j))
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have ha : ∀ j : J, ∑ i, c i * a i j = 0 := fun j => by
      have := congrFun (congrArg Prod.fst hc) j
      change Matrix.vecMul c (fun i (j : J) => a i j) j = 0 at this
      simpa [Matrix.vecMul, dotProduct] using this
    have hb : ∀ j : J, ∑ i, c i * b i j = 0 := fun j => by
      have := congrFun (congrArg Prod.snd hc) j
      change Matrix.vecMul c (fun i (j : J) => b i j) j = 0 at this
      simpa [Matrix.vecMul, dotProduct] using this
    refine h2 c fun a' => ?_
    have e : ∑ i, al (algebraMap ℚ_[l] K (c i)) * y i a' =
        ∑ j ∈ J, al (∑ i, algebraMap ℚ_[l] K (c i) * β i j) * y j a' := by
      calc ∑ i, al (algebraMap ℚ_[l] K (c i)) * y i a'
          = ∑ i, al (algebraMap ℚ_[l] K (c i)) * ∑ j ∈ J, al (β i j) * y j a' :=
            Finset.sum_congr rfl fun i _ => by rw [← hrep i a']
        _ = ∑ i, ∑ j ∈ J, al (algebraMap ℚ_[l] K (c i)) * (al (β i j) * y j a') :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ j ∈ J, ∑ i, al (algebraMap ℚ_[l] K (c i)) * (al (β i j) * y j a') := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    rw [e]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : ∑ i, algebraMap ℚ_[l] K (c i) * β i j = 0 := by
      have e2 : ∑ i, algebraMap ℚ_[l] K (c i) * β i j =
          algebraMap ℚ_[l] K (∑ i, c i * a i j) + algebraMap ℚ_[l] K (∑ i, c i * b i j) * d₀ := by
        rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hab i j hj, map_mul, map_mul]; ring
      rw [e2, ha ⟨j, hj⟩, hb ⟨j, hj⟩, map_zero, zero_mul, add_zero]
    rw [this, map_zero, zero_mul]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at this
  omega
end IndependentRowsCount
end PadicSections.G.LocalCurveModels
