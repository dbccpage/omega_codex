import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Defs
noncomputable section
namespace ArtinSoluble.C.Rec.Symb
open Matrix
section
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

theorem cramer (A : Matrix ι ι S) (x : ι → S) (j) : A.det * x j = ∑ k, A.adjugate j k * (A *ᵥ x) k := by
  show _ = (A.adjugate *ᵥ A *ᵥ x) j
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl

theorem wiebe_row {A : Matrix ι ι S} {x y v : ι → S} (hA : A *ᵥ x = y) (hy : ∀ i, y i * y i = 0) {i}
    (hv : v ⬝ᵥ x = y i) : (A.updateRow i v).det * ∏ k, y k = A.det * ∏ k, y k := by
  have h0 k : A k ⬝ᵥ x = y k := congrFun hA k
  have h1 j : (A.updateRow i (v - A i)).det * x j * ∏ k ∈ Finset.univ.erase i, y k = 0 := by
    rw [cramer, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    show _ * (A.updateRow i (v - A i) k ⬝ᵥ x) * _ = 0
    by_cases h : k = i
    · simp [h, hv, h0]
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem y (Finset.mem_erase.2 ⟨h, Finset.mem_univ k⟩)
      rw [updateRow_ne h, h0, hc, mul_assoc, ← mul_assoc (y k), hy]; simp
  have h2 : (A.updateRow i (v - A i)).det * ∏ k, y k = 0 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hv, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by linear_combination v j * h1 j
  rw [← sub_add_cancel v (A i), det_updateRow_add, updateRow_eq_self, add_mul, h2, zero_add]

theorem wiebe {A B : Matrix ι ι S} {x y : ι → S} (hA : A *ᵥ x = y) (hB : B *ᵥ x = y) (hy : ∀ i, y i * y i = 0) :
    A.det * ∏ k, y k = B.det * ∏ k, y k := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, ∀ i ∉ s, A i = B i := ⟨.univ, by simp⟩
  induction s using Finset.induction_on generalizing A with
  | empty => rw [show A = B from funext fun i => hs i (by simp)]
  | insert i s _ ih =>
    rw [← wiebe_row (v := B i) hA hy (congrFun hB i)]
    refine ih (funext fun k => ?_) fun k hk => ?_
    · show A.updateRow i (B i) k ⬝ᵥ x = _
      by_cases h : k = i
      · rw [h, updateRow_self]; exact congrFun hB i
      · rw [updateRow_ne h]; exact congrFun hA k
    · by_cases h : k = i
      · simp [h]
      · rw [updateRow_ne h]; exact hs k (by simp [h, hk])

theorem wiebe_mem (I : Ideal S) {A B : Matrix ι ι S} {x y : ι → S} (hA : ∀ i, y i - (A *ᵥ x) i ∈ I)
    (hB : ∀ i, y i - (B *ᵥ x) i ∈ I) (hy : ∀ i, y i * y i ∈ I) : (A.det - B.det) * ∏ k, y k ∈ I := by
  rw [sub_mul, ← Ideal.Quotient.eq, map_mul, map_mul, RingHom.map_det, RingHom.map_det, map_prod]
  have key (A : Matrix ι ι S) (hA : ∀ i, y i - (A *ᵥ x) i ∈ I) :
      (Ideal.Quotient.mk I).mapMatrix A *ᵥ (Ideal.Quotient.mk I ∘ x) = fun k => Ideal.Quotient.mk I (y k) := by
    funext k; rw [Ideal.Quotient.eq.2 (hA k), RingHom.map_mulVec]; rfl
  exact wiebe (key A hA) (key B hB) fun i => by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hy i)
end

theorem free_of_valuation (R N : Type) [CommRing R] [IsDomain R] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [h : Module.IsTorsionFree R N] (_ : ValuationRing R) : Module.Free R N :=
  have : Module.Flat R N := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 h)
  Module.free_of_flat_of_isLocalRing

variable {p : ℕ} [Fact p.Prime] (R : Subring ℂ_[p]) [hR : IsRingOfIntegersOfClosed R]

theorem valuationRing : ValuationRing R := by
  have key (a b : R) (h : ‖a.1‖ ≤ ‖b.1‖) : b ∣ a := by
    refine ⟨⟨_, hR.div a a.2 b b.2 h⟩, Subtype.ext ?_⟩
    exact (mul_div_cancel_of_imp' fun k => norm_le_zero_iff.1 (by rwa [k, norm_zero] at h)).symm
  exact ValuationRing.iff_dvd_total.2 ⟨fun a b => (le_total _ _).imp (key _ _) (key _ _)⟩

theorem exists_retract (s : Set ℂ_[p]) (hs : s.Finite) (h : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ∃ (N : Submodule R ℂ_[p]) (h1 : 1 ∈ N) (l : N →ₗ[R] R), s ⊆ N ∧ l ⟨1, h1⟩ = 1 := by
  let N := Submodule.span R (insert 1 s)
  have h1 : 1 ∈ N := Submodule.subset_span (.inl rfl)
  have hN (x) (hx : x ∈ N) : x ∈ padicComplexIntegers₄ p := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx.elim (· ▸ one_mem _) (h x)
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul r _ _ a => exact mul_mem (hR.le r.2) a
  have : Module.Finite R N := Module.Finite.span_of_finite R (hs.insert 1)
  have : Module.Free R N := free_of_valuation R N (valuationRing R)
  let b := Module.Free.chooseBasis R N
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ ‖(b.repr ⟨1, h1⟩ j).1‖ := by
    by_contra! H
    have := Finset.sum_induction (s := .univ) (fun j => b.repr ⟨1, h1⟩ j • b j) (fun x : N => ‖x.1‖ < 1)
      (fun x y a b => (IsUltrametricDist.norm_add_le_max x.1 y.1).trans_lt (max_lt a b)) (by simp)
      fun j _ => (norm_mul_le (b.repr ⟨1, h1⟩ j).1 (b j).1).trans_lt
        (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (H j) (hN _ (b j).2))
    rw [b.sum_repr] at this
    simp at this
  refine ⟨N, h1, (⟨_, hR.div 1 R.one_mem _ (b.repr ⟨1, h1⟩ j).2 (by simpa using hj)⟩ : R) • b.coord j,
    fun x hx => Submodule.subset_span (.inr hx), Subtype.ext ?_⟩
  exact one_div_mul_cancel (norm_pos_iff.1 (one_pos.trans_le hj))

theorem descend {B K : Type} [Finite B] [Fintype K] (m : K → B → R) (y : B → R) (r : R) (hr : r.1 ≠ 0)
    (c : K → ℂ_[p]) (hc : ∀ k, ‖c k‖ ≤ 1) (h : ∀ b, ‖(y b).1 - ∑ k, c k * (m k b).1‖ ≤ ‖r.1‖) :
    ∃ c' : K → R, ∀ b, ‖(y b).1 - ∑ k, (c' k).1 * (m k b).1‖ ≤ ‖r.1‖ := by
  let d b := ((y b).1 - ∑ k, c k * (m k b).1) / r.1
  obtain ⟨N, h1, l, hs, hl⟩ := exists_retract R (Set.range c ∪ Set.range d) (Set.toFinite _) (by
    rintro _ (⟨k, rfl⟩ | ⟨b, rfl⟩)
    · exact hc k
    · rw [norm_div]; exact div_le_one_of_le₀ (h b) (norm_nonneg _))
  let C k : N := ⟨c k, hs (.inl ⟨k, rfl⟩)⟩
  refine ⟨fun k => l (C k), fun b => ?_⟩
  let e : N := ⟨d b, hs (.inr ⟨b, rfl⟩)⟩
  have : y b • ⟨1, h1⟩ - ∑ k, m k b • C k = r • e := by
    apply Subtype.ext
    simp [e, d, C, Subring.smul_def, mul_div_cancel₀ _ hr, mul_comm]
  have := congrArg (fun x => R.subtype (l x)) this
  simp only [map_sub, map_sum, map_smul, hl, smul_eq_mul, mul_one, map_mul, Subring.subtype_apply,
    mul_comm (m _ b).1] at this
  rw [this, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hR.le (l e).2)

end ArtinSoluble.C.Rec.Symb
