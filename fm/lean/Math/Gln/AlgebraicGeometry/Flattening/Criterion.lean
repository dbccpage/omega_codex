import Gln.AlgebraicGeometry.Flattening.Saturation

open scoped nonZeroDivisors TensorProduct
open MvPolynomial

universe u

namespace FlatteningTheory

namespace Crit

variable {n r : ℕ} {A : Type u} [CommRing A]

lemma unif (S : Submonoid A) {W N : Sub n r A} (hW : W.FG) (h : ∀ w ∈ W, ∃ x ∈ S, x • w ∈ N) :
    ∃ x ∈ S, ∀ w ∈ W, x • w ∈ N := by
  classical
  obtain ⟨T, rfl⟩ := hW
  choose! x hx using h
  refine ⟨∏ t ∈ T, x t, prod_mem fun t ht => (hx t (Submodule.subset_span ht)).1, fun w hw => ?_⟩
  induction hw using Submodule.span_induction with
  | mem t ht =>
    rw [← Finset.prod_erase_mul T x ht, mul_smul]
    exact const_smul_mem₂ _ (hx t (Submodule.subset_span ht)).2
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul p a _ ha => rw [smul_comm]; exact N.smul_mem _ ha

lemma step {L : Sub n r A} {𝔞 : Ideal A} {x : A} {w : Fr n r A} (hw : CoefIn 𝔞 w)
    (h : w ∈ ((𝔞 ⊔ Ideal.span {x}).map (C : A →+* MvPolynomial (Fin n) A)) • L)
    (H : ∀ l ∈ L, (∀ i α, x * (l i).coeff α ∈ 𝔞) →
      x • l ∈ (𝔞.map (C : A →+* MvPolynomial (Fin n) A)) • L) :
    w ∈ (𝔞.map (C : A →+* MvPolynomial (Fin n) A)) • L := by
  rw [Ideal.map_sup, Submodule.sup_smul, Submodule.mem_sup] at h
  obtain ⟨w0, h0, w1, h1, rfl⟩ := h
  rw [Ideal.map_span, Set.image_singleton, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨l, hl, rfl⟩ := h1
  rw [C_smul] at hw ⊢
  refine add_mem h0 (H l hl fun i α => ?_)
  have h2 := sub_mem ((coefIn_iff _ _).1 hw) (Submodule.smul_mono le_rfl le_top h0)
  rw [add_sub_cancel_left] at h2
  simpa using (coefIn_iff _ _).2 h2 i α

end Crit

theorem rowCrit : RowCrit.{u} := by
  intro n r A _ _ L H 𝔞
  induction 𝔞 using IsNoetherian.induction with
  | hgt 𝔞 ih =>
  intro w hw hc
  have key : ∀ x ∉ 𝔞, w ∈ (Ideal.map (C : A →+* MvPolynomial (Fin n) A)
      (𝔞 ⊔ Ideal.span {x})) • L := fun x hx =>
    ih _ (left_lt_sup.2 fun h => hx (h (Ideal.mem_span_singleton_self x))) w hw
      fun i α => Ideal.mem_sup_left (hc i α)
  by_cases hp : Ideal.IsPrime 𝔞
  · obtain ⟨x, hx, h⟩ := Crit.unif (Ideal.primeCompl 𝔞)
      (W := L ⊓ (Ideal.map (C : A →+* MvPolynomial (Fin n) A) 𝔞) • ⊤) (IsNoetherian.noetherian _)
      fun v hv => H 𝔞 hp v hv.1 ((coefIn_iff _ _).2 hv.2)
    exact Crit.step hc (key x hx) fun l hl h1 =>
      h l ⟨hl, (coefIn_iff _ _).1 fun i α => (hp.mem_or_mem (h1 i α)).resolve_left hx⟩
  · rcases Ideal.not_isPrime_iff.1 hp with rfl | ⟨x, hx, y, hy, hxy⟩
    · rwa [Ideal.map_top, Submodule.top_smul]
    refine Crit.step hc (key x hx) fun l hl h1 => ?_
    have h2 := ih (Submodule.comap (LinearMap.mulLeft A x) 𝔞)
      (lt_of_le_not_ge (fun z hz => Ideal.mul_mem_left 𝔞 x hz) fun h => hy (h hxy)) l hl h1
    refine Submodule.smul_induction_on
      (p := fun v => x • v ∈ (Ideal.map (C : A →+* MvPolynomial (Fin n) A) 𝔞) • L) h2 ?_ ?_
    · intro p hp v hv
      rw [← C_smul, smul_smul]
      refine Submodule.smul_mem_smul (mem_map_C_iff.2 fun α => ?_) hv
      rw [coeff_C_mul]
      exact mem_map_C_iff.1 hp α
    · intro a b ha hb
      rw [smul_add]; exact add_mem ha hb

end FlatteningTheory
