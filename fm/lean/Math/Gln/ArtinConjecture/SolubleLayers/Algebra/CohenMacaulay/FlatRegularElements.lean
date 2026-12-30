import Mathlib
namespace ArtinSoluble.FlatRegular
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]

theorem mem_map_of_mul_mem {I J : Ideal A} {a : A} (h : ∀ r, a * r ∈ J ↔ r ∈ I) {b : B}
    (hb : algebraMap A B a * b ∈ J.map (algebraMap A B)) : b ∈ I.map (algebraMap A B) := by
  have key (I : Ideal A) (r : A) : Ideal.Quotient.mk I r ⊗ₜ[A] b = 0 ↔ algebraMap A B r * b ∈ I.map (algebraMap A B) := by
    rw [← (TensorProduct.quotTensorEquivQuotSMul B I).map_eq_zero_iff, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
      Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map, Algebra.smul_def]
    rfl
  let f : A ⧸ I →ₗ[A] A ⧸ J := Submodule.mapQ I J (LinearMap.mulLeft A a) fun r => (h r).2
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun r hr => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((h r).1 (Ideal.Quotient.eq_zero_iff_mem.1 hr))
  simpa using (key I 1).1 ((injective_iff_map_eq_zero _).1 (Module.Flat.rTensor_preserves_injective_linearMap (M := B) f hf) _
    ((key J (a * 1)).2 (by rwa [mul_one])))

variable [IsNoetherianRing A] [IsLocalRing A] {x : B}
  (hx : ∀ y, x * y ∈ (maximalIdeal A).map (algebraMap A B) → y ∈ (maximalIdeal A).map (algebraMap A B))
include hx

theorem of_pow_le {J : Ideal A} {k : ℕ} (hJ : maximalIdeal A ^ k ≤ J) {y : B} (hy : x * y ∈ J.map (algebraMap A B)) :
    y ∈ J.map (algebraMap A B) := by
  induction J using IsNoetherian.induction with | hgt J ih
  by_cases top : J = ⊤
  · simp [top, Ideal.map_top]
  obtain ⟨a, ha, hm⟩ : ∃ a ∉ J, ∀ r ∈ maximalIdeal A, a * r ∈ J := by
    clear ih
    induction k with
    | zero => exact (top (by simpa using hJ)).elim
    | succ k ih =>
      by_cases h : maximalIdeal A ^ k ≤ J
      · exact ih h
      obtain ⟨a, ha, h⟩ := SetLike.not_le_iff_exists.1 h
      exact ⟨a, h, fun r hr => hJ (pow_succ (maximalIdeal A) k ▸ Ideal.mul_mem_mul ha hr)⟩
  have := ih (Ideal.span {a} ⊔ J) (right_lt_sup.2 (by rwa [Ideal.span_singleton_le_iff_mem])) (hJ.trans le_sup_right)
    (Ideal.map_mono le_sup_right hy)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_sup] at this
  obtain ⟨b, j, hj, rfl⟩ := this
  have hb := hx b (mem_map_of_mul_mem (I := maximalIdeal A) (J := J) (a := a) (fun r => ⟨fun h u => ha ((Ideal.mul_unit_mem_iff_mem J u).1 h), hm r⟩)
    (by convert sub_mem hy (Ideal.mul_mem_left _ x hj) using 1; ring))
  refine add_mem (Ideal.map_mono (Ideal.span_singleton_mul_le_iff.2 hm) ?_) hj
  rw [Ideal.map_mul]
  exact Ideal.mul_mem_mul_rev (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self a)) hb

theorem of_le_jacobson [IsNoetherianRing B] (h : (maximalIdeal A).map (algebraMap A B) ≤ Ideal.jacobson ⊥) {J : Ideal A} {y : B}
    (hy : x * y ∈ J.map (algebraMap A B)) : y ∈ J.map (algebraMap A B) := by
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := B ⧸ J.map (algebraMap A B)) _ h).le
    ((Submodule.mem_iInf _).2 fun k => ?_))
  have := of_pow_le hx (le_sup_left : maximalIdeal A ^ k ≤ _ ⊔ J) (Ideal.map_mono le_sup_right hy)
  rw [Ideal.map_sup, Ideal.map_pow, Submodule.mem_sup] at this
  obtain ⟨b, hb, j, hj, rfl⟩ := this
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, add_zero, Ideal.smul_top_eq_map]
  exact Ideal.mem_map_of_mem _ hb

end ArtinSoluble.FlatRegular
