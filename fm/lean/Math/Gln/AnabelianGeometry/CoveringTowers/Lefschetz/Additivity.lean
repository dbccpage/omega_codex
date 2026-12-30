import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Lefschetz

open Function LinearMap

variable {K A B C D : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D] [FiniteDimensional K B]

theorem trace_eq_add_of_exact {i : A →ₗ[K] B} {q : B →ₗ[K] C} (hi : Injective i) (h : Exact i q)
    (hq : Surjective q) {a : Module.End K A} {b : Module.End K B} {c : Module.End K C}
    (ha : ∀ x, b (i x) = i (a x)) (hc : ∀ x, q (b x) = c (q x)) :
    trace K B b = trace K A a + trace K C c := by
  have := Module.Finite.of_injective i hi
  have := Module.Finite.of_surjective q hq
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (range_eq_top.2 hq)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.2 hi)
  replace hs (x) : q (s x) = x := congr($hs x)
  replace hr (x) : r (i x) = x := congr($hr x)
  have hb : b = i ∘ₗ (r ∘ₗ (b - s ∘ₗ q ∘ₗ b)) + s ∘ₗ q ∘ₗ b := by
    ext x
    obtain ⟨y, hy⟩ := (h (b x - s (q (b x)))).1 (by simp [hs])
    change b x = i (r (b x - s (q (b x)))) + s (q (b x))
    rw [← hy, hr, hy, sub_add_cancel]
  rw [congrArg (trace K B) hb, map_add, trace_comp_comm' _ i, trace_comp_comm' _ s]
  congr 2 <;> ext x
  · simp [ha, hr, h.apply_apply_eq_zero]
  · simp [hc, hs]

theorem trace_add_eq_add_of_exact [FiniteDimensional K C] {i : A →ₗ[K] B} {f : B →ₗ[K] C}
    {q : C →ₗ[K] D} (hi : Injective i) (h : Exact i f) (h' : Exact f q) (hq : Surjective q)
    (a : Module.End K A) (b : Module.End K B) (c : Module.End K C) (d : Module.End K D)
    (ha : ∀ x, b (i x) = i (a x)) (hb : ∀ x, f (b x) = c (f x)) (hd : ∀ x, q (c x) = d (q x)) :
    trace K A a + trace K C c = trace K B b + trace K D d := by
  have hc : ∀ x ∈ range f, c x ∈ range f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hb x⟩
  rw [trace_eq_add_of_exact (q := f.rangeRestrict) (c := c.restrict hc) hi
      (fun x => Subtype.ext_iff.trans (h x)) f.surjective_rangeRestrict ha fun x => Subtype.ext (hb x),
    trace_eq_add_of_exact (a := c.restrict hc) (range f).injective_subtype
      (fun x => by simp [h' x]) hq (fun _ => rfl) hd, add_assoc]

theorem trace_pi {ι : Type*} [Fintype ι] (f : ι → ι → Module.End K B) :
    trace K (ι → B) (pi fun i => ∑ j, f i j ∘ₗ proj j) = ∑ i, trace K B (f i i) := by
  classical
  have : (pi fun i => ∑ j, f i j ∘ₗ proj j) =
      ∑ i, single K (fun _ => B) i ∘ₗ ∑ j, f i j ∘ₗ proj (φ := fun _ => B) j :=
    LinearMap.ext fun v => by
      rw [LinearMap.sum_apply]
      exact (Finset.univ_sum_single _).symm
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => (trace_comp_comm' _ _).trans (congrArg _ ?_)
  ext x
  simp [Pi.single_apply, apply_ite]

end MainClauses.AnabelianReciprocity.Tower.Lefschetz
