import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.SemilinearFixedBasis

universe u

namespace PadicSections
namespace O

open Polynomial

theorem exists_not_mem_map_sub_self_mem {k V : Type u} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (Q : ℕ) (hQ : 2 ≤ Q) (φ : V →+ V) (hinj : Function.Injective φ)
    (hφ : ∀ (c : k) (v : V), φ (c • v) = c ^ Q • φ v) (W : Submodule k V)
    (hW : ∀ x, φ x ∈ W → x ∈ W) (v : V) (hv : v ∉ W) :
    ∃ u : V, u ∉ W ∧ φ u - u ∈ W := by
  classical
  obtain ⟨w, hw0, hws⟩ : ∃ w : ℕ → V, w 0 = v ∧ ∀ i, w (i + 1) = φ (w i) :=
    ⟨fun i => (⇑φ)^[i] v, rfl, fun i => Function.iterate_succ_apply' _ _ _⟩
  have hex := exists_mem_span_image_Iio_sup w W
  obtain ⟨n, hn, hmin⟩ : ∃ n, w n ∈ Submodule.span k (w '' Set.Iio n) ⊔ W ∧
      ∀ j < n, w j ∉ Submodule.span k (w '' Set.Iio j) ⊔ W :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  rcases n with _ | m
  · have he : w '' Set.Iio 0 = ∅ := by ext x; simp
    rw [he, Submodule.span_empty, bot_sup_eq, hw0] at hn
    exact absurd hn hv
  obtain ⟨s, hs, z, hz, hsz⟩ := Submodule.mem_sup.mp hn
  obtain ⟨a, rfl⟩ := (mem_span_image_Iio_iff_sum_range w (m + 1) s).mp hs
  have ha0 : a 0 ≠ 0 := by
    intro ha0
    choose b hb using fun i : ℕ => IsAlgClosed.exists_pow_nat_eq (a (i + 1)) (by omega : 0 < Q)
    have h1 : φ (∑ i ∈ Finset.range m, b i • w i) = w (m + 1) - z := by
      rw [map_sum]
      simp_rw [hφ, hb, ← hws]
      rw [← hsz, Finset.sum_range_succ' (fun i => a i • w i) m, ha0, zero_smul, add_zero,
        add_sub_cancel_right]
    apply hmin m (Nat.lt_succ_self m)
    have h2 : w m - ∑ i ∈ Finset.range m, b i • w i ∈ W := by
      apply hW
      rw [map_sub, h1, ← hws, sub_sub_cancel]
      exact hz
    have e : w m = ∑ i ∈ Finset.range m, b i • w i + (w m - ∑ i ∈ Finset.range m, b i • w i) := by
      abel
    rw [e]
    exact Submodule.add_mem_sup ((mem_span_image_Iio_iff_sum_range w m _).mpr ⟨b, rfl⟩) h2
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_frobeniusRecursion_eval_eq Q hQ a ha0 m
  obtain ⟨x, hx0, hxs, hxm⟩ : ∃ x : ℕ → k, x 0 = y ^ Q * a 0 ∧
      (∀ i, x (i + 1) = x i ^ Q + y ^ Q * a (i + 1)) ∧ x m = y :=
    ⟨fun i => (FrobeniusRecursionPolynomial Q a i).eval y, by simp only [FrobeniusRecursionPolynomial, eval_mul, eval_C, eval_pow, eval_X]; ring,
      fun i => by simp only [FrobeniusRecursionPolynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring, hy⟩
  refine ⟨∑ i ∈ Finset.range (m + 1), x i • w i, ?_, ?_⟩
  · intro hu
    apply hmin m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ, hxm] at hu
    have e : w m = (-y⁻¹) • ∑ i ∈ Finset.range m, x i • w i +
        y⁻¹ • (∑ i ∈ Finset.range m, x i • w i + y • w m) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hy0, one_smul, neg_smul]; abel
    rw [e]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ ((mem_span_image_Iio_iff_sum_range w m _).mpr ⟨x, rfl⟩)) (W.smul_mem _ hu)
  · have e : φ (∑ i ∈ Finset.range (m + 1), x i • w i) =
        ∑ i ∈ Finset.range (m + 1), x i • w i + y ^ Q • z := by
      rw [map_sum]
      simp_rw [hφ, ← hws]
      rw [Finset.sum_range_succ, hxm, ← hsz, Finset.sum_range_succ' (fun i => x i • w i) m, hx0]
      simp_rw [hxs]
      rw [Finset.sum_range_succ' (fun i => a i • w i) m]
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
      abel
    rw [e, add_sub_cancel_left]
    exact W.smul_mem _ hz

theorem langSemilinearFixedSpan_holds (q : ℕ) : LangSemilinearFixedSpan.{u} q := by
  intro k _ _ _ hq V _ _ _ s hs φ hbij hφ
  classical
  have hQ : 2 ≤ q ^ s := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have hQ0 : 0 < q ^ s := by omega
  let S : Set V := {v | φ v = v}
  let W : Submodule k V := Submodule.span k S
  have hsurjW : ∀ z ∈ W, ∃ w' ∈ W, φ w' = z :=
    span_induction_of_smul_mem S (fun z => ∃ w' ∈ W, φ w' = z) ⟨0, W.zero_mem, map_zero φ⟩
      (fun x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ => ⟨a + b, W.add_mem ha hb, by rw [map_add, hax, hby]⟩)
      (fun c e he => by
        obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hQ0
        exact ⟨d • e, W.smul_mem d (Submodule.subset_span he),
          by rw [hφ, hd, show φ e = e from he]⟩)
  have hW : ∀ x, φ x ∈ W → x ∈ W := by
    intro x hx
    obtain ⟨w', hw', hw'x⟩ := hsurjW _ hx
    rw [← hbij.1 hw'x]; exact hw'
  have hAS : ∀ z ∈ W, ∃ w' ∈ W, φ w' - w' = z :=
    span_induction_of_smul_mem S (fun z => ∃ w' ∈ W, φ w' - w' = z) ⟨0, W.zero_mem, by simp⟩
      (fun x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩ =>
        ⟨a + b, W.add_mem ha hb, by rw [map_add, ← hax, ← hby]; abel⟩)
      (fun c e he => by
        have h1 : (X + C c : k[X]).degree < (X ^ (q ^ s) : k[X]).degree := by
          rw [degree_X_add_C, degree_X_pow]; exact_mod_cast (by omega : 1 < q ^ s)
        have hdeg : (X ^ (q ^ s) - X - C c : k[X]).degree ≠ 0 := by
          rw [sub_sub, degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
          exact_mod_cast (by omega : q ^ s ≠ 0)
        obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
        refine ⟨t • e, W.smul_mem t (Submodule.subset_span he), ?_⟩
        rw [hφ, show φ e = e from he, ← sub_smul]
        have h2 := ht.eq_zero
        simp only [eval_sub, eval_pow, eval_X, eval_C] at h2
        rw [show t ^ (q ^ s) - t = c by linear_combination h2])
  have htop : W = ⊤ := by
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun x _ => h x)
    obtain ⟨u, hu, hφu⟩ := exists_not_mem_map_sub_self_mem (q ^ s) hQ φ hbij.1 hφ W hW v hv
    obtain ⟨w', hw', hw'e⟩ := hAS _ hφu
    apply hu
    have hfix : u - w' ∈ W := Submodule.subset_span (show φ (u - w') = u - w' by
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; exact hw'e.symm)
    simpa using W.add_mem hfix hw'
  obtain ⟨t, hts, htspan, hli⟩ := exists_linearIndependent k S
  have hsp : ⊤ ≤ Submodule.span k (Set.range ((↑) : t → V)) := by
    rw [Subtype.range_coe, htspan]; exact htop.ge
  have : Finite t := hli.finite
  letI := Fintype.ofFinite t
  refine ⟨Fintype.card t, (Module.Basis.mk hli hsp).reindex (Fintype.equivFin t), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact hts ((Fintype.equivFin t).symm i).2

end O
end PadicSections
