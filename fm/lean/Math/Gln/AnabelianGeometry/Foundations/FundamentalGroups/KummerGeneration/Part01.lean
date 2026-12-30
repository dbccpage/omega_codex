import Mathlib

namespace PadicSections
namespace G
namespace EigenspaceProjection

variable {M V : Type} [Field M] [AddCommGroup V] [Module M V]

noncomputable def prj (l : ℕ) (η : M) (f : V →ₗ[M] V) (a : ℕ) : V →ₗ[M] V :=
  (l : M)⁻¹ • ∑ k ∈ Finset.range l, η ^ (a * k) • f ^ k

theorem sum_shift {X : Type} [AddCommGroup X] (h : ℕ → X) (l : ℕ) (hl : h l = h 0) :
    ∑ k ∈ Finset.range l, h (k + 1) = ∑ k ∈ Finset.range l, h k := by
  have h1 := Finset.sum_range_succ h l
  have h2 := Finset.sum_range_succ' h l
  rw [h2, hl] at h1
  exact add_right_cancel h1

theorem prj_eig {l : ℕ} {ζ : M} (hζ : IsPrimitiveRoot ζ l) (hl0 : 0 < l) (f : V →ₗ[M] V)
    (hf : f ^ l = 1) (a : ℕ) :
    f * prj l ζ⁻¹ f a = ζ ^ a • prj l ζ⁻¹ f a := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hl0.ne'
  have key := sum_shift (fun k => ζ⁻¹ ^ (a * k) • f ^ k) l (by
    simp only [mul_zero, pow_zero, one_smul, hf]
    rw [mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow, one_smul])
  beta_reduce at key
  have e : ∀ k, ζ⁻¹ ^ (a * (k + 1)) • f ^ (k + 1) = ζ⁻¹ ^ a • (ζ⁻¹ ^ (a * k) • (f * f ^ k)) := by
    intro k
    rw [smul_smul, ← pow_add, pow_succ' f k]
    congr 2; ring
  simp only [e] at key
  rw [← Finset.smul_sum] at key
  unfold prj
  rw [mul_smul_comm, Finset.mul_sum]
  simp only [mul_smul_comm]
  rw [smul_comm (ζ ^ a), ← key, smul_smul, smul_smul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, mul_one]

theorem prj_sum {l : ℕ} {ζ : M} (hζ : IsPrimitiveRoot ζ l) (hl0 : 0 < l) (hl : (l : M) ≠ 0)
    (f : V →ₗ[M] V) : ∑ a ∈ Finset.range l, prj l ζ⁻¹ f a = 1 := by
  unfold prj
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range n, (∑ a ∈ Finset.range (n + 1), ζ⁻¹ ^ (a * (i + 1))) • f ^ (i + 1) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hx : ζ⁻¹ ^ (i + 1) ≠ 1 := hζ.inv.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hs : ∑ a ∈ Finset.range (n + 1), ζ⁻¹ ^ (a * (i + 1)) = 0 := by
      simp_rw [mul_comm _ (i + 1), pow_mul]
      rw [geom_sum_eq hx, ← pow_mul, mul_comm, pow_mul, hζ.inv.pow_eq_one, one_pow, sub_self, zero_div]
    rw [hs, zero_smul]
  rw [Finset.sum_eq_zero hz, zero_add]
  simp only [mul_zero, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [smul_smul, inv_mul_cancel₀ hl, one_smul]

theorem prj_comm (l : ℕ) (η : M) (f g : V →ₗ[M] V) (h : g * f = f * g) (a : ℕ) :
    g * prj l η f a = prj l η f a * g := by
  have hc : Commute g f := h
  have : Commute g (prj l η f a) := by
    unfold prj
    exact ((Commute.sum_right _ _ _ fun k _ => (hc.pow_right k).smul_right _)).smul_right _
  exact this

theorem eig_span {l : ℕ} {ζ : M} (hζ : IsPrimitiveRoot ζ l) (hl0 : 0 < l) (hl : (l : M) ≠ 0)
    (R : Finset (V →ₗ[M] V)) (hcomm : ∀ f ∈ R, ∀ g ∈ R, g * f = f * g)
    (hpow : ∀ f ∈ R, f ^ l = 1) (v : V) :
    v ∈ Submodule.span M {w | ∀ f ∈ R, ∃ c : M, f w = c • w} := by
  classical
  induction R using Finset.induction_on generalizing v with
  | empty => exact Submodule.subset_span (by simp)
  | insert f R hfR ih =>
    have ih' := ih (fun a ha b hb => hcomm a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb)) (fun a ha => hpow a (Finset.mem_insert_of_mem ha)) v
    have hv : v = ∑ a ∈ Finset.range l, prj l ζ⁻¹ f a v := by
      rw [← LinearMap.sum_apply, prj_sum hζ hl0 hl f, Module.End.one_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hm : prj l ζ⁻¹ f a v ∈ (Submodule.span M {w | ∀ g ∈ R, ∃ c : M, g w = c • w}).map
        (prj l ζ⁻¹ f a) := Submodule.mem_map_of_mem ih'
    rw [Submodule.map_span] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨w, hw, rfl⟩ g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · refine ⟨ζ ^ a, ?_⟩
      have := congrArg (fun T : V →ₗ[M] V => T w) (prj_eig hζ hl0 g (hpow g (Finset.mem_insert_self _ _)) a)
      simpa using this
    · obtain ⟨c, hc⟩ := hw g hg
      refine ⟨c, ?_⟩
      have := congrArg (fun T : V →ₗ[M] V => T w)
        (prj_comm l ζ⁻¹ f g (hcomm f (Finset.mem_insert_self _ _) g (Finset.mem_insert_of_mem hg)) a)
      simp only [Module.End.mul_apply] at this
      rw [this, hc, map_smul]

end EigenspaceProjection
end G
end PadicSections
