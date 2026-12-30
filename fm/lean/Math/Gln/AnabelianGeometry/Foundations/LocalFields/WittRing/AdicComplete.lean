import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.LocalRing

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

theorem smodEq_span_prime_pow_iff_dvd (W0 : Subring (PadicAlgCl p)) (n : ℕ) (x y : W0) :
    x ≡ y [SMOD ((Ideal.span {(p : W0)}) ^ n • ⊤ : Submodule W0 W0)] ↔ (p : W0) ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem isCompact_of_padicInt_basis (W0 : Subring (PadicAlgCl p))
    (hR : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ W0) (f : ℕ) (b : Fin f → W0)
    (hb : ∀ x : W0, ∃ a : Fin f → ℤ_[p],
      (x : PadicAlgCl p) = ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p)) :
    IsCompact (W0 : Set (PadicAlgCl p)) := by
  set g : (Fin f → ℤ_[p]) → PadicAlgCl p := fun a =>
    ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p) with hg
  have cι : Continuous (fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) :=
    (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  have hcont : Continuous g :=
    continuous_finsetSum _ (fun i _ => (cι.comp (continuous_apply i)).mul continuous_const)
  have heq : (W0 : Set (PadicAlgCl p)) = Set.range g := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := hb ⟨y, hy⟩
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩
      exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hR _) (b i).2
  rw [heq]
  exact isCompact_range hcont

open Filter Topology in
theorem isAdicComplete_of_isCompact (W0 : Subring (PadicAlgCl p)) (hn : ∀ x ∈ W0, ‖x‖ ≤ 1)
    (hloc : ∀ x : W0, IsUnit x ∨ (p : W0) ∣ x) (hcpt : IsCompact (W0 : Set (PadicAlgCl p))) :
    IsAdicComplete (Ideal.span {(p : W0)}) W0 := by
  have hpl := norm_prime_padicAlgCl_lt_one₃ (p := p)
  have hpn : 0 ≤ ‖(p : PadicAlgCl p)‖ := norm_nonneg _
  have key : ∀ n (x y : W0), x ≡ y [SMOD ((Ideal.span {(p : W0)}) ^ n • ⊤ : Submodule W0 W0)] ↔
      ‖(x : PadicAlgCl p) - y‖ ≤ ‖(p : PadicAlgCl p)‖ ^ n := by
    intro n x y
    rw [smodEq_span_prime_pow_iff_dvd, ← norm_le_norm_prime_pow_iff_dvd W0 hn hloc n (x - y), norm_pow]
    simp
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have h : ∀ n, ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ ^ n := fun n => by
      have := (key n x 0).mp (hx n)
      simpa using this
    have h0 : ‖(x : PadicAlgCl p)‖ ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hpn hpl) h
    exact Subtype.ext (by simpa using norm_le_zero_iff.mp h0)
  · intro u hu
    have hd : ∀ m n, m ≤ n → ‖(u m : PadicAlgCl p) - u n‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m :=
      fun m n h => (key m _ _).mp (hu h)
    have hc : CauchySeq (fun n => (u n : PadicAlgCl p)) :=
      cauchySeq_of_le_geometric (‖(p : PadicAlgCl p)‖) 1 hpl (fun n => by
        rw [dist_eq_norm, one_mul]; exact hd n (n + 1) (by omega))
    obtain ⟨L, hL, hlim⟩ := cauchySeq_tendsto_of_isComplete hcpt.isComplete (fun n => (u n).2) hc
    refine ⟨⟨L, hL⟩, fun n => (key n _ _).mpr ?_⟩
    have ht : Tendsto (fun m => ‖(u n : PadicAlgCl p) - u m‖) atTop (𝓝 ‖(u n : PadicAlgCl p) - L‖) :=
      (tendsto_const_nhds.sub hlim).norm
    exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨n, fun m hm => hd n m hm⟩)

end Hzk
end G
end PadicSections
