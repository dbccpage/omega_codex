import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Perturbation
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.PerturbationKernel
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.ExactFormSimplePoles
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LogarithmicForms.BoundedPoles
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

private theorem SaMPert_nat (e : ℕ) : e * e = 2 * e.choose 2 + e := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    calc (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
      _ = 2 * (n + n.choose 2) + (n + 1) := by rw [ih]; ring

private theorem mul_succ_div_two_eq_choose_two_add₂ (e : ℕ) : e * (e + 1) / 2 = e.choose 2 + e := by
  have h : e * (e + 1) = 2 * (e.choose 2 + e) := by
    rw [mul_add, mul_one, SaMPert_nat]
    ring
  rw [h, Nat.mul_div_cancel_left _ (by norm_num)]

private theorem SaMPert_smulIn {k F : Type} [Field k] [Field F] [Algebra k F] {B : HDiv k F} {u : F}
    {ω : KaehlerDifferential k F} (hu : InL B u) (hω : FormIn 0 ω) : FormIn B (u • ω) := by
  intro V t ht
  obtain ⟨h, rfl, hh⟩ := hω V t ht
  refine ⟨u * h, by rw [smul_smul], ?_⟩
  rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hh
  rw [map_mul, ← mul_one (V.1.valuation t ^ (-(B V)))]
  exact mul_le_mul' (hu V t ht) hh

theorem perturbationKernelCoefficients_holds : PerturbationKernelCoefficients := by
  intro p k F _ _ _ _ _ hp hp2 hFb hFF B u e hB hu he1 he2 hinf
  classical
  obtain ⟨g, hg⟩ := (CBaseT_base k F hFF).1
  have hfd : FiniteDimensional k (BoundedPoleForms k F B) :=
    (riemannRochForFormsAlgClosed_holds k F (g : ℤ) inferInstance hFF hg B).1
  have hres : ∀ V : HPlace k F, ∃ r : KaehlerDifferential k F →ₗ[k] k, IsResidueMapAt V r :=
    exists_residue_maps k F hFF
  have hmem : ∀ ω, ω ∈ BoundedPoleForms k F B ↔ FormIn B ω := PadicSections.K.FormsBoundedPoles.mem_H0 B
  have hreg : ∀ g' : F, dd (k := k) g' ∈ BoundedPoleForms k F B → FormIn 0 (dd (k := k) g') :=
    fun g' h => MPertReg_formIn0 hres B hB.1 hB.2 g' ((hmem _).1 h)
  let E : Submodule k (KaehlerDifferential k F) :=
    LinearMap.range (KaehlerDifferential.D k F).toLinearMap
  have hE : ∀ ω, ω ∈ E ↔ ∃ g' : F, dd (k := k) g' = ω := fun ω => LinearMap.mem_range
  let f : ℕ → F := fun j => ((e.choose j : ℕ) : F) * u ^ j
  let T : ℕ → BoundedPoleForms k F B →ₗ[k] KaehlerDifferential k F ⧸ E := fun j =>
    E.mkQ ∘ₗ ((LinearMap.lsmul F (KaehlerDifferential k F) (f j)).restrictScalars k) ∘ₗ
      (BoundedPoleForms k F B).subtype
  have hTa : ∀ j (v : BoundedPoleForms k F B), T j v = E.mkQ (f j • (v : KaehlerDifferential k F)) :=
    fun _ _ => rfl
  have hT : ∀ j, e + 1 ≤ j → T j = 0 := by
    intro j hj
    ext v
    rw [hTa, LinearMap.zero_apply]
    have : f j = 0 := by simp [f, Nat.choose_eq_zero_of_lt (by omega : e < j)]
    rw [this, zero_smul, map_zero]
  have hS : {a : k | ∃ v : BoundedPoleForms k F B, v ≠ 0 ∧
      ∑ j ∈ Finset.range (e + 1), a ^ j • T j v = 0}.Infinite := by
    apply hinf.mono
    rintro a ⟨η, hη, hη0, g', hg'⟩
    refine ⟨⟨η, hη⟩, fun h => hη0 (congrArg Subtype.val h), ?_⟩
    simp only [hTa, ← map_smul, ← map_sum]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hE]
    refine ⟨g', ?_⟩
    rw [← hg', add_comm, add_pow, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← algebraMap_smul F (a ^ j), smul_smul]
    congr 1
    simp only [f, one_pow, mul_one, map_pow, mul_pow]
    ring
  obtain ⟨w, hw0, hw⟩ := exists_series_kernel_of_infinite_kernel (e + 1) T hT hS
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hTa,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hE] at h0 h1 h2
  simp [f] at h0 h1 h2
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero, hE] at h1
  rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero,
    hE] at h2
  obtain ⟨g₀, hg₀⟩ := h0
  obtain ⟨g₁, hg₁⟩ := h1
  obtain ⟨g₂, hg₂⟩ := h2
  have hη0mem : dd (k := k) g₀ ∈ BoundedPoleForms k F B := by
    rw [hg₀]
    exact (w 0).2
  have hR0 := hreg g₀ hη0mem
  have hκsa_mem : dd (k := k) g₁ ∈ BoundedPoleForms k F B := by
    rw [hg₁]
    refine add_mem (w 1).2 ?_
    have e1 : ((e : F) * u) • ((w 0 : BoundedPoleForms k F B) : KaehlerDifferential k F) =
        e • (u • ((w 0 : BoundedPoleForms k F B) : KaehlerDifferential k F)) := by
      rw [mul_smul, Nat.cast_smul_eq_nsmul]
    rw [e1]
    refine nsmul_mem ((hmem _).2 (SaMPert_smulIn (mem_riemannRochSpace_iff_inL₃.1 hu) ?_)) e
    rw [← hg₀]
    exact hR0
  refine ⟨g₀, g₁, g₂, ((w 2 : BoundedPoleForms k F B) : KaehlerDifferential k F), ?_, hR0, hreg g₁ hκsa_mem,
    (w 2).2, ?_⟩
  · rw [hg₀]
    intro h
    exact hw0 ((Submodule.coe_eq_zero).1 h)
  · rw [hg₁, hg₀, hg₂, smul_add, smul_smul]
    have hc : ((e * (e + 1) / 2 : ℕ) : F) = ((e.choose 2 : ℕ) : F) + (e : F) := by
      rw [mul_succ_div_two_eq_choose_two_add₂]
      push_cast
      ring
    have hee : (e : F) * (e : F) = 2 * ((e.choose 2 : ℕ) : F) + (e : F) := by
      have := congrArg (Nat.cast : ℕ → F) (SaMPert_nat e)
      push_cast at this
      exact this
    have hcoef : (e : F) * u * ((e : F) * u) - ((e * (e + 1) / 2 : ℕ) : F) * u ^ 2 =
        ((e.choose 2 : ℕ) : F) * u ^ 2 := by
      rw [hc]
      linear_combination u ^ 2 * hee
    rw [← hcoef, sub_smul]
    abel

end G
end PadicSections
