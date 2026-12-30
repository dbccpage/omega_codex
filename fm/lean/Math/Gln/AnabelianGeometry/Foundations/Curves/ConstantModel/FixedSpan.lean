import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.FixedConstants
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.Reduction

noncomputable section

open Classical

namespace PadicSections.G.LiftFixedSpan

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem rep_of_mem (C : Cv k Ω) {x : C.F} (hx : x ∈ Algebra.adjoin Ω (C.F₀ : Set C.F)) :
    ∃ (n : ℕ) (μ : Fin n → Ω) (d : Fin n → C.F), (∀ i, d i ∈ C.F₀) ∧ x = ∑ i, μ i • d i := by
  have hx' : x ∈ Submodule.span Ω (Submonoid.closure (C.F₀ : Set C.F) : Set C.F) := by
    rw [← Algebra.adjoin_eq_span]
    exact hx
  obtain ⟨n, μ, g, hg⟩ := Submodule.mem_span_set'.1 hx'
  refine ⟨n, μ, fun i => (g i : C.F), fun i => ?_, hg.symm⟩
  exact (Submonoid.closure_le (S := C.F₀.toSubmonoid)).2 (fun z hz => hz) (g i).2

theorem mem_of_rep (C : Cv k Ω) {n : ℕ} (μ : Fin n → Ω) (d : Fin n → C.F) (hd : ∀ i, d i ∈ C.F₀) :
    ∑ i, μ i • d i ∈ Algebra.adjoin Ω (C.F₀ : Set C.F) :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (hd i)) (μ i)

theorem act (C : Cv k Ω) (hC : C.IsCurveModel) (σ : Ω ≃ₐ[k] Ω) {n : ℕ} (μ : Fin n → Ω) (d : Fin n → C.F)
    (hd : ∀ i, d i ∈ C.F₀) : (C.lift σ).σ (∑ i, μ i • d i) = ∑ i, σ (μ i) • d i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, (hC.2.2.2.2.2.2.1 σ).1, (hC.2.2.2.2.2.2.1 σ).2 _ (hd i),
    ← Algebra.smul_def]

theorem lift_mem (C : Cv k Ω) (hC : C.IsCurveModel) (σ : Ω ≃ₐ[k] Ω) {x : C.F}
    (hx : x ∈ Algebra.adjoin Ω (C.F₀ : Set C.F)) :
    (C.lift σ).σ x ∈ Algebra.adjoin Ω (C.F₀ : Set C.F) := by
  obtain ⟨n, μ, d, hd, rfl⟩ := rep_of_mem C hx
  rw [act C hC σ μ d hd]
  exact mem_of_rep C _ d hd

theorem fix_span (C : Cv k Ω) (hC : C.IsCurveModel) [IsAlgClosed k] [IsAlgClosed Ω]
    (htr : Cardinal.aleph0 ≤ Algebra.trdeg k Ω) {x : C.F}
    (hx : x ∈ Algebra.adjoin Ω (C.F₀ : Set C.F)) (hfix : ∀ σ : Ω ≃ₐ[k] Ω, (C.lift σ).σ x = x) :
    x ∈ C.F₀ := by
  obtain ⟨n, μ, d, hd, rfl⟩ := rep_of_mem C hx
  have hk' : ∀ c : k, algebraMap k C.F c ∈ C.F₀ := hC.2.2.2.1
  let F0k : Submodule k C.F :=
    { carrier := C.F₀
      add_mem' := fun ha hb => C.F₀.add_mem ha hb
      zero_mem' := C.F₀.zero_mem
      smul_mem' := fun c z hz => by
        rw [Algebra.smul_def]
        exact C.F₀.mul_mem (hk' c) hz }
  let W : Submodule k C.F := Submodule.span k (Set.range d)
  have hW : W ≤ F0k := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hd i)
  haveI : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range d)
  let b := Module.finBasis k W
  have hdW : ∀ i, d i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hdi : ∀ i, d i = ∑ l, (b.repr ⟨d i, hdW i⟩ l) • ((b l : W) : C.F) := by
    intro i
    have := b.sum_repr ⟨d i, hdW i⟩
    have h2 := congrArg (Subtype.val) this
    rw [Submodule.coe_sum] at h2
    simpa using h2.symm
  let ν : Fin (Module.finrank k W) → Ω :=
    fun l => ∑ i, μ i * algebraMap k Ω (b.repr ⟨d i, hdW i⟩ l)
  have hsum : ∑ i, μ i • d i = ∑ l, ν l • ((b l : W) : C.F) := by
    have : ∀ i, μ i • d i = ∑ l, (μ i * algebraMap k Ω (b.repr ⟨d i, hdW i⟩ l)) • ((b l : W) : C.F) := by
      intro i
      conv_lhs => rw [hdi i]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_smul, algebraMap_smul]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_smul]
  have hbF : ∀ l, ((b l : W) : C.F) ∈ C.F₀ := fun l => hW (b l).2
  have hindk : LinearIndependent k (fun l => ((b l : W) : C.F)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hindΩ : LinearIndependent Ω (fun l => ((b l : W) : C.F)) :=
    hC.2.2.2.2.2.1 _ _ hbF hindk
  have hνfix : ∀ l, ∀ σ : Ω ≃ₐ[k] Ω, σ (ν l) = ν l := by
    intro l σ
    have h1 := hfix σ
    rw [hsum, act C hC σ ν _ hbF] at h1
    have h2 : ∑ l, (σ (ν l) - ν l) • ((b l : W) : C.F) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
    have := (Fintype.linearIndependent_iff.1 hindΩ) _ h2 l
    exact sub_eq_zero.1 this
  rw [hsum]
  refine C.F₀.sum_mem fun l _ => ?_
  obtain ⟨c, hc⟩ := PadicSections.G.TranscendentalAutomorphismFix.aut_fix htr (ν l) (hνfix l)
  rw [← hc, algebraMap_smul]
  rw [Algebra.smul_def]
  exact C.F₀.mul_mem (hk' c) (hbF l)

end PadicSections.G.LiftFixedSpan
