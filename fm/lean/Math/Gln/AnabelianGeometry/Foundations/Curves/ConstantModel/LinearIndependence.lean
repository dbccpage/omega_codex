import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.Algebraicity

noncomputable section

open Classical

namespace PadicSections.G.FreeGeneratorSpan

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem span_rep {K A : Type} [Field K] [Field A] [Algebra K A] (E : IntermediateField K A)
    {S : Type} [Field S] [Algebra S A] {w : A} (hw : w ∈ Algebra.adjoin S (E : Set A)) :
    ∃ (m : ℕ) (ℓ : Fin m → S) (φ : Fin m → A), (∀ β, φ β ∈ E) ∧ w = ∑ β, ℓ β • φ β := by
  have hw' : w ∈ Submodule.span S (Submonoid.closure (E : Set A) : Set A) := by
    rw [← Algebra.adjoin_eq_span]
    exact hw
  obtain ⟨m, ℓ, g, hg⟩ := Submodule.mem_span_set'.1 hw'
  refine ⟨m, ℓ, fun β => (g β : A), fun β => ?_, hg.symm⟩
  exact (Submonoid.closure_le (S := E.toSubfield.toSubmonoid)).2 (fun z hz => hz) (g β).2

theorem free_gen {L0 : Type} [Field L0] [IsAlgClosed L0] [Algebra L0 Ω] (C : Cv k Ω)
    (hC : C.IsCurveModel) [Algebra L0 C.F] [IsScalarTower L0 Ω C.F] (L : Subfield k) (J : Finset C.F)
    (hJg : Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) =
      C.FunctionSubfieldOver (k0 k k Ω))
    (hJd : ∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y])
    (h5 : ∀ z : L0, algebraMap L0 C.F z ∈ iF C L)
    (hbot : ∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap L0 C.F))
    (n : ℕ) (x : Fin n → C.F) (hx : ∀ i, x i ∈ PadicSections.G.ConstantModelFreeness.F1 C L J)
    (hfree : ∀ c : Fin n → k, (∀ i, c i ∈ L) → ∑ i, c i • x i = 0 → ∀ i, c i = 0) :
    LinearIndependent Ω x := by
  obtain ⟨x₀, hx₀J, hx₀'⟩ := PadicSections.G.AlgebraicOfDependence.x0_exists C hC J hJg
  have hJa := PadicSections.G.AlgebraicOfDependence.isAlgebraic_adjoin_singleton_of_nonconstant C hC hbot J hJd x₀ hx₀J hx₀'
  set E2 := IntermediateField.adjoin L0 (J : Set C.F) with hE2
  set IL := iF C L with hIL
  set R := Algebra.adjoin IL (E2 : Set C.F) with hR
  have hF1R : ∀ z ∈ PadicSections.G.ConstantModelFreeness.F1 C L J, ∃ u ∈ R, ∃ v ∈ R, v ≠ 0 ∧ z = u / v := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.1 hz
    have hle : Subring.closure ((IL : Set C.F) ∪ (J : Set C.F)) ≤ R.toSubring := by
      apply Subring.closure_le.2
      rintro w (hw | hw)
      · exact Subalgebra.algebraMap_mem R (⟨w, hw⟩ : IL)
      · exact Algebra.subset_adjoin (IntermediateField.subset_adjoin L0 _ hw)
    by_cases hv0 : v = 0
    · refine ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, ?_⟩
      rw [hv0, div_zero, zero_div]
    · exact ⟨u, hle hu, v, hle hv, hv0, rfl⟩
  choose u hu v hv hv0 hxuv using fun i => hF1R (x i) (hx i)
  set d := ∏ i, v i with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hv0 i
  have hwR : ∀ i, x i * d ∈ R := by
    intro i
    have : x i * d = u i * ∏ j ∈ Finset.univ.erase i, v j := by
      rw [hxuv i, hd, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)]
      field_simp [hv0 i]
    rw [this]
    exact R.mul_mem (hu i) (Subalgebra.prod_mem _ fun j _ => hv j)
  choose m ℓ φ hφ hwrep using fun i => span_rep E2 (hwR i)
  let Φs : Set C.F := ⋃ i, Set.range (φ i)
  have hΦs : Φs.Finite := Set.finite_iUnion fun i => Set.finite_range _
  let W : Submodule L0 C.F := Submodule.span L0 Φs
  haveI : FiniteDimensional L0 W := FiniteDimensional.span_of_finite L0 hΦs
  let b := Module.finBasis L0 W
  let ψ : Fin (Module.finrank L0 W) → C.F := fun γ => (b γ : C.F)
  have hWE : ∀ z ∈ W, z ∈ E2 := by
    intro z hz
    have : W ≤ E2.toSubalgebra.toSubmodule := by
      apply Submodule.span_le.2
      rintro _ ⟨_, ⟨i, rfl⟩, ⟨β, rfl⟩⟩
      exact hφ i β
    exact this hz
  have hψE : ∀ γ, ψ γ ∈ E2 := fun γ => hWE _ (b γ).2
  have hψli : LinearIndependent L0 ψ := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hφW : ∀ i β, φ i β ∈ W := fun i β => Submodule.subset_span (Set.mem_iUnion.2 ⟨i, β, rfl⟩)
  let lam : Fin n → Fin (Module.finrank L0 W) → C.F := fun i γ =>
    ∑ β, (ℓ i β : C.F) * algebraMap L0 C.F (b.repr ⟨φ i β, hφW i β⟩ γ)
  have hlamIL : ∀ i γ, lam i γ ∈ IL := fun i γ =>
    IL.sum_mem fun β _ => IL.mul_mem (ℓ i β).2 (h5 _)
  have hwlam : ∀ i, x i * d = ∑ γ, lam i γ * ψ γ := by
    intro i
    rw [hwrep i]
    have hφi : ∀ β, φ i β = ∑ γ, algebraMap L0 C.F (b.repr ⟨φ i β, hφW i β⟩ γ) * ψ γ := by
      intro β
      have h2 := congrArg Subtype.val (b.sum_repr ⟨φ i β, hφW i β⟩)
      rw [Submodule.coe_sum] at h2
      simp only [Submodule.coe_smul, Algebra.smul_def] at h2
      exact h2.symm
    simp only [lam, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]
    conv_lhs => rw [hφi β]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    ring
  rw [Fintype.linearIndependent_iff]
  intro ω hω i0
  have hsum0 : ∑ γ, (∑ i, algebraMap Ω C.F (ω i) * lam i γ) * ψ γ = 0 := by
    have h1 : ∑ i, ω i • (x i * d) = 0 := by
      simp_rw [← smul_mul_assoc]
      rw [← Finset.sum_mul, hω, zero_mul]
    rw [← h1]
    simp_rw [hwlam, Finset.smul_sum, Algebra.smul_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hlamΩ : ∀ i γ, ∃ c : k, c ∈ L ∧ algebraMap k C.F c = lam i γ := fun i γ => hlamIL i γ
  choose c hcL hc using hlamΩ
  have hlamc : ∀ i γ, lam i γ = algebraMap Ω C.F (algebraMap k Ω (c i γ)) := by
    intro i γ
    rw [← hc, IsScalarTower.algebraMap_apply k Ω C.F]
  have ha := PadicSections.G.LinearDisjointnessTransfer.disj_gen hC.1.2.2 (J : Set C.F) x₀ hx₀J hx₀' hJa ψ hψE hψli
    (fun γ => ∑ i, ω i * algebraMap k Ω (c i γ)) (by
      rw [← hsum0]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hlamc])
  let vv : Fin n → Fin (Module.finrank L0 W) → IL := fun i γ => ⟨lam i γ, hlamIL i γ⟩
  have hvv : LinearIndependent IL vv := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgL : ∀ i, ∃ c' : k, c' ∈ L ∧ algebraMap k C.F c' = (g i : C.F) := fun i => (g i).2
    choose c' hc'L hc' using hgL
    have hgz : ∀ γ, ∑ i, (g i : C.F) * lam i γ = 0 := by
      intro γ
      have := congrArg (fun f => ((f γ : IL) : C.F)) hg
      simpa [vv, Finset.sum_apply] using this
    have hxs : ∑ i, c' i • x i = 0 := by
      have h2 : (∑ i, c' i • x i) * d = 0 := by
        rw [Finset.sum_mul]
        simp_rw [Algebra.smul_def, mul_assoc, hwlam, hc', Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun γ _ => ?_
        have e3 : ∑ x, (g x : C.F) * (lam x γ * ψ γ) = (∑ x, (g x : C.F) * lam x γ) * ψ γ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [e3, hgz γ, zero_mul]
      exact (mul_eq_zero.1 h2).resolve_right hd0
    have := hfree c' hc'L hxs i
    apply Subtype.ext
    rw [← hc' i, this, map_zero]
    rfl
  have hω' := PadicSections.G.LinearDisjointnessTransfer.eq_zero_of_linearIndependent_algebraMap vv hvv (fun i => algebraMap Ω C.F (ω i)) (by
    intro γ
    have := congrFun ha γ
    simp only [Pi.zero_apply] at this
    have h3 : algebraMap Ω C.F (∑ i, ω i * algebraMap k Ω (c i γ)) = 0 := by rw [this, map_zero]
    rw [← h3, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hlamc]
    rfl)
  have := congrFun hω' i0
  exact (algebraMap Ω C.F).injective (by simpa using this)

end PadicSections.G.FreeGeneratorSpan
