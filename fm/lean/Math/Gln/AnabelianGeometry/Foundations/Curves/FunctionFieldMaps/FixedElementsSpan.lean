import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.FixedSpan

noncomputable section

open Classical

namespace PadicSections.G.FixedSpanConstants

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LiftFixedSpan

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem k0_mem (c : k) : algebraMap k Ω c ∈ k0 K k Ω := ⟨c, rfl⟩

theorem fix_span' (C : Cv K Ω) (hC : C.IsCurveModel) [IsAlgClosed k] [IsAlgClosed Ω]
    (htr : Cardinal.aleph0 ≤ Algebra.trdeg k Ω) {x : C.F}
    (hx : x ∈ Algebra.adjoin Ω (C.F₀ : Set C.F))
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → (C.lift σ).σ x = x) :
    x ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
  obtain ⟨n, μ, d, hd, rfl⟩ := rep_of_mem C hx
  have hk' : ∀ c : K, algebraMap K C.F c ∈ C.F₀ := hC.2.2.2.1
  let F0k : Submodule K C.F :=
    { carrier := C.F₀
      add_mem' := fun ha hb => C.F₀.add_mem ha hb
      zero_mem' := C.F₀.zero_mem
      smul_mem' := fun c z hz => by
        rw [Algebra.smul_def]
        exact C.F₀.mul_mem (hk' c) hz }
  let W : Submodule K C.F := Submodule.span K (Set.range d)
  have hW : W ≤ F0k := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hd i)
  haveI : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range d)
  let b := Module.finBasis K W
  have hdW : ∀ i, d i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hdi : ∀ i, d i = ∑ l, (b.repr ⟨d i, hdW i⟩ l) • ((b l : W) : C.F) := by
    intro i
    have := b.sum_repr ⟨d i, hdW i⟩
    have h2 := congrArg (Subtype.val) this
    rw [Submodule.coe_sum] at h2
    simpa using h2.symm
  let ν : Fin (Module.finrank K W) → Ω :=
    fun l => ∑ i, μ i * algebraMap K Ω (b.repr ⟨d i, hdW i⟩ l)
  have hsum : ∑ i, μ i • d i = ∑ l, ν l • ((b l : W) : C.F) := by
    have : ∀ i, μ i • d i =
        ∑ l, (μ i * algebraMap K Ω (b.repr ⟨d i, hdW i⟩ l)) • ((b l : W) : C.F) := by
      intro i
      conv_lhs => rw [hdi i]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_smul, algebraMap_smul]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_smul]
  have hbF : ∀ l, ((b l : W) : C.F) ∈ C.F₀ := fun l => hW (b l).2
  have hindk : LinearIndependent K (fun l => ((b l : W) : C.F)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hindΩ : LinearIndependent Ω (fun l => ((b l : W) : C.F)) :=
    hC.2.2.2.2.2.1 _ _ hbF hindk
  have hνfix : ∀ l, ∀ σ : Ω ≃ₐ[k] Ω, σ (ν l) = ν l := by
    intro l σ
    have h1 := hfix (restrictScalarsAutHom K k Ω σ) (by
      rintro c ⟨a, rfl⟩
      exact σ.commutes a)
    rw [hsum, act C hC _ ν _ hbF] at h1
    have h2 : ∑ l, ((restrictScalarsAutHom K k Ω σ) (ν l) - ν l) • ((b l : W) : C.F) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
    have := (Fintype.linearIndependent_iff.1 hindΩ) _ h2 l
    exact sub_eq_zero.1 this
  rw [hsum]
  refine Subfield.sum_mem _ fun l _ => ?_
  obtain ⟨c, hc⟩ := PadicSections.G.TranscendentalAutomorphismFix.aut_fix htr (ν l) (hνfix l)
  rw [← hc, Algebra.smul_def]
  refine Subfield.mul_mem _ (Subfield.subset_closure (Or.inr ⟨_, k0_mem c, rfl⟩))
    (Subfield.subset_closure (Or.inl (hbF l)))

end PadicSections.G.FixedSpanConstants
