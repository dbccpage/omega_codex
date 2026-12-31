import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFiniteness

lemma dedekind {E M : Type} [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] :
    ∃ (s : Finset M) (c : M → M), ∀ g : M ≃ₐ[E] M, ∑ a ∈ s, c a * g a = if g = 1 then 1 else 0 := by
  let G := M ≃ₐ[E] M
  let v : M → (G → M) := fun a g => g a
  let W : Submodule M (G → M) := Submodule.span M (Set.range v)
  have hW : W = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφne, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    let c : G → M := fun g => φ (Pi.single g 1)
    have hφx : ∀ x : G → M, φ x = ∑ g, c g * x g := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have hv : ∀ a : M, ∑ g, c g * g a = 0 := by
      intro a
      have : φ (v a) ∈ (W.map φ) := Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, rfl⟩)
      rw [hφ, Submodule.mem_bot] at this
      rw [← this, hφx]
    let ι : G → (M →* M) := fun g => (g : M ≃ₐ[E] M).toRingEquiv.toMonoidHom
    have hι : Function.Injective ι := fun g h e => AlgEquiv.ext fun x => DFunLike.congr_fun e x
    have hli : LinearIndependent M (fun g : G => ((ι g : M →* M) : M → M)) :=
      (linearIndependent_monoidHom M M).comp ι hι
    have hc : c = 0 := by
      have := Fintype.linearIndependent_iff.1 hli c (by
        funext a
        simpa [Finset.sum_apply, ι, mul_comm] using hv a)
      funext g; exact this g
    apply hφne
    refine LinearMap.ext fun x => ?_
    rw [hφx]
    simp [hc]
  have hmem : (fun g : G => if g = 1 then (1 : M) else 0) ∈ W := by rw [hW]; trivial
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  refine ⟨f.support, f, fun g => ?_⟩
  have := congrFun hf g
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]

end ArtinGaloisProofs.CoefficientLatticeFiniteness
