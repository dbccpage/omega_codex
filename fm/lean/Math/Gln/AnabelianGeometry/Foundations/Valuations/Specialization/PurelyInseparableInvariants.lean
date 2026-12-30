import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.SpecializationDescent
theorem desc {G Ω M : Type} [Group G] [Field Ω] [Field M] [Algebra Ω M] [MulSemiringAction G M] (H : Subgroup G) [Fintype (G ⧸ H)]
    (hst : ∀ (g : G) c, ∃ c', g • algebraMap Ω M c = algebraMap Ω M c')
    (hsep : ∀ g ∉ H, ∃ c, (∀ h ∈ H, h • algebraMap Ω M c = algebraMap Ω M c) ∧ g • algebraMap Ω M c ≠ algebraMap Ω M c) :
    ∃ (n : ℕ) (α la : Fin n → Ω), ∀ v : M, (∀ h ∈ H, h • v = v) →
      v = ∑ i, algebraMap Ω M (α i) * ∑ q : G ⧸ H, q.out • (algebraMap Ω M (la i) * v) ∧
      ∀ i (g : G), g • ∑ q : G ⧸ H, q.out • (algebraMap Ω M (la i) * v) = ∑ q : G ⧸ H, q.out • (algebraMap Ω M (la i) * v) := by
  let Λ : Submonoid (G ⧸ H → M) :=
    { carrier := {φ | ∃ c, (∀ h ∈ H, h • algebraMap Ω M c = algebraMap Ω M c) ∧ φ = fun q => q.out • algebraMap Ω M c}
      one_mem' := ⟨1, by simp, by ext; simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, fun h hh => by rw [map_mul, smul_mul', ha h hh, hb h hh], by ext; simp [smul_mul']⟩ }
  have hout : ∀ (g : G) (v : M), (∀ h ∈ H, h • v = v) → (g : G ⧸ H).out • v = g • v := fun g v hv => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [e, mul_smul, hv _ h.2]
  have h1 : ∀ q : G ⧸ H, ∃ φ ∈ Algebra.adjoin Ω (Λ : Set (G ⧸ H → M)), φ ((1 : G) : G ⧸ H) = 1 ∧ (q ≠ (1 : G) → φ q = 0) := fun q => by
    by_cases hq : q = (1 : G)
    · exact ⟨1, one_mem _, rfl, fun h => absurd hq h⟩
    obtain ⟨c, hc, hne⟩ := hsep q.out fun h => hq (by rw [← q.out_eq', eq_comm, QuotientGroup.eq]; simpa using h)
    obtain ⟨c', e⟩ := hst q.out c
    refine ⟨(c - c')⁻¹ • ((fun q => q.out • algebraMap Ω M c) - algebraMap Ω _ c'),
      Subalgebra.smul_mem _ (sub_mem (Algebra.subset_adjoin (show _ ∈ Λ from ⟨c, hc, rfl⟩)) (Subalgebra.algebraMap_mem _ _)) _, ?_, fun _ => ?_⟩
    · have : c - c' ≠ 0 := fun h => hne (by rw [e, sub_eq_zero.1 h])
      simp only [Pi.smul_apply, Pi.sub_apply, hout 1 _ hc, one_smul, Pi.algebraMap_apply]
      rw [← map_sub, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ this, map_one]
    · simp [e]
  choose φ hφ h1 h0 using h1
  have h2 : ∏ q, φ q ∈ Submodule.span Ω (Λ : Set (G ⧸ H → M)) := by
    have := Algebra.adjoin_eq_span Ω (Λ : Set (G ⧸ H → M))
    rw [Submonoid.closure_eq] at this
    rw [← this]; exact Subalgebra.prod_mem _ fun q _ => hφ q
  obtain ⟨n, α, ψ, e⟩ := Submodule.mem_span_set'.1 h2
  choose la hla hψ using fun i => (ψ i).2
  refine ⟨n, α, la, fun v hv => ⟨?_, fun i g => ?_⟩⟩
  · simp only [Finset.mul_sum, smul_mul']
    rw [Finset.sum_comm]
    have : ∀ q : G ⧸ H, ∑ i, algebraMap Ω M (α i) * (q.out • algebraMap Ω M (la i) * q.out • v) = (∏ p, φ p q) * q.out • v := fun q => by
      rw [← Finset.prod_apply, ← e, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hψ, Pi.smul_apply, Algebra.smul_def (α i), mul_assoc]
    simp only [this]
    rw [Finset.sum_eq_single ((1 : G) : G ⧸ H) (fun q _ hq => by rw [Finset.prod_eq_zero (f := fun p => φ p q) (Finset.mem_univ q) (h0 q hq), zero_mul]) (by simp),
      hout 1 v hv]
    simp [h1]
  · rw [Finset.smul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
    rw [← mul_smul, ← hout _ _ fun h hh => by rw [smul_mul', hla i h hh, hv h hh]]
    congr 2
    exact MulAction.Quotient.mk_smul_out H g q
theorem inv_pow {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosure F M] (p : ℕ) [ExpChar F p] (v : M) (hv : ∀ g : M ≃ₐ[F] M, g v = v) :
    ∃ (n : ℕ) (y : F), algebraMap F M y = v ^ p ^ n := by
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic (perfectClosure F M) M := Algebra.IsAlgebraic.tower_top (K := F) _
  have : IsAlgClosure (perfectClosure F M) M := ⟨inferInstance, inferInstance⟩
  have : IsGalois (perfectClosure F M) M := {}
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := perfectClosure F M) v).2 fun g => hv (g.restrictScalars F)
  obtain ⟨n, x, hx⟩ := (mem_perfectClosure_iff_pow_mem p).1 y.2
  exact ⟨n, x, hx⟩
end PadicSections.G.FunctionFieldLanglands.SpecializationDescent
