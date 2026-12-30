import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open KummerReductionSourceData

theorem comap_mem_of_isConstantBaseChange (k K : Type) [Field k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (h : IsConstantBaseChange k K Q F ι s) (V : B.HPlace (AlgebraicClosure k) F) :
    V.1.comap ι ∈ PlacesOverSubfield (K := K) k := by
  refine ⟨fun htop => V.2.2 ?_, fun a => ?_⟩
  · have : Algebra.adjoin (AlgebraicClosure k) (Set.range ι) ≤
        { carrier := V.1, mul_mem' := fun ha hb => V.1.mul_mem _ _ ha hb,
          add_mem' := fun ha hb => V.1.add_mem _ _ ha hb,
          algebraMap_mem' := fun c => V.2.1 c } := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ V.1.comap ι := by rw [htop]; exact ValuationSubring.mem_top _
      exact hx
    rw [h.2.1] at this
    exact eq_top_iff.2 fun y _ => this (Algebra.mem_top (x := y))
  · rw [ValuationSubring.mem_comap]
    rw [h.1 a]
    exact V.2.1 _


private theorem ringEquiv_iterate_map_add {F : Type} [Field F] (σ : F ≃+* F) (m : ℕ) (x y : F) :
    (⇑σ)^[m] (x + y) = (⇑σ)^[m] x + (⇑σ)^[m] y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, map_add, ih]

private theorem ringEquiv_iterate_map_mul {F : Type} [Field F] (σ : F ≃+* F) (m : ℕ) (x y : F) :
    (⇑σ)^[m] (x * y) = (⇑σ)^[m] x * (⇑σ)^[m] y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, map_mul, ih]

theorem finite_orbit_of_isConstantBaseChange (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ)
    (F : Type) [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (h : IsConstantBaseChange k K Q F ι s) (x : F) :
    {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite := by
  have hx : x ∈ Algebra.adjoin (AlgebraicClosure k) (Set.range ι) := by
    rw [h.2.1]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨b, rfl⟩ := hz
    refine (Set.finite_singleton (ι b)).subset ?_
    rintro _ ⟨m, rfl⟩
    exact Function.iterate_fixed (h.2.2.1 b) m
  | algebraMap a =>
    have hfin : FiniteDimensional k (IntermediateField.adjoin k ({a} : Set (AlgebraicClosure k))) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
    have hf : Finite (IntermediateField.adjoin k ({a} : Set (AlgebraicClosure k))) :=
      Module.finite_of_finite k
    refine ((Set.toFinite (Set.range ((↑) : IntermediateField.adjoin k ({a} : Set (AlgebraicClosure k)) →
      AlgebraicClosure k))).image (algebraMap (AlgebraicClosure k) F)).subset ?_
    rintro _ ⟨m, rfl⟩
    have hit : ∀ m : ℕ, (⇑s.σ)^[m] (algebraMap (AlgebraicClosure k) F a) =
        algebraMap (AlgebraicClosure k) F (a ^ (Q ^ m)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, h.2.2.2, ← map_pow, ← pow_mul, pow_succ]
    rw [hit]
    refine ⟨a ^ (Q ^ m), ⟨⟨a ^ (Q ^ m), pow_mem (IntermediateField.mem_adjoin_simple_self k a) _⟩, rfl⟩, rfl⟩
  | add y z _ _ hy hz =>
    refine (hy.image2 (· + ·) hz).subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, _, ⟨m, rfl⟩, (ringEquiv_iterate_map_add s.σ m y z).symm⟩
  | mul y z _ _ hy hz =>
    refine (hy.image2 (· * ·) hz).subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, _, ⟨m, rfl⟩, (ringEquiv_iterate_map_mul s.σ m y z).symm⟩

end ConstantBaseChange
end G
end PadicSections
