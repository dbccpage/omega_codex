import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.ConstantsEmbedding

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {p : ℕ}

section Adj
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem sub_coe_add {F : Type} [Field F] {S : Subfield F} (a b : S) :
    ((a + b : S) : F) = (a : F) + (b : F) := rfl

theorem adjoin_top {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) (y : Cl K) :
    letI := kummerFieldConstantsAlgebra hE y
    Algebra.adjoin (AlgebraicClosure kk) (Set.range (ιL p y) ∪ {(⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y)}) = ⊤ := by
  letI := kummerFieldConstantsAlgebra hE y
  set A := Algebra.adjoin (AlgebraicClosure kk) (Set.range (ιL p y) ∪ {(⟨y, y_mem p y⟩ : ConstantsAndKummerRootField p y)})
  have key : ∀ z ∈ Algebra.adjoin K ((ClosureConstantField (K := K) p : Set (Cl K)) ∪ {y}),
      ∃ h : z ∈ ConstantsAndKummerRootField p y, (⟨z, h⟩ : ConstantsAndKummerRootField p y) ∈ A := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · refine ⟨closureConstantField_le₂ p y hx, ?_⟩
        have : (⟨x, closureConstantField_le₂ p y hx⟩ : ConstantsAndKummerRootField p y) =
            algebraMap (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) (epR Fact.out hE ⟨x, hx⟩) := by
          apply Subtype.ext
          rw [kummerFieldConstantsAlgebra_algebraMap, RingEquiv.symm_apply_apply]
        rw [this]; exact A.algebraMap_mem _
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨y_mem p x, Algebra.subset_adjoin (Or.inr rfl)⟩
    | algebraMap r =>
      refine ⟨K_mem p y r, Algebra.subset_adjoin (Or.inl ⟨r, ?_⟩)⟩
      exact Subtype.ext (ιL_coe y r)
    | add x1 x2 _ _ h1 h2 =>
      obtain ⟨hx1, h1⟩ := h1
      obtain ⟨hx2, h2⟩ := h2
      refine ⟨(ConstantsAndKummerRootField p y).add_mem hx1 hx2, ?_⟩
      have e : (⟨x1 + x2, (ConstantsAndKummerRootField p y).add_mem hx1 hx2⟩ : ConstantsAndKummerRootField p y) = ⟨x1, hx1⟩ + ⟨x2, hx2⟩ :=
        Subtype.ext (sub_coe_add (S := ConstantsAndKummerRootField p y) ⟨x1, hx1⟩ ⟨x2, hx2⟩).symm
      rw [e]; exact A.add_mem h1 h2
    | mul x1 x2 _ _ h1 h2 =>
      obtain ⟨hx1, h1⟩ := h1
      obtain ⟨hx2, h2⟩ := h2
      refine ⟨(ConstantsAndKummerRootField p y).mul_mem hx1 hx2, ?_⟩
      have e : (⟨x1 * x2, (ConstantsAndKummerRootField p y).mul_mem hx1 hx2⟩ : ConstantsAndKummerRootField p y) = ⟨x1, hx1⟩ * ⟨x2, hx2⟩ :=
        Subtype.ext (sub_coe_mul (S := ConstantsAndKummerRootField p y) ⟨x1, hx1⟩ ⟨x2, hx2⟩).symm
      rw [e]; exact A.mul_mem h1 h2
  rw [eq_top_iff]
  intro x _
  have hx : (x : Cl K) ∈ Algebra.adjoin K ((ClosureConstantField (K := K) p : Set (Cl K)) ∪ {y}) := by
    have h1 : (x : Cl K) ∈
        (IntermediateField.adjoin K ((ClosureConstantField (K := K) p : Set (Cl K)) ∪ {y})).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, ← Set.union_assoc]; exact x.2
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun z _ => Algebra.IsAlgebraic.isAlgebraic (R := K) z)]
    exact h1
  obtain ⟨h, hA⟩ := key _ hx
  exact hA

end Adj


section One
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem sub_coe_pow {F : Type} [Field F] {S : Subfield F} (a : S) (n : ℕ) :
    ((a ^ n : S) : F) = (a : F) ^ n := rfl

theorem oneData_cl [Finite kk] [CharP kk p] [Algebra kk K] {ep : Cl K → AlgebraicClosure kk}
    (hE : IsConstantsRingBijection p kk (Cl K) ep)
    (hep : ∀ x : kk, ep (algebraMap K (Cl K) (algebraMap kk K x)) = algebraMap kk (AlgebraicClosure kk) x)
    {Q : ℕ} {b : K} {y : Cl K} (hY : IsKummerRootData p Q b y) (ga : GK K)
    (hga : ∀ x ∈ kSet (K := K) p, ga x = x ^ Q)
    (hFun : B.IsFunField (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y))
    (σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)) (hσ : ∀ x : ConstantsAndKummerRootField p y, ((σ.σ x : ConstantsAndKummerRootField p y) : Cl K) = ga x) :
    letI := kummerFieldConstantsAlgebra hE y
    OneData kk K Q b (ConstantsAndKummerRootField p y) (ιL p y) ⟨y, y_mem p y⟩
      (ConstantFieldTransport.kautTransport (epR Fact.out hE) (hψA hE y) σ) := by
  letI := kummerFieldConstantsAlgebra hE y
  refine ⟨ConstantFieldTransport.isFunField (epR Fact.out hE) (hψA hE y) hFun, fun a => ?_, ?_, adjoin_top hE y,
    fun x => ?_, fun a => ?_⟩
  · apply Subtype.ext
    rw [ιL_coe, kummerFieldConstantsAlgebra_algebraMap]
    obtain ⟨m, hm, hcm⟩ := card_pow p kk 1 le_rfl
    have hc : algebraMap K (Cl K) (algebraMap kk K a) ∈ kSet (K := K) p := by
      refine ⟨m, hm, ?_⟩
      letI := Fintype.ofFinite kk
      rw [← map_pow, ← map_pow, ← hcm, pow_one, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hcb := (mem_closureConstantField_iff Fact.out _).2 hc
    have h1 : (epR Fact.out hE) ⟨_, hcb⟩ = algebraMap kk (AlgebraicClosure kk) a := hep a
    rw [← h1, RingEquiv.symm_apply_apply]
  · apply Subtype.ext
    rw [sub_coe_pow, ιL_coe]
    exact hY.hy
  · apply Subtype.ext
    show ((σ.σ (ιL p y x) : ConstantsAndKummerRootField p y) : Cl K) = _
    rw [hσ, ιL_coe, AlgEquiv.commutes]
  · apply Subtype.ext
    show ((σ.σ (algebraMap (AlgebraicClosure kk) (ConstantsAndKummerRootField p y) a) : ConstantsAndKummerRootField p y) : Cl K) = _
    rw [hσ, sub_coe_pow, kummerFieldConstantsAlgebra_algebraMap]
    exact hga _ ((mem_closureConstantField_iff Fact.out _).1 ((epR Fact.out hE).symm a).2)

end One

end KummerConstantField
end G
end PadicSections
