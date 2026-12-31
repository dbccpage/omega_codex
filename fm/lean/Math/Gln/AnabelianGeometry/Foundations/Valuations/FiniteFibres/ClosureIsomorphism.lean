import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.EmbeddingExists

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_closure_ringEquiv_extending (p : ℕ) [Fact p.Prime] (C : Type) [Field C]
    (ι : C →+* HE.Cl (RatFunc (ZMod p))) {z₀ : HE.Cl (RatFunc (ZMod p))} (hmob : IsMoebiusCoordinate p z₀)
    (hz : z₀ ∈ Set.range ι) :
    ∃ φ : HE.Cl C ≃+* HE.Cl (RatFunc (ZMod p)), ∀ c : C, φ (algebraMap C (HE.Cl C) c) = ι c := by
  letI : Algebra C (HE.Cl (RatFunc (ZMod p))) := ι.toAlgebra
  let L := algebraicClosure C (HE.Cl (RatFunc (ZMod p)))
  have hk : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ L.toSubfield :=
    fun x hx => (mem_algebraicClosure_iff).2 (isAlgebraic_of_mem_kSet p hx)
  have hzL : z₀ ∈ L.toSubfield := by
    obtain ⟨c, rfl⟩ := hz
    exact (mem_algebraicClosure_iff).2 (isAlgebraic_algebraMap (R := C) c)
  have hzz := ratFuncVariable_mem_of_moebius_mem p L.toSubfield hk hmob hzL
  have hK : ∀ r : RatFunc (ZMod p),
      algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) r ∈ L.toSubfield := by
    refine map_ratFunc_mem_of_X_mem_of_C_mem _ _ hzz (fun c => ?_)
    refine (mem_algebraicClosure_iff).2 (isAlgebraic_of_pow_eq_self (Fact.out : p.Prime).one_lt ?_)
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have alg : Algebra.IsAlgebraic C (HE.Cl (RatFunc (ZMod p))) := ⟨fun y => by
    obtain ⟨q, hq, hy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc (ZMod p)) y
    have hL := isAlgebraic_of_coeff_mem_intermediateField L (q.map (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))))
      ((Polynomial.map_ne_zero_iff (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective).2 hq)
      (fun n => by rw [Polynomial.coeff_map]; exact hK _) y
      (by rw [eval_map, ← aeval_def]; exact hy)
    exact hL.restrictScalars C⟩
  haveI : IsAlgClosure C (HE.Cl (RatFunc (ZMod p))) := ⟨inferInstance, alg⟩
  exact ⟨(IsAlgClosure.equiv C (HE.Cl C) (HE.Cl (RatFunc (ZMod p)))).toRingEquiv, fun c =>
    (IsAlgClosure.equiv C (HE.Cl C) (HE.Cl (RatFunc (ZMod p)))).commutes c⟩

end G
end PadicSections
