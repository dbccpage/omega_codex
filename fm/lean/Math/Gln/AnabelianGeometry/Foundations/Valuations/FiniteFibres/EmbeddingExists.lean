import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.AlgebraicOverSubfield

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem ratFuncVariable_transcendental (p : ℕ) [Fact p.Prime] :
    Transcendental (ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p)) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective).2
    (RatFunc.transcendental_X)

theorem isAlgebraic_of_mem_kSet (p : ℕ) [Fact p.Prime] {K R : Type} [Field K] [Field R]
    [Algebra R (HE.Cl K)] {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : IsAlgebraic R x := by
  obtain ⟨n, hn, hx⟩ := hx
  exact isAlgebraic_of_pow_eq_self (Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt) hx

theorem ratFuncVariable_mem_of_moebius_mem (p : ℕ) [Fact p.Prime] (T : Subfield (HE.Cl (RatFunc (ZMod p))))
    (hk : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ T) {z₀ : HE.Cl (RatFunc (ZMod p))}
    (hmob : IsMoebiusCoordinate p z₀) (hz : z₀ ∈ T) : HE.ratFuncVariableInClosure (F := ZMod p) ∈ T := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, had, he⟩ := hmob
  exact mem_subfield_of_moebius_image_mem T (hk _ ha) (hk _ hb) (hk _ hc) (hk _ hd) hz had he

theorem moebiusCoordinate_transcendental (p : ℕ) [Fact p.Prime] {z₀ : HE.Cl (RatFunc (ZMod p))}
    (hmob : IsMoebiusCoordinate p z₀) : Transcendental (ZMod p) z₀ := by
  intro halg
  apply ratFuncVariable_transcendental p
  have := ratFuncVariable_mem_of_moebius_mem p (algebraicClosure (ZMod p) (HE.Cl (RatFunc (ZMod p)))).toSubfield
    (fun x hx => (mem_algebraicClosure_iff).2 (isAlgebraic_of_mem_kSet p hx)) hmob
    ((mem_algebraicClosure_iff).2 halg)
  exact (mem_algebraicClosure_iff).1 this

theorem exists_ratFunc_hom_X_eq_moebiusCoordinate (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p]
    {z₀ : HE.Cl (RatFunc (ZMod p))} (hmob : IsMoebiusCoordinate p z₀) :
    ∃ ψ : RatFunc F →+* HE.Cl (RatFunc (ZMod p)), ψ RatFunc.X = z₀ := by
  letI := ZMod.algebra F p
  haveI : Module.Finite (ZMod p) F := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (ZMod p) F := Algebra.IsAlgebraic.of_finite _ _
  let f : F →ₐ[ZMod p] HE.Cl (RatFunc (ZMod p)) := IsAlgClosed.lift
  have hne : ∀ q : F[X], q ≠ 0 → eval₂ (f : F →+* HE.Cl (RatFunc (ZMod p))) z₀ q ≠ 0 := by
    intro q hq h0
    apply moebiusCoordinate_transcendental p hmob
    have hL := isAlgebraic_of_coeff_mem_intermediateField (algebraicClosure (ZMod p) (HE.Cl (RatFunc (ZMod p))))
      (q.map (f : F →+* HE.Cl (RatFunc (ZMod p))))
      ((Polynomial.map_ne_zero_iff (f : F →+* HE.Cl (RatFunc (ZMod p))).injective).2 hq)
      (fun n => by
        rw [Polynomial.coeff_map]
        exact (map_mem_algebraicClosure_iff f).2
          ((mem_algebraicClosure_iff).2 (Algebra.IsAlgebraic.isAlgebraic _)))
      z₀ (by rw [eval_map]; exact h0)
    exact hL.restrictScalars _
  refine ⟨RatFunc.liftRingHom (eval₂RingHom (f : F →+* HE.Cl (RatFunc (ZMod p))) z₀) ?_, ?_⟩
  · intro q hq
    rw [Submonoid.mem_comap]
    exact mem_nonZeroDivisors_of_ne_zero (hne q (nonZeroDivisors.ne_zero hq))
  · rw [RatFunc.liftRingHom_apply, RatFunc.num_X, RatFunc.denom_X]
    simp

theorem exists_embedding_X_eq_moebiusCoordinate (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p]
    (C : Type) [Field C] [Algebra (RatFunc F) C] (hfd : FiniteDimensional (RatFunc F) C)
    {z₀ : HE.Cl (RatFunc (ZMod p))} (hmob : IsMoebiusCoordinate p z₀) :
    ∃ ι : C →+* HE.Cl (RatFunc (ZMod p)), ι (algebraMap (RatFunc F) C RatFunc.X) = z₀ := by
  obtain ⟨ψ, hψ⟩ := exists_ratFunc_hom_X_eq_moebiusCoordinate p F hmob
  letI : Algebra (RatFunc F) (HE.Cl (RatFunc (ZMod p))) := ψ.toAlgebra
  haveI : Algebra.IsAlgebraic (RatFunc F) C := Algebra.IsAlgebraic.of_finite _ _
  let ι : C →ₐ[RatFunc F] HE.Cl (RatFunc (ZMod p)) := IsAlgClosed.lift
  exact ⟨ι, by rw [AlgHom.coe_toRingHom, AlgHom.commutes]; exact hψ⟩

end G
end PadicSections
