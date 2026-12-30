import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements

namespace PadicSections
namespace G
namespace TraceFormulaArithmetic

theorem arith (n d q : ℕ) [NeZero n] (hd : 0 < d) (hq : (q : ZMod n) = 1) (N degM : ℤ)
    (tr : ZMod n) (h1 : (n : ℤ) * degM = q * d * N)
    (h2 : (n : ℤ) * degM + d * ((q • tr).val : ℤ) ≡ 0 [ZMOD n * d]) : (N : ZMod n) = -tr := by
  rw [h1] at h2
  have h3 : (n : ℤ) * d ∣ d * (q * N + ((q • tr).val : ℤ)) := by
    have := (Int.ModEq.dvd h2.symm)
    simp only [sub_zero] at this
    have e : (q : ℤ) * d * N + d * ((q • tr).val : ℤ) = d * (q * N + ((q • tr).val : ℤ)) := by ring
    rw [e] at this
    exact this
  rw [mul_comm (n : ℤ)] at h3
  have h4 : (n : ℤ) ∣ q * N + ((q • tr).val : ℤ) :=
    (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd.ne') h3)
  have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 h4
  push_cast at h5
  rw [ZMod.natCast_val, ZMod.cast_id', id, hq, one_mul, nsmul_eq_mul, hq, one_mul] at h5
  exact eq_neg_of_add_eq_zero_left h5

open B in
theorem iDiv {k K : Type} [Field k] [Field K] [Algebra k K] (s : ConstantPreservingAut₃ k K) (Q : ℕ)
    (P0 P1 : HPlace k K) (hfin : {V : HPlace k K | HPlace.push s V = V}.Finite)
    (hdeg : ∀ V : HPlace k K, V.deg = 1) :
    ∃ I : HDiv k K, (∀ V, I V = FrobeniusTraceConstantExtension.iV s Q P0 P1 V) ∧
      HDiv.deg I = (Nat.card {V : HPlace k K // HPlace.push s V = V} : ℤ) - 1 - Q := by
  classical
  refine ⟨(∑ V ∈ hfin.toFinset, Finsupp.single V 1) - Finsupp.single P1 1 -
    Q • Finsupp.single (HPlace.push s.inv P0) 1, fun V => ?_, ?_⟩
  · simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      FrobeniusTraceConstantExtension.iV, nsmul_eq_mul]
    have e : (HPlace.push s.inv P0 = V) ↔ (HPlace.push s V = P0) := by
      constructor
      · rintro rfl; exact HPlace.push_inv s P0
      · rintro rfl; exact HPlace.inv_push s V
    simp only [e, eq_comm (a := P1)]
  · have hd : ∀ D : HDiv k K, HDiv.deg D = degHom k K D := fun _ => rfl
    rw [hd, map_sub, map_sub, map_nsmul, map_sum]
    simp only [← hd]
    have h1 : ∀ V : HPlace k K, HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
      intro V; simp [HDiv.deg, Finsupp.sum_single_index, hdeg V]
    simp only [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [show Nat.card {V : HPlace k K // HPlace.push s V = V} = hfin.toFinset.card from
      Nat.card_eq_card_finite_toFinset hfin]

end TraceFormulaArithmetic
end G
end PadicSections
