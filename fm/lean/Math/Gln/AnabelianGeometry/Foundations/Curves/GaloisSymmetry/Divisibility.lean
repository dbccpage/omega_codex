import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.LinearAction
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Main

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ)

theorem exists_eq_prime_pow_mul_of_red_ne_zero (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (κ : ℕ) (e : Gt.A (κ + 1))
    (he : rd κ e ≠ 0) : ∀ j, j ≤ κ + 1 → ∀ a z : Gt.A (κ + 1), e * a = (p : Gt.A (κ + 1)) ^ j * z →
      ∃ c, a = (p : Gt.A (κ + 1)) ^ j * c := by
  obtain ⟨-, -, -, hrdker, -, htor, -⟩ := hG κ
  intro j
  induction j with
  | zero => intro _ a z _; exact ⟨a, by rw [pow_zero, one_mul]⟩
  | succ j ih =>
    intro hj a z h
    have hp0 : rd κ (p : Gt.A (κ + 1)) = 0 := by
      rw [hrdker, algebraMap_mk_p_eq_natCast_level]; exact Ideal.mem_span_singleton_self _
    have ha0 : rd κ a = 0 := by
      have := congrArg (rd κ) h
      rw [map_mul, map_mul, map_pow, hp0, zero_pow (by omega), zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left he
    rw [hrdker, algebraMap_mk_p_eq_natCast_level] at ha0
    obtain ⟨a1, rfl⟩ := Ideal.mem_span_singleton.1 ha0
    have h2 : (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) (Ideal.Quotient.mk _ (p : WittRingOfSource X om))) ^ 1 *
        (e * a1 - (p : Gt.A (κ + 1)) ^ j * z) = 0 := by
      rw [algebraMap_mk_p_eq_natCast_level, pow_one, mul_sub, ← mul_assoc, mul_comm _ e, mul_assoc, h]
      ring
    obtain ⟨c, hc⟩ := htor 1 _ h2
    rw [algebraMap_mk_p_eq_natCast_level, Nat.add_sub_cancel] at hc
    have h3 : e * a1 = (p : Gt.A (κ + 1)) ^ j * (z + (p : Gt.A (κ + 1)) ^ (κ - j) * c) := by
      rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), ← hc]
      ring
    obtain ⟨c1, hc1⟩ := ih (by omega) a1 _ h3
    exact ⟨c1, by rw [hc1]; ring⟩

end

end Hzk
end G
end PadicSections
