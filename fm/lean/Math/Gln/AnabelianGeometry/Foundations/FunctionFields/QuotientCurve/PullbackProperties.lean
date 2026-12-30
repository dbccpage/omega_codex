import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.DivisorPullback

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotA6

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]
  (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)

theorem res_eq_iff (Q : HPlace K FY) (P : HPlace K F') :
    res hint Q = P ↔ Q.1.comap (algebraMap F' FY) = P.1 := by
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem ram_pos (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t) (Q : HPlace K FY) :
    0 < ram hint hU' hD Q := by
  obtain ⟨t', ht'⟩ := hU Q
  exact PadicSections.H.YFixQuotA2.e_pos (P := res hint Q) rfl (isUnif_chosenBaseUniformizer hU' _) ht'
    (isDivOf_chosenDivisor₂ hD ((map_ne_zero _).2 (chosenBaseUniformizer_ne_zero hU' _)))

theorem divisor_pullback_injective (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t) :
    Function.Injective (pb hint hU' hD) := by
  rw [injective_iff_map_eq_zero]
  intro D' h
  ext P
  obtain ⟨Q, hQ⟩ := exists_above (K := K) (FY := FY) P
  have hQ' : res hint Q = P := (res_eq_iff hint Q P).2 hQ
  have e := DFunLike.congr_fun h Q
  rw [divisorPullback_apply₃, Finsupp.zero_apply, hQ'] at e
  rcases mul_eq_zero.1 e with e | e
  · exact absurd e (ram_pos hint hU' hD hU Q).ne'
  · rw [e, Finsupp.zero_apply]

theorem isDivOf_algebraMap_pullback {f : F'} (hf : f ≠ 0)
    {D' : HDiv K F'} (hD' : IsDivOf K F' f D') :
    IsDivOf K FY (algebraMap F' FY f) (pb hint hU' hD D') := by
  intro Q t' ht'
  have hf' : algebraMap F' FY f ≠ 0 := (map_ne_zero _).2 hf
  have e := PadicSections.H.YFixQuotA2.ord_formula (P := res hint Q) rfl (isUnif_chosenBaseUniformizer hU' _) ht' hD'
    (isDivOf_chosenDivisor₂ hD hf') (isDivOf_chosenDivisor₂ hD ((map_ne_zero _).2 (chosenBaseUniformizer_ne_zero hU' _)))
  rw [divisorPullback_apply₃, ram, ← e]
  exact isDivOf_chosenDivisor₂ hD hf' Q t' ht'

theorem res_push (s : ConstantPreservingAut₃ K FY) (hs : ∀ c : F', s.σ (algebraMap F' FY c) = algebraMap F' FY c)
    (Q : HPlace K FY) : res hint (HPlace.push s Q) = res hint Q := by
  apply Subtype.ext
  ext x
  change s.σ.symm (algebraMap F' FY x) ∈ Q.1 ↔ algebraMap F' FY x ∈ Q.1
  have : s.σ.symm (algebraMap F' FY x) = algebraMap F' FY x := by
    rw [RingEquiv.symm_apply_eq, hs]
  rw [this]

theorem push_pullback_eq_pullback (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t) (s : ConstantPreservingAut₃ K FY)
    (hs : ∀ c : F', s.σ (algebraMap F' FY c) = algebraMap F' FY c) (D' : HDiv K F') :
    HDiv.push s (pb hint hU' hD D') = pb hint hU' hD D' := by
  ext W
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, divisorPullback_apply₃, divisorPullback_apply₃, res_push hint s hs]
  congr 1
  unfold ram
  rw [res_push hint s hs]
  have hg : algebraMap F' FY (chosenBaseUniformizer hU' (res hint V)) ≠ 0 := (map_ne_zero _).2 (chosenBaseUniformizer_ne_zero hU' _)
  have h1 := PadicSections.K.HyperellipticPrincipalDivisors.div_push s (isDivOf_chosenDivisor₂ hD hg)
  rw [hs] at h1
  have h2 := PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU h1 (isDivOf_chosenDivisor₂ hD hg)
  conv_rhs => rw [← h2]
  exact (HDiv.push_apply s _ V).symm

end YFixQuotA6
end H
end PadicSections
