import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.SemilinearMap
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveInvariantDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B PadicSections.O

theorem pow_algebraMap_const_frobenius {k F : Type} [Field k] [Field F] [Algebra k F] (s0 : ConstantPreservingAut₃ k F) (Q : ℕ)
    (hc : ∀ c : k, s0.σ (algebraMap k F c) = algebraMap k F (c ^ Q)) (n : ℕ) (c : k) :
    (ConstantPreservingAutPowers.pow s0 n).σ (algebraMap k F c) = algebraMap k F (c ^ (Q ^ n)) := by
  induction n with
  | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
  | succ n ih =>
    rw [ConstantPreservingAutPowers.pow_succ_apply, ih, hc, ← pow_mul, ← pow_succ]

theorem dg_eq_deg_of_places_deg_one {k F : Type} [Field k] [Field F] [Algebra k F]
    (hdeg : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) : dg E = HDiv.deg E := by
  unfold dg HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [hdeg V]
  simp

theorem count_invariant_class_riemannRoch_lines {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (p : ℕ) [CharP k p] (hp : p.Prime) (s0 : ConstantPreservingAut₃ k F) (e : ℕ) (he : 0 < e)
    (hc : ∀ c : k, s0.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ e))) (r : ℕ) (hr : 1 ≤ r)
    (D : HDiv k F) (hD : Inv (K.PlacePermOfAut s0 ^ r) D) (hfd : FiniteDimensional k (LSp D)) :
    ({E : HDiv k F | 0 ≤ E ∧ Inv (K.PlacePermOfAut s0 ^ r) E ∧ E - D ∈ Prin k F}.ncard : ℤ) *
        (((p ^ e : ℕ) : ℤ) ^ r - 1) = ((p ^ e : ℕ) : ℤ) ^ (r * Module.finrank k (LSp D)) - 1 := by
  obtain ⟨-, hU, hDiv, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hr0 : 0 < e * r := Nat.mul_pos he hr
  have hcr : ∀ c : k, (ConstantPreservingAutPowers.pow s0 r).σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ (e * r))) := by
    intro c; rw [pow_algebraMap_const_frobenius s0 (p ^ e) hc r c, ← pow_mul]
  have hset : {E : HDiv k F | 0 ≤ E ∧ Inv (K.PlacePermOfAut s0 ^ r) E ∧ E - D ∈ Prin k F} =
      {E : HDiv k F | HDiv.push (ConstantPreservingAutPowers.pow s0 r) E = E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} := by
    ext E
    simp only [Set.mem_ofPred_eq]
    rw [K.invariant_placePermOfAut_pow_iff_push_eq, Finsupp.le_def]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩
  rw [hset]
  by_cases hL : LSp D = ⊥
  · have hemp : {E : HDiv k F | HDiv.push (ConstantPreservingAutPowers.pow s0 r) E = E ∧ (∀ V, 0 ≤ E V) ∧
        E - D ∈ Prin k F} = ∅ := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hE0, f, hf0, hf⟩
      have hfL : f ∈ LSp D := mem_lSp_iff_inL.2 (inL_of_isDivOf_of_add_nonneg₂ hf fun V => by
        rw [Finsupp.sub_apply]; linarith [hE0 V])
      rw [hL] at hfL
      exact hf0 ((Submodule.mem_bot k).1 hfL)
    rw [hemp, hL, finrank_bot]
    simp
  · have hDp : HDiv.push (ConstantPreservingAutPowers.pow s0 r) D - D ∈ Prin k F := by
      rw [show HDiv.push (ConstantPreservingAutPowers.pow s0 r) D = D from (K.invariant_placePermOfAut_pow_iff_push_eq s0 r D).1 hD, sub_self]
      exact zero_mem _
    obtain ⟨-, hA⟩ := card_invariant_effective_mul_eq p hp hU hDiv hL0 (ConstantPreservingAutPowers.pow s0 r) (e * r) hr0 hcr D hDp hL
    have h1 : 1 ≤ p ^ (e * r) := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ (p ^ (e * r)) ^ Module.finrank k (LSp D) := Nat.one_le_pow _ _ (by omega)
    have h := congrArg (Nat.cast : ℕ → ℤ) hA
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2] at h
    push_cast at h ⊢
    simp only [pow_mul] at h ⊢
    rw [← Nat.card_coe_set_eq]
    exact h

theorem count_invariant_class_large_degree {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (p : ℕ) [CharP k p] (hp : p.Prime) (s0 : ConstantPreservingAut₃ k F) (e : ℕ) (he : 0 < e)
    (hc : ∀ c : k, s0.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ e))) (g : ℕ)
    (hg : IsGenus k F g) (r : ℕ) (hr : 1 ≤ r) :
    Cnt (K.PlacePermOfAut s0 ^ r) (Prin k F) ((p ^ e) ^ r) g := by
  intro E hE hdE
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdd : dg E = HDiv.deg E := dg_eq_deg_of_places_deg_one hdeg E
  have hfin : FiniteDimensional k (LSp E) := (hg.1 E).1
  have hdim := K.finrank_LSp_of_large_degree PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed hF hg E (by rw [← hdd]; exact hdE)
  have hn : Module.finrank k (LSp E) = (dg E + 1 - g).toNat := by
    rw [hdd]; omega
  have h := count_invariant_class_riemannRoch_lines hF p hp s0 e he hc r hr E hE hfin
  rw [hn] at h
  rw [Nat.cast_pow (p ^ e) r, ← pow_mul]
  exact h

end G
end PadicSections
