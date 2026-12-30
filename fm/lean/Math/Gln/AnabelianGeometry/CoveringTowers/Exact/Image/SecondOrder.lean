import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Approximation
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Unitary

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Polynomial in
theorem trace_mem_of_det_eq_one {R L n : Type} [CommRing R] [IsLocalRing R] [Field L] [Algebra R L]
    [FaithfulSMul R L] [Fintype n] [DecidableEq n] (hn : ∀ k : ℕ, 0 < k → k ≤ Fintype.card n → IsUnit (k : R))
    {A : Matrix n n L} (hA : (1 - A).det = 1) {t : ℕ → R} (ht : ∀ k, (A ^ k).trace = algebraMap R L (t k))
    (h₁ : t 1 ∈ IsLocalRing.maximalIdeal R) {J : Ideal R} (hJ : ∀ k, t (k + 2) ∈ J) : t 1 ∈ J := by
  let N := Submodule.map (Algebra.linearMap R L) (Ideal.span {t 1 * t 1} ⊔ J)
  have hd : A.charpolyRev.natDegree ≤ Fintype.card n :=
    A.reverse_charpoly ▸ (reverse_natDegree_le _).trans A.charpoly_natDegree_eq_dim.le
  have hc : A.charpolyRev.coeff 1 = -algebraMap R L (t 1) := by
    rw [A.coeff_charpolyRev_eq_neg_trace, ← ht, pow_one]
  have hN (k : ℕ) : A.charpolyRev.coeff (k + 1 + 1) ∈ N := by
    induction k using Nat.strong_induction_on with | _ k ih
    obtain hk | hk := lt_or_ge (Fintype.card n) (k + 1 + 1)
    · simp [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)]
    rw [← N.smul_mem_iff_of_isUnit (hn _ (by omega) hk), Algebra.smul_def, map_natCast, Nat.cast_succ,
      Charpoly.newton]
    refine neg_mem (sum_mem fun i hi => ?_)
    rw [ht]
    obtain _ | _ | i := i
    · exact ⟨_, Ideal.mem_sup_right (hJ k), by simp [Charpoly.coeff_charpolyRev_zero]⟩
    · refine ⟨-(t 1 * t (k + 1)), Submodule.neg_mem _ ?_, by simp [hc]⟩
      obtain _ | k := k
      exacts [Ideal.mem_sup_left (Ideal.mem_span_singleton_self _), Ideal.mem_sup_right (J.mul_mem_left _ (hJ k))]
    · rw [mul_comm, ← Algebra.smul_def]
      exact N.smul_mem _ (ih i (by simp at hi; omega))
  have he : A.charpolyRev.eval 1 = 1 := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det, map_sub, map_one]
    convert hA
    ext
    simp
  rw [eval_eq_sum_range' (n := Fintype.card n + 1 + 1) (by omega), Finset.sum_range_succ',
    Finset.sum_range_succ'] at he
  simp only [one_pow, mul_one, zero_add, hc, Charpoly.coeff_charpolyRev_zero, add_eq_right, add_neg_eq_zero] at he
  obtain ⟨a, ha, hat⟩ : algebraMap R L (t 1) ∈ N := he ▸ sum_mem fun k _ => hN k
  obtain rfl := FaithfulSMul.algebraMap_injective R L hat
  obtain ⟨c, b, hb, h⟩ := Ideal.mem_span_singleton_sup.1 ha
  rw [← J.unit_mul_mem_iff_mem (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_left _ c h₁))]
  convert hb using 1
  linear_combination -h

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))

variable {M : Model Φ} (B : M.Pairing ρ)

def specialUnitary : Submonoid (Module.End Λ M.complex.module) where
  carrier := {u | (∀ v w, B.form (u v) (u w) = B.form v w) ∧ M.complex.det u = 1}
  one_mem' := ⟨fun _ _ => rfl, map_one _⟩
  mul_mem' h h' := ⟨fun _ _ => (h.1 _ _).trans (h'.1 _ _), by rw [map_mul, h.2, h'.2, one_mul]⟩

open Approximation in
theorem sub_lieProjection_mem (h : Setting ρ Φ) {u : Module.End Λ M.complex.module} (hu : u ∈ specialUnitary B)
    (h₁ : M.complex.trace (u - 1) ∈ IsLocalRing.maximalIdeal Λ) {V : Submodule Λ (Module.End Λ M.complex.module)}
    (hV : V.IsFullyInvariant) (h₂ : (u - 1) * (u - 1) ∈ V) : u - 1 - lieProjection B (u - 1) ∈ V := by
  have htr {x} (hx : x ∈ V) : M.complex.trace x • 1 ∈ V := hV (M.complex.trace.smulRight 1) hx
  have hs : u - 1 + hermitianAdjoint B (u - 1) ∈ V := by
    have : hermitianAdjoint B u * u = 1 := LinearMap.ext fun w => Hermitian.ext_right B fun v =>
      (form_hermitianAdjoint B u v _).trans (hu.1 v w)
    convert mul_mem_left hV (hermitianAdjoint B u) h₂ using 1
    rw [map_sub, hermitianAdjoint_one, ← mul_assoc]
    simp only [mul_sub, sub_mul, this, mul_one, one_mul]
    abel
  have ht : M.complex.trace ((1 - u) ^ 1) • 1 ∈ V := by
    obtain ⟨F⟩ := M.complex.nonempty_fibre_of_injective (IsFractionRing.injective Λ (FractionRing Λ))
    refine trace_mem_of_det_eq_one (A := F.matrix (1 - u)) (t := fun k => M.complex.trace ((1 - u) ^ k))
      (J := V.comap (.toSpanSingleton Λ _ 1))
      (fun k h₀ hk => Hermitian.isUnit_natCast h h₀ (by simpa [M.rank_eq] using hk))
      (by simp [F.det_matrix, hu.2]) (fun k => by rw [← map_pow, F.trace_matrix]) ?_ fun k => htr ?_
    · rwa [pow_one, ← neg_sub, map_neg, neg_mem_iff]
    · rw [pow_add, ← neg_sub, neg_sq, sq]
      exact mul_mem_left hV _ h₂
  rw [pow_one, ← neg_sub, map_neg, neg_smul, neg_mem_iff] at ht
  generalize u - 1 = x at hs ht ⊢
  convert V.smul_mem (Ring.inverse 2) (add_mem hs
    (V.smul_mem (Ring.inverse ((2 * g - 2 : ℕ) : Λ)) (sub_mem (add_mem ht ht) (htr hs)))) using 1
  rw [lieProjection_apply, map_sub, map_add]
  linear_combination (norm := module) -(Ring.inverse_mul_cancel _ (Hermitian.isUnit_two h)) • x

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
