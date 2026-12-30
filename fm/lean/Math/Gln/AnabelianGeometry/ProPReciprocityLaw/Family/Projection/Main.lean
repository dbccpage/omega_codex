import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Projection.Tangents

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix MvPolynomial

namespace Projection

variable {g : ℕ} {k : Type} [Field k]

variable (g) in
def signForms (c : k) : Submodule k (Level g 16 → k) where
  carrier := {l | ∀ a, l (-a) = c * l a}
  add_mem' hl hl' a := by simp [hl a, hl' a, mul_add]
  zero_mem' := by simp
  smul_mem' r l hl a := by simp [hl a, mul_left_comm]

theorem exists_mem_signForms {c : k} (hc : c * c = 1) (a : Level g 16) :
    ∃ l ∈ signForms g c, ∀ v, l ⬝ᵥ v = v (-a) + c * v a := by
  refine ⟨Pi.single (-a) 1 + Pi.single a c, fun b => ?_, fun v => by simp⟩
  simp [Pi.single_apply, neg_eq_iff_eq_neg, mul_add, hc, add_comm]

theorem exists_mem_orthogonal {σ : Type} [Fintype σ] {x v : σ → k} (h : ¬∃ c : k, c • x = v) :
    ∃ l ∈ orthogonal x, l ⬝ᵥ v ≠ 0 := by
  obtain ⟨l, hl, hx⟩ := exists_dotProduct_ne_zero (mt Submodule.mem_span_singleton.1 h)
  exact ⟨l, hx x (Submodule.mem_span_singleton_self x), hl⟩

theorem exists_linear_frame (hTan : TangentBound) (hDef : DeformationBound) [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) {T : Set (Level g 16 → k)} (hfin : T.Finite)
    (hT : ∀ θ ∈ T, IsNull θ ∧ IsNondegenerate θ) {θ₀ : Level g 16 → k} (h₀ : θ₀ ∈ T) :
    ∃ (e : Level g 16 → k) (o : Fin g → Level g 16 → k) (s : Fin (siegelDim g) → Level g 16 → k),
      (∀ a, e (-a) = e a) ∧ (∀ j a, o j (-a) = -o j a) ∧ (∀ j, s j ⬝ᵥ θ₀ = 0) ∧
        ∀ θ ∈ T, e ⬝ᵥ θ ≠ 0 ∧ IsNondegenerate θ ∧ Separates IsTangent e o θ ∧
          Separates IsDeformation e s θ := by
  choose hnull hn using hT
  obtain ⟨e, he, heT⟩ := exists_forall_dotProduct_ne_zero (signForms g (1 : k)) hfin fun θ hθ => by
    obtain ⟨a, ha⟩ : ∃ a, θ a ≠ 0 := by
      by_contra! h
      simpa [classPart, h] using isNondegenerate_iff.1 (hn θ hθ) 0 0
    obtain ⟨l, hl, hla⟩ := exists_mem_signForms (mul_one (1 : k)) a
    refine ⟨l, hl, ?_⟩
    rw [hla, (hnull θ hθ).even, one_mul, ← two_mul]
    exact mul_ne_zero h2 ha
  obtain ⟨o, ho, hoT⟩ := isLinearSystem_isTangent.exists_separates (signForms g (-1 : k)) hfin heT
    (fun θ hθ => isTangent_self (hnull θ hθ)) (fun θ hθ => hTan g k θ h2 (hnull θ hθ) (hn θ hθ))
    fun θ hθ v hv H => ⟨θ, hθ, exists_smul_eq_of_even h2 (hnull θ hθ) (hn θ hθ) hv fun a => by
      obtain ⟨l, hl, hla⟩ := exists_mem_signForms (c := (-1 : k)) (by ring) a
      linear_combination H l hl - hla v⟩
  obtain ⟨s, hs, hsT⟩ := isLinearSystem_isDeformation.exists_separates (orthogonal θ₀) hfin heT
    (fun θ hθ => isDeformation_self (hnull θ hθ)) (fun θ hθ => hDef g k θ h2 (hnull θ hθ) (hn θ hθ))
    fun θ _ v _ H => ⟨θ₀, h₀, by
      by_contra h
      obtain ⟨l, hl, hlv⟩ := exists_mem_orthogonal h
      exact hlv (H l hl)⟩
  exact ⟨e, o, s, fun a => (he a).trans (one_mul _), fun j a => (ho j a).trans (neg_one_mul _),
    fun j => (dotProduct_comm _ _).trans (hs j), fun θ hθ => ⟨heT θ hθ, hn θ hθ, hoT θ hθ, hsT θ hθ⟩⟩

theorem sum_eval_pderiv {σ : Type} [Fintype σ] (p n : ℕ) [CharP k p] (f h : MvPolynomial σ k)
    (e s x q : σ → k) (hq : e ⬝ᵥ q = 0) :
    ∑ a, eval x (pderiv a (f ^ p + h ^ p * linearForm e ^ n * linearForm s)) * q a =
      eval x h ^ p * (e ⬝ᵥ x) ^ n * (s ⬝ᵥ q) := by
  calc _ = ∑ a, (eval x h ^ p * n * (e ⬝ᵥ x) ^ (n - 1) * (s ⬝ᵥ x) * (e a * q a) +
          eval x h ^ p * (e ⬝ᵥ x) ^ n * (s a * q a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [map_add, pderiv_mul, pderiv_pow, pderiv_linearForm, map_mul, map_pow, map_natCast,
          CharP.cast_eq_zero k p, eval_linearForm, eval_C]
        ring
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          show ∑ a, e a * q a = 0 from hq, mul_zero, zero_add]
        rfl

end Projection

open Projection

theorem projectionExists (hTan : TangentBound) (hDef : DeformationBound) (hDim : NullDimension)
    (hBoundary : BoundaryDimension) : ProjectionExists := by
  intro g p k _ _ _ θ₀ hp hp2 hnull₀ hn₀
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq k p])
  obtain ⟨T, hT, hfin, hcut⟩ := ((hDim g k).mono (S := {θ | IsNull θ ∧ IsNondegenerate θ})
    fun _ h => h.1).exists_finite_cut
  obtain ⟨e, o, s, he, ho, hs, hgood⟩ := exists_linear_frame hTan hDef h2 (hfin.insert θ₀)
    (Set.forall_mem_insert.2 ⟨⟨hnull₀, hn₀⟩, fun _ h => hT h⟩) (Set.mem_insert θ₀ T)
  obtain ⟨h, d, hd, hhT, hopen⟩ := (isZariskiOpen_isNondegenerate.and
    ((isLinearSystem_isTangent.isZariskiOpen_separates e o).and
      (isLinearSystem_isDeformation.isZariskiOpen_separates e s))).exists_isHomogeneous
    (fun θ c hc H => ⟨H.1.smul hc.isUnit, H.2.1.smul isTangent_smul_smul hc,
      H.2.2.smul isDeformation_smul_smul hc⟩) (hfin.insert θ₀) e hgood
  obtain ⟨hh₀, hhT⟩ := Set.forall_mem_insert.1 hhT
  have hsmall : HasDimLE {θ | IsNull θ ∧ θ ≠ 0 ∧ eval θ h = 0} (siegelDim g) :=
    ((hcut h hhT).union (hBoundary g p k hp hp2)).mono fun θ H =>
      (em (IsNondegenerate θ)).imp (fun hn => ⟨⟨H.1, hn⟩, H.2.2⟩) fun hn => ⟨H.1, hn⟩
  obtain ⟨l, hl, hbase⟩ := exists_forms_without_common_zero (orthogonal θ₀) hsmall
    (fun θ H c hc => ⟨H.1.smul c, smul_ne_zero hc H.2.1, by
      rw [eval_smul_of_isHomogeneous hd, H.2.2, mul_zero]⟩)
    fun θ H => exists_mem_orthogonal <| by
      rintro ⟨c, rfl⟩
      exact mul_ne_zero (pow_ne_zero d (left_ne_zero_of_smul H.2.1)) hh₀
        ((eval_smul_of_isHomogeneous hd c θ₀).symm.trans H.2.2)
  refine ⟨⟨e, o, fun j => (linearForm (l j) ^ (d + 1)) ^ p +
    h ^ p * linearForm e ^ (p - 1) * linearForm (s j), he, ho⟩, (d + 1) * p,
    mul_ne_zero d.succ_ne_zero hp.ne_zero, fun j => ⟨.add ?_ ?_, ?_⟩, fun θ hθ hθ0 ht => ?_⟩
  · simpa using ((isHomogeneous_linearForm (l j)).pow (d + 1)).pow p
  · simpa [add_assoc, Nat.sub_add_cancel hp.one_le, add_mul] using
      ((hd.pow p).mul ((isHomogeneous_linearForm e).pow (p - 1))).mul (isHomogeneous_linearForm (s j))
  · simp [hs, dotProduct_comm (l j), mem_orthogonal.1 (hl j), hp.ne_zero]
  have hh : eval θ h ≠ 0 := fun hh =>
    hbase θ ⟨hθ, hθ0, hh⟩ fun j => by simpa [hh, hp.ne_zero] using ht j
  obtain ⟨heθ, hn, htan, hdef⟩ := hopen θ hh
  refine ⟨heθ, hn, htan, fun q hq heq hdt => hdef q hq heq fun j => ?_⟩
  simpa [hh, heθ] using (sum_eval_pderiv p (p - 1) (linearForm (l j) ^ (d + 1)) h e (s j) θ q
    heq).symm.trans (hdt j)

end MainClauses.AnabelianReciprocity.ProP.Family
