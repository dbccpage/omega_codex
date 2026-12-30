import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.QuadraticRelation

namespace PadicSections
namespace MagnusRankThree
namespace NormalWordIndependence

open PadicSections.MagnusFiltration PadicSections.MagnusRankThree.LetterLeftMultiplication PadicSections.MagnusRankThree.LetterOperatorRelation

variable {g : ℕ} (hg : 1 ≤ g) (C : SL g → SL g → ℤ)

noncomputable def quadraticRelation : FreeAlgebra ℤ (SL g) :=
  FreeAlgebra.ι ℤ (⟨0, hg⟩, true) * FreeAlgebra.ι ℤ (⟨0, hg⟩, false) -
    FreeAlgebra.ι ℤ (⟨0, hg⟩, false) * FreeAlgebra.ι ℤ (⟨0, hg⟩, true) +
    ∑ a : SL g, ∑ b : SL g, C a b • (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b)

noncomputable def phi : FreeAlgebra ℤ (SL g) →ₐ[ℤ] Module.End ℤ (IntWordComb (SL g)) :=
  FreeAlgebra.lift ℤ (L hg C)

theorem phi_cons (a : SL g) (e : List (SL g)) (v : IntWordComb (SL g)) :
    phi hg C (freeAlgebraWord (a :: e)) v = L hg C a (phi hg C (freeAlgebraWord e) v) := by
  rw [WordCoefficientFiltration.freeAlgebraWord_cons₂, map_mul, phi, FreeAlgebra.lift_ι_apply, Module.End.mul_apply]

theorem normal_tail {a : SL g} {e : List (SL g)} (h : SNormal hg (a :: e)) : SNormal hg e := by
  cases e with
  | nil => trivial
  | cons b e => exact h.2

theorem phi_word : ∀ e : List (SL g), SNormal hg e →
    phi hg C (freeAlgebraWord e) (Finsupp.single [] 1) = Finsupp.single e 1
  | [] => fun _ => by rw [WordCoefficientFiltration.freeAlgebraWord_nil, map_one, Module.End.one_apply]
  | a :: e => fun h => by
    rw [phi_cons, phi_word e (normal_tail hg h), L_single, one_smul, Lw]
    split_ifs with ha
    · subst ha
      cases e with
      | nil => rfl
      | cons c w =>
        have hc : c ≠ xt hg := fun hc => h.1 ⟨rfl, hc⟩
        rw [F, if_neg hc]
    · rfl

theorem phi_emb (s : IntWordComb (SL g)) (hs : ∀ l ∈ s.support, SNormal hg l) :
    phi hg C (wordCombToFreeAlgebra s) (Finsupp.single [] 1) = s := by
  conv_rhs => rw [← Finsupp.sum_single s]
  rw [wordCombToFreeAlgebra]
  unfold Finsupp.sum
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [map_zsmul, LinearMap.smul_apply, phi_word hg C l (hs l hl), Finsupp.smul_single,
    smul_eq_mul, mul_one]

theorem indep (hC : ∀ a b, C a b ≠ 0 → a.1 ≠ ⟨0, hg⟩ ∧ b.1 ≠ ⟨0, hg⟩)
    (s : IntWordComb (SL g)) (hs : ∀ l ∈ s.support, SNormal hg l)
    (h0 : RingQuot.mkRingHom (fun x y : FreeAlgebra ℤ (SL g) => x = quadraticRelation hg C ∧ y = 0)
      (wordCombToFreeAlgebra s) = 0) : s = 0 := by
  have hr : phi hg C (quadraticRelation hg C) = 0 := by
    simp only [quadraticRelation, map_add, map_sub, map_mul, map_sum, map_zsmul, phi, FreeAlgebra.lift_ι_apply]
    exact rel hg C hC
  let ψ := RingQuot.lift (r := fun x y : FreeAlgebra ℤ (SL g) => x = quadraticRelation hg C ∧ y = 0)
    ⟨(phi hg C).toRingHom, fun x y hxy => by
    obtain ⟨rfl, rfl⟩ := hxy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero]
    exact hr⟩
  have h1 : phi hg C (wordCombToFreeAlgebra s) = 0 := by
    have := congrArg ψ h0
    rw [map_zero] at this
    simpa [ψ, RingQuot.lift_mkRingHom_apply] using this
  rw [← phi_emb hg C s hs, h1, LinearMap.zero_apply]

end NormalWordIndependence
end MagnusRankThree
end PadicSections
