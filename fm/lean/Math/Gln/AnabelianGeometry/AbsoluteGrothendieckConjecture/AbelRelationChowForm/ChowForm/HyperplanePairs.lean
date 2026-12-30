import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Algebra.MvPolynomial.Funext

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial
noncomputable section
variable {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {m : ℕ}

theorem algebraicIndependent_of_mem_adjoin {CC : Type} [Field CC] [Algebra K CC] [Algebra A CC] [IsScalarTower K A CC]
    [FaithfulSMul A CC] (hA : Algebra.trdeg K A ≤ 1) (θ : Fin (m + 1) → CC) (hθ : AlgebraicIndependent K θ)
    (η : Fin m → CC) (h : ∀ j, θ j ∈ Algebra.adjoin A (Set.range η)) : AlgebraicIndependent A η := by
  let D := Algebra.adjoin A (Set.range η)
  let x : Fin m → D := fun i => ⟨η i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hx : Algebra.adjoin A (Set.range x) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := A) (s := Set.range η)]
    congr 1
    ext d
    exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩, by rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin A (Set.range x)) D :=
    ⟨fun d => isAlgebraic_algebraMap (⟨d, hx ▸ Algebra.mem_top⟩ : Algebra.adjoin A (Set.range x))⟩
  have h1 : AlgebraicIndependent K (fun j => (⟨θ j, h j⟩ : D)) :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K D CC) hθ
  have h2 := h1.cardinalMk_le_trdeg
  rw [← trdeg_add_eq K A (A := D)] at h2
  have h3 : Cardinal.mk (Fin m) ≤ Algebra.trdeg A D := by
    have h4 := h2.trans (add_le_add_left hA _)
    rw [add_comm 1] at h4
    simp only [Cardinal.mk_fin, Nat.cast_add, Nat.cast_one] at h4 ⊢
    exact Cardinal.add_one_le_add_one_iff.mp h4
  have h5 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite A x h3).1
  exact h5.map' (f := D.val) Subtype.val_injective

def hyperplaneThroughPointCoords (a : Fin (m + 1)) (u : Fin (m + 1) → A) : Fin (m + 1) → MvPolynomial (Fin m) A :=
  Fin.insertNth a (-∑ l, C (u (a.succAbove l)) * X l) X

omit [IsDomain A] in
theorem eval_hyperplaneThroughPointCoords {Ω : Type} [CommRing Ω] (ψ : A →+* Ω) (a : Fin (m + 1)) (u : Fin (m + 1) → A) (hu : u a = 1)
    (t : Fin (m + 1) → Ω) (ht : ∑ j, t j * ψ (u j) = 0) (j : Fin (m + 1)) :
    eval₂ ψ (fun l => t (a.succAbove l)) (hyperplaneThroughPointCoords a u j) = t j := by
  rw [Fin.sum_univ_succAbove _ a, hu, map_one, mul_one] at ht
  refine Fin.succAboveCases a ?_ (fun l => ?_) j
  · rw [eq_neg_of_add_eq_zero_left ht, ← coe_eval₂Hom]
    simp [hyperplaneThroughPointCoords, mul_comm]
  · simp [hyperplaneThroughPointCoords]

omit [IsDomain A] in
theorem sig_orth {Ω : Type} [CommRing Ω] (ψ : A →+* Ω) (a : Fin (m + 1)) (u : Fin (m + 1) → A)
    (hu : u a = 1) (w : Fin m → Ω) : ∑ j, eval₂ ψ w (hyperplaneThroughPointCoords a u j) * ψ (u j) = 0 := by
  rw [Fin.sum_univ_succAbove _ a, hu, map_one, mul_one, ← coe_eval₂Hom]
  simp [hyperplaneThroughPointCoords, mul_comm]

def formOnHyperplanePairs (a : Fin (m + 1)) (u : Fin (m + 1) → A) (G : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K) :
    MvPolynomial (Fin m) (MvPolynomial (Fin m) A) :=
  aeval (Sum.elim (fun j => C (hyperplaneThroughPointCoords a u j)) fun j => map C (hyperplaneThroughPointCoords a u j)) G

omit [IsDomain A] in
theorem eval_formOnHyperplanePairs {Ω : Type} [CommRing Ω] [Algebra K Ω] (ψ : A →ₐ[K] Ω) (a : Fin (m + 1))
    (u : Fin (m + 1) → A) (G : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) K) (t w : Fin m → Ω) :
    eval w (map (eval₂Hom (ψ : A →+* Ω) t) (formOnHyperplanePairs a u G)) =
      aeval (Sum.elim (fun j => eval₂ (ψ : A →+* Ω) t (hyperplaneThroughPointCoords a u j))
        fun j => eval₂ (ψ : A →+* Ω) w (hyperplaneThroughPointCoords a u j)) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [formOnHyperplanePairs]
  | add p q hp hq => simp only [formOnHyperplanePairs, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [formOnHyperplanePairs, map_mul] at *
    rw [hp]; congr 1
    rcases i with j | j
    · simp
    · simp only [aeval_X, Sum.elim_inr]
      rw [map_map, eval_map]; congr 1; ext; simp

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
