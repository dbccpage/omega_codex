import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.ReductionToRationalFunctionField

noncomputable section

namespace PadicSections.G.BoundedPolynomialFiniteness

open PadicSections.G.NorthcottReduction

abbrev Ap (p d : ℕ) : Type := MvPolynomial (Fin d) (ZMod p)

theorem finite_totalDegree_le (p d D : ℕ) [Fact p.Prime] :
    {q : Ap p d | q.totalDegree ≤ D}.Finite := by
  classical
  let B : Finset (Fin d →₀ ℕ) :=
    (Finset.univ : Finset (Fin d → Fin (D + 1))).image
      (fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)))
  let F : (B → ZMod p) → Ap p d := fun c => ∑ e : B, MvPolynomial.monomial (e : Fin d →₀ ℕ) (c e)
  refine (Set.finite_range F).subset ?_
  intro q hq
  have hsupp : q.support ⊆ B := by
    intro e he
    have h1 := MvPolynomial.le_totalDegree he
    simp only [Finset.mem_image, Finset.mem_univ, true_and, B]
    refine ⟨fun i => ⟨e i, ?_⟩, ?_⟩
    · have : e i ≤ e.sum (fun _ n => n) := by
        classical
        rw [Finsupp.sum]
        by_cases hi : i ∈ e.support
        · exact Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      have hq' : q.totalDegree ≤ D := hq
      omega
    · ext i; simp
  refine ⟨fun e => q.coeff e, ?_⟩
  simp only [F]
  conv_rhs => rw [MvPolynomial.as_sum q]
  rw [Finset.sum_coe_sort B (fun e => MvPolynomial.monomial e (q.coeff e))]
  symm
  refine Finset.sum_subset hsupp ?_
  · intro e _ he
    rw [MvPolynomial.notMem_support_iff.mp he, map_zero]


theorem finite_natDegree_le_totalDegree_le (p d n D : ℕ) [Fact p.Prime] :
    {P : Polynomial (Ap p d) | P.natDegree ≤ n ∧ ∀ j, (P.coeff j).totalDegree ≤ D}.Finite := by
  classical
  have hQ := finite_totalDegree_le p d D
  have : Finite {q : Ap p d | q.totalDegree ≤ D} := hQ.to_subtype
  let G : (Fin (n + 1) → {q : Ap p d | q.totalDegree ≤ D}) → Polynomial (Ap p d) :=
    fun c => ∑ j : Fin (n + 1), Polynomial.monomial (j : ℕ) ((c j : Ap p d))
  refine (Set.finite_range G).subset ?_
  rintro P ⟨hn, hc⟩
  refine ⟨fun j => ⟨P.coeff j, hc j⟩, ?_⟩
  simp only [G]
  rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.monomial j (P.coeff j)) (n + 1)]
  exact (Polynomial.as_sum_range' P (n + 1) (by omega)).symm

abbrev mvPolynomialToExtensionField (p d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] : Ap p d →+* k :=
  (algebraMap (MvRatFuncZMod p d) k).comp (algebraMap (Ap p d) (MvRatFuncZMod p d))

theorem mvPolynomialToExtensionField_inj (p d : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] :
    Function.Injective (mvPolynomialToExtensionField p d k) :=
  (algebraMap (MvRatFuncZMod p d) k).injective.comp (IsFractionRing.injective (Ap p d) (MvRatFuncZMod p d))

theorem finite_roots_eval_polynomial (p d : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    (P : Polynomial (Ap p d)) (hP : P ≠ 0) :
    {t : k | P.eval₂ (mvPolynomialToExtensionField p d k) t = 0}.Finite := by
  classical
  have hm : P.map (mvPolynomialToExtensionField p d k) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (mvPolynomialToExtensionField_inj p d k)).mpr hP
  refine ((P.map (mvPolynomialToExtensionField p d k)).roots.toFinset.finite_toSet).subset ?_
  intro t ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_map]
  exact ht

def RootOfBoundedPolynomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    [IsAlgClosure (MvRatFuncZMod p d) k] (S : Finset k) (δ : ℕ), ∃ D : ℕ, ∀ t : k,
    (minpoly (MvRatFuncZMod p d) t).natDegree ≤ δ → (∃ y₀ y₁ : k, y₀ ≠ 0 ∧ t * y₀ = y₁ ∧
      ∀ w : ValuationSubring k, (∃ γ ∈ S, w.valuation y₀ ≤ w.valuation γ) ∧
        ∃ γ ∈ S, w.valuation y₁ ≤ w.valuation γ) →
    ∃ P : Polynomial (Ap p d), P ≠ 0 ∧ P.natDegree ≤ δ ∧ (∀ j, (P.coeff j).totalDegree ≤ D) ∧
      P.eval₂ (mvPolynomialToExtensionField p d k) t = 0

theorem northcottRationalFunctionField_of_root (h : RootOfBoundedPolynomial) : NorthcottRationalFunctionField := by
  intro p _ d k _ _ _ S δ
  obtain ⟨D, hD⟩ := h p d k S δ
  refine (Set.Finite.biUnion (finite_natDegree_le_totalDegree_le p d δ D)
    (t := fun P => if P = 0 then (∅ : Set k) else {t : k | P.eval₂ (mvPolynomialToExtensionField p d k) t = 0})
    ?_).subset ?_
  · intro P _
    by_cases hP : P = 0
    · simp [hP]
    · simp only [hP, if_false]; exact finite_roots_eval_polynomial p d k P hP
  · rintro t ⟨hdeg, hy⟩
    obtain ⟨P, hP0, hPn, hPc, hPt⟩ := hD t hdeg hy
    simp only [Set.mem_iUnion]
    exact ⟨P, ⟨hPn, hPc⟩, by simp only [hP0, if_false]; exact hPt⟩

end PadicSections.G.BoundedPolynomialFiniteness
