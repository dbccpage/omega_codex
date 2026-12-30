import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.DegreeReduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open MvPolynomial in
theorem totalDegree_pderiv_lt₃ {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) (j : Fin 2)
    (h : pderiv j P ≠ 0) : (pderiv j P).totalDegree < P.totalDegree := by
  have hm : ∀ m ∈ (pderiv j P).support, m.sum (fun _ e => e) + 1 ≤ P.totalDegree := by
    intro m hm
    have hc := mem_support_iff.mp hm
    rw [coeff_pderiv] at hc
    have hs : m + Finsupp.single j 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have := le_totalDegree hs
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  obtain ⟨m₀, hm₀⟩ : (pderiv j P).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h' => h (support_eq_empty.mp h'))
  have hpos : 0 < P.totalDegree := by have := hm m₀ hm₀; omega
  exact (Finset.sup_lt_iff (α := ℕ) hpos).mpr fun m hm' => by have := hm m hm'; omega

open MvPolynomial in
theorem derivation_eq_zero_of_algebraic_relation {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F]
    [Algebra K F] [IsScalarTower K Ω F] (p : ℕ) (hp : p.Prime) [CharP K p] [IsAlgClosed Ω]
    (F₀ : Subfield F)
    (hlin : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ F₀) → LinearIndependent K x → LinearIndependent Ω x)
    (S : Subfield F) (e : F → F) (he : DerOn S e)
    (hK : ∀ c : K, algebraMap K F c ∈ S ∧ e (algebraMap K F c) = 0)
    (dr : Derivation Ω F F) (t g : F) (ht : t ∈ F₀) (hg : g ∈ F₀) (htS : t ∈ S) (hgS : g ∈ S)
    (het : e t = 0) (hdt : dr t = 1) :
    ∀ n : ℕ, ∀ P : MvPolynomial (Fin 2) K, P.totalDegree ≤ n → P ≠ 0 → aeval ![t, g] P = 0 →
      e g = 0 := by
  have hv : ∀ j, ![t, g] j ∈ F₀ := fun j => by fin_cases j <;> simp [ht, hg]
  have hvS : ∀ j, ![t, g] j ∈ S := fun j => by fin_cases j <;> simp [htS, hgS]
  have hvT : ∀ j, ![t, g] j ∈ (⊤ : Subfield F) := fun j => Subfield.mem_top _
  have hdrD : DerOn (⊤ : Subfield F) dr := fun a _ b _ =>
    ⟨Subfield.mem_top _, map_add dr a b, by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩
  have hdrK : ∀ c : K, algebraMap K F c ∈ (⊤ : Subfield F) ∧ dr (algebraMap K F c) = 0 := fun c =>
    ⟨Subfield.mem_top _, by rw [IsScalarTower.algebraMap_apply K Ω F, Derivation.map_algebraMap]⟩
  have he0 : e 0 = 0 := by
    have := (he 0 S.zero_mem 0 S.zero_mem).2.1
    rw [add_zero] at this
    simpa using this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hPn hP hPv
  have h1 := (derOn_aeval_chain_rule S e he hK ![t, g] hvS P).2
  rw [hPv, he0, Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, het, mul_zero, zero_add] at h1
  by_cases hA : aeval ![t, g] (pderiv 1 P) = 0
  · by_cases hB : pderiv 1 P = 0
    · have h2 := (derOn_aeval_chain_rule ⊤ dr hdrD hdrK ![t, g] hvT P).2
      rw [hPv, map_zero, Fin.sum_univ_two] at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdt, mul_one, hA, zero_mul,
        add_zero] at h2
      by_cases hC : pderiv 0 P = 0
      · obtain ⟨P', h0', hv', hlt⟩ := exists_relation_totalDegree_lt p hp F₀ hlin ![t, g] hv P hP hPv
          (fun j => by fin_cases j <;> simp [hB, hC])
        exact ih _ (lt_of_lt_of_le hlt hPn) P' le_rfl h0' hv'
      · exact ih _ (lt_of_lt_of_le (totalDegree_pderiv_lt₃ P 0 hC) hPn) _ le_rfl hC h2.symm
    · exact ih _ (lt_of_lt_of_le (totalDegree_pderiv_lt₃ P 1 hB) hPn) _ le_rfl hB hA
  · exact (mul_eq_zero.mp h1.symm).resolve_left hA

end PadicSections.G.Mv
