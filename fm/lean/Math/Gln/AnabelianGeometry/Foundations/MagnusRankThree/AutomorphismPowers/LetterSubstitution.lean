import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.ChangeOfLetters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.WeightFiltration

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.TruncCoef

section
variable {X : Type} (p : ℕ)

theorem unitWeightIdeal_smul_of_pow_dvd {a k : ℕ} {c : ℤ} (hc : (p : ℤ) ^ k ∣ c) {P : FreeAlgebra ℤ X}
    (hP : TruncCoef.J p (fun _ : X => 1) a P) : TruncCoef.J p (fun _ : X => 1) (k + a) (c • P) := by
  intro v
  rw [coef_smul]
  refine dvd_trans (pow_dvd_pow _ (show k + a - freeMonoidWordWeight (fun _ : X => 1) v ≤
    k + (a - freeMonoidWordWeight (fun _ : X => 1) v) by omega)) ?_
  rw [pow_add]
  exact mul_dvd_mul hc (hP v)

theorem unitWeightIdeal_sum {d : ℕ} {ι : Type} (s : Finset ι) (f : ι → FreeAlgebra ℤ X)
    (h : ∀ i ∈ s, TruncCoef.J p (fun _ : X => 1) d (f i)) :
    TruncCoef.J p (fun _ : X => 1) d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (TruncCoef.J p (fun _ : X => 1) d) (fun a b ha hb => J_add _ _ _ a b ha hb)
    (fun e => by rw [coef_zero]; exact dvd_zero _) h

theorem wordWeight_one_eq_length (v : FreeMonoid X) : freeMonoidWordWeight (fun _ : X => 1) v = v.toList.length := by
  simp [freeMonoidWordWeight, List.map_const', List.sum_replicate]

theorem unitWeightIdeal_map (ψ : FreeAlgebra ℤ X →ₐ[ℤ] FreeAlgebra ℤ X)
    (hψ : ∀ a, TruncCoef.J p (fun _ : X => 1) 1 (ψ (FreeAlgebra.ι ℤ a))) {d : ℕ}
    {P : FreeAlgebra ℤ X} (hP : TruncCoef.J p (fun _ : X => 1) d P) :
    TruncCoef.J p (fun _ : X => 1) d (ψ P) := by
  have hl : ∀ l : List X, TruncCoef.J p (fun _ : X => 1) l.length ((l.map fun a => ψ (FreeAlgebra.ι ℤ a)).prod) := by
    intro l
    induction l with
    | nil => simpa using J_zero p (fun _ : X => 1) (1 : FreeAlgebra ℤ X)
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
      exact J_mul _ _ 1 _ _ _ (hψ a) ih
  rw [TruncCoef.expand P, map_sum]
  refine unitWeightIdeal_sum p _ _ fun v _ => ?_
  rw [map_zsmul]
  have hw : ψ (word ℤ v) = (v.toList.map fun a => ψ (FreeAlgebra.ι ℤ a)).prod := by
    rw [word, map_list_prod, List.map_map]; rfl
  rw [hw]
  have := unitWeightIdeal_smul_of_pow_dvd p (hP v) (hl v.toList)
  rw [wordWeight_one_eq_length] at this
  exact J_anti _ _ (by omega) _ this

theorem unitWeightIdeal_iota (a : X) : TruncCoef.J p (fun _ : X => 1) 1 (FreeAlgebra.ι ℤ a) := by
  classical
  intro v
  have e : FreeAlgebra.ι ℤ a = word ℤ (FreeMonoid.of a) := by simp [word]
  rw [e, coef_word]
  split_ifs with h
  · subst h; simp [freeMonoidWordWeight]
  · exact dvd_zero _

theorem unitWeightIdeal_sum_smul_iota (c : X → ℤ) (s : Finset X) :
    TruncCoef.J p (fun _ : X => 1) 1 (∑ a ∈ s, c a • FreeAlgebra.ι ℤ a) := by
  refine unitWeightIdeal_sum p _ _ fun a _ => ?_
  have := unitWeightIdeal_smul_of_pow_dvd p (k := 0) (c := c a) (by simp) (unitWeightIdeal_iota p a)
  rwa [Nat.zero_add] at this

theorem exists_wordComb_of_unitWeightIdeal {d : ℕ} (Q : FreeAlgebra ℤ X) (hQ : TruncCoef.J p (fun _ : X => 1) d Q) :
    ∃ t : IntWordComb X, wordCombToFreeAlgebra t = Q ∧ ∀ l, (p : ℤ) ^ (d - l.length) ∣ t l := by
  refine ⟨Finsupp.mapDomain FreeMonoid.toList (FreeAlgebra.equivMonoidAlgebraFreeMonoid Q).coeff,
    ?_, fun l => ?_⟩
  · unfold wordCombToFreeAlgebra
    rw [Finsupp.sum_mapDomain_index (h := fun (l : List X) (c : ℤ) => c • freeAlgebraWord l)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    conv_rhs => rw [TruncCoef.expand Q]
    rfl
  · have e : l = FreeMonoid.toList (FreeMonoid.ofList l) := by simp
    rw [e, Finsupp.mapDomain_apply_of_injective FreeMonoid.toList.injective]
    have := hQ (FreeMonoid.ofList l)
    rw [wordWeight_one_eq_length] at this
    exact this
end

theorem unitWeightIdeal_toAdaptedLetters (p : ℕ) [Fact p.Prime] (g N : ℕ) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    {d : ℕ} {P : FreeAlgebra ℤ (SL g)} (hP : TruncCoef.J p (fun _ : SL g => 1) d P) :
    TruncCoef.J p (fun _ : SL g => 1) d (ToAdaptedLetters p g N κ P) :=
  unitWeightIdeal_map p _ (fun a => by rw [sig_iota]; exact unitWeightIdeal_sum_smul_iota p _ _) hP

end MagnusRankThree
end PadicSections
