import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import Gln.AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_pow_factorial_sub_lt_one_of_deg_le {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (V : HPlace ka K) (hd1 : 1 ≤ V.deg) {n : ℕ} (hdn : V.deg ≤ n) {a : K} (ha : a ∈ V.1) :
    V.1.valuation (a ^ ((Nat.card ka ^ n).factorial + 1) - a) < 1 := by
  classical
  haveI : Module.Finite ka (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Module.finite_of_finrank_pos (by unfold HPlace.deg at hd1; omega)
  haveI : Finite (V.ring ⧸ (V.max).comap V.ring.subtype) := Module.finite_of_finite ka
  let ψ : V.1 → (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    fun r => Submodule.Quotient.mk ⟨(r : K), r.2⟩
  have hψ : ∀ r s : V.1, ψ r = ψ s → V.1.valuation ((r : K) - s) < 1 := by
    intro r s h
    have := (Submodule.Quotient.eq _).1 h
    simpa [Submodule.mem_comap, HPlace.max] using this
  have hsurj : Function.Surjective (IsLocalRing.residue V.1) := Ideal.Quotient.mk_surjective
  let φ : IsLocalRing.ResidueField V.1 → _ := fun y => ψ (Classical.choose (hsurj y))
  have hφ : Function.Injective φ := by
    intro y z h
    rw [← Classical.choose_spec (hsurj y), ← Classical.choose_spec (hsurj z)]
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    have := hψ _ _ h
    simpa using this
  haveI : Finite (IsLocalRing.ResidueField V.1) := Finite.of_injective φ hφ
  letI : Fintype (IsLocalRing.ResidueField V.1) := Fintype.ofFinite _
  have hcard : Fintype.card (IsLocalRing.ResidueField V.1) ≤ Nat.card ka ^ n := by
    rw [Fintype.card_eq_nat_card]
    calc Nat.card (IsLocalRing.ResidueField V.1)
        ≤ Nat.card (V.ring ⧸ (V.max).comap V.ring.subtype) := Nat.card_le_card_of_injective φ hφ
      _ = Nat.card ka ^ V.deg := Module.natCard_eq_pow_finrank
      _ ≤ _ := Nat.pow_le_pow_right Nat.card_pos hdn
  have h2 : 1 < Fintype.card (IsLocalRing.ResidueField V.1) := Fintype.one_lt_card
  have key : ∀ y : IsLocalRing.ResidueField V.1, y ^ ((Nat.card ka ^ n).factorial + 1) = y := by
    intro y
    by_cases hy : y = 0
    · rw [hy, zero_pow (by omega)]
    · obtain ⟨c, hc⟩ := Nat.dvd_factorial
        (by omega : 0 < Fintype.card (IsLocalRing.ResidueField V.1) - 1)
        (by omega : Fintype.card (IsLocalRing.ResidueField V.1) - 1 ≤ Nat.card ka ^ n)
      rw [pow_succ, hc, pow_mul, FiniteField.pow_card_sub_one_eq_one y hy, one_pow, one_mul]
  have := key (IsLocalRing.residue V.1 ⟨a, ha⟩)
  rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff] at this
  simpa using this

theorem finite_zeros_of_transcendental {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hF : IsFunField ka K)
    {z : K} (hz : Transcendental ka z) : {V : HPlace ka K | V.1.valuation z < 1}.Finite := by
  classical
  by_contra hinf
  obtain ⟨T, hT, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf
    (Module.finrank (IntermediateField.adjoin ka ({z} : Set K)) K + 1)
  let D : HDiv ka K := ∑ V ∈ T, Finsupp.single V 1
  have hDV : ∀ V, D V = if V ∈ T then 1 else 0 := by
    intro V; simp [D, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h0 : 0 ≤ D := by
    rw [Finsupp.le_def]; intro V; rw [hDV]; split_ifs <;> simp
  have hc : ∀ (V : HPlace ka K) (t : K), IsUnif V t → 0 < D V →
      V.1.valuation z ≤ V.1.valuation t ^ D V := by
    intro V t ht hpos
    rw [hDV] at hpos ⊢
    split_ifs at hpos ⊢ with hV
    · rw [zpow_one]; exact ht.2 _ (hT hV)
    · simp at hpos
  have hb := PadicSections.H.zeroCountLeDegreeOnZeros_holds ka K hF z hz D h0 hc
  have hs : ∀ V : HPlace ka K, HDiv.deg (Finsupp.single V (1 : ℤ)) = V.deg := fun V => by
    simp [HDiv.deg, Finsupp.sum_single_index]
  have hdD : D.deg = ∑ V ∈ T, (V.deg : ℤ) := by
    change degHom ka K D = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun V _ => hs V
  have hdeg : (T.card : ℤ) ≤ D.deg := by
    rw [hdD, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun V _ => by
      have := (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).2
      simp only [Nat.cast_one]; exact_mod_cast this
  rw [hTc] at hdeg; push_cast at hdeg; omega

theorem finite_places_deg_le {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hF : IsFunField ka K) (n : ℕ) : {V : HPlace ka K | V.deg ≤ n}.Finite := by
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hE : 2 ≤ (Nat.card ka ^ n).factorial + 1 := by
    have := Nat.factorial_pos (Nat.card ka ^ n); omega
  have hf : Transcendental ka (x ^ ((Nat.card ka ^ n).factorial + 1) - x) := by
    have hm : (Polynomial.X ^ ((Nat.card ka ^ n).factorial + 1) - Polynomial.X : Polynomial ka).Monic :=
      Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast (by omega))
    have hnd : (Polynomial.X ^ ((Nat.card ka ^ n).factorial + 1) - Polynomial.X : Polynomial ka).natDegree
        = (Nat.card ka ^ n).factorial + 1 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp <;> omega
    have := hx.aeval _ (by rw [hnd]; omega) (by rw [hm.leadingCoeff]; exact one_mem _)
    simpa using this
  have hxi : Transcendental ka x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.1 h)
  refine ((finite_zeros_of_transcendental hF hxi).union (finite_zeros_of_transcendental hF hf)).subset ?_
  intro V hV
  by_cases hv : V.1.valuation x ≤ 1
  · right
    exact valuation_pow_factorial_sub_lt_one_of_deg_le V (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).2 hV ((V.1.valuation_le_one_iff x).1 hv)
  · left
    show V.1.valuation x⁻¹ < 1
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (lt_of_not_ge hv)

end G
end PadicSections
