import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.GenusLowerBound
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace H

open Polynomial PadicSections.B

variable {q : ℕ} {k : Type} [Field k] [IsDomain (ArtinSchreierRing q k)]

theorem baseCoord_mem_of_ne_placeAtInfinity (hq : 2 ≤ q) (hodd : Odd q) (V : HPlace k (ArtinSchreierFunctionField q k))
    (hV : V ≠ ArtinSchreierPlaceAtInfinity hq) : ArtinSchreierBaseCoord q k ∈ V.1 := by
  by_contra h
  exact hV (place_unique_of_artinSchreierBaseCoord_notMem hq hodd V _ h (artinSchreierPlaceAtInfinity_spec hq))

theorem artinSchreier_monomial_mem_riemannRochSpace (hq : 2 ≤ q) (hodd : Odd q) (n i j : ℕ) (h : q * i + 2 * j ≤ n) :
    InL (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)) (ArtinSchreierBaseCoord q k ^ i * ArtinSchreierRoot q k ^ j) := by
  intro V t ht
  by_cases hV : V = ArtinSchreierPlaceAtInfinity hq
  · subst hV
    have hP := artinSchreierPlaceAtInfinity_spec (k := k) hq
    obtain ⟨-, -, hγ⟩ := artinSchreierPoleValue_spec hq hodd _ hP
    rw [Finsupp.single_eq_same, valuation_uniformizer_eq_poleValue_inv hq hodd _ hP t ht, artinSchreier_valuation_monomial hq hodd _ hP,
      inv_zpow', neg_neg, zpow_natCast]
    exact pow_le_pow_right₀ hγ.le h
  · have hta := baseCoord_mem_of_ne_placeAtInfinity hq hodd V hV
    have h0 : (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)) V = 0 := by
      simp [hV]
    rw [h0, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff _).2 (mul_mem (pow_mem hta _) (pow_mem (artinSchreierRoot_mem_of_baseCoord_mem hq V hta) _))

theorem linearIndependent_artinSchreier_monomials (hq : 2 ≤ q) :
    LinearIndependent k (fun x : ℕ × Fin q => ArtinSchreierBaseCoord q k ^ x.1 * ArtinSchreierRoot q k ^ (x.2 : ℕ)) := by
  convert linearIndependent_artinSchreierMonomialBasis q k hq using 1
  funext x
  obtain ⟨i, j⟩ := x
  exact (algebraMap_artinSchreierMonomialBasis q k hq i j).symm

theorem lower_l (hq : 2 ≤ q) (hodd : Odd q) (n : ℕ)
    [FiniteDimensional k (LSp (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)))] :
    ((Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin q))).filter
      (fun x => q * x.1 + 2 * (x.2 : ℕ) ≤ n)).card ≤
      Module.finrank k (LSp (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ))) := by
  set S := (Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin q))).filter
      (fun x => q * x.1 + 2 * (x.2 : ℕ) ≤ n) with hS
  have hli := (linearIndependent_artinSchreier_monomials (k := k) hq).comp (fun x : S => x.1) Subtype.val_injective
  have h1 := finrank_span_eq_card hli
  have hle : Submodule.span k (Set.range ((fun x : ℕ × Fin q => ArtinSchreierBaseCoord q k ^ x.1 *
      ArtinSchreierRoot q k ^ (x.2 : ℕ)) ∘ (fun x : S => x.1))) ≤
      LSp (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    apply Submodule.subset_span
    exact artinSchreier_monomial_mem_riemannRochSpace hq hodd n x.1.1 x.1.2 (Finset.mem_filter.1 x.2).2
  have := Submodule.finrank_mono hle
  rw [h1, Fintype.card_coe] at this
  exact this

theorem artinSchreier_valuation_uniformizer_ne_zero (V : HPlace k (ArtinSchreierFunctionField q k)) {t : ArtinSchreierFunctionField q k} (ht : IsUnif V t) :
    V.1.valuation t ≠ 0 := by
  have hx : ∃ x, x ∉ V.1 := by
    by_contra h
    rw [not_exists] at h
    exact V.2.2 (top_unique fun x _ => not_not.1 (h x))
  obtain ⟨x, hx⟩ := hx
  have hxv : 1 < V.1.valuation x := by rw [← not_le, V.1.valuation_le_one_iff]; exact hx
  have hx0 : V.1.valuation x ≠ 0 := ne_of_gt (zero_lt_one.trans hxv)
  have h1 : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_iff.2 hx0)).2 hxv
  have h2 := ht.2 _ h1
  intro h0
  rw [h0, map_inv₀] at h2
  exact inv_ne_zero hx0 (le_antisymm h2 zero_le)

theorem artinSchreier_finrank_eq_zero_of_deg_neg [Fact q.Prime] [IsAlgClosed k] [CharP k q] (hq2 : q ≠ 2)
    (hF : IsFunField k (ArtinSchreierFunctionField q k)) (E : HDiv k (ArtinSchreierFunctionField q k)) (hE : HDiv.deg E < 0) :
    Module.finrank k (LSp E) = 0 := by
  obtain ⟨-, hunif, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k (ArtinSchreierFunctionField q k) hF
  have hs := smooth_X_pow_char_sub_X (k := k) hq2
  have hp : q.Prime := Fact.out
  have hq : 2 ≤ q := hp.two_le
  have hbot : LSp E = ⊥ := by
    apply Submodule.span_eq_bot.2
    intro f hf
    have hf' : InL E f := hf
    by_contra hf0
    obtain ⟨D, hD⟩ := hdiv f hf0
    have hD0 := PadicSections.K.hyperellipticPrincipalDegreeZero_holds k (ArtinSchreierFunctionField q k) _ (q / 2) (ArtinSchreierPlaneCurve hq) hs f D hf0 hD
    have hpos : ∀ V, 0 ≤ D V + E V := by
      intro V
      obtain ⟨t, ht⟩ := hunif V
      have h1 := hf' V t ht
      rw [hD V t ht] at h1
      have ht0 := artinSchreier_valuation_uniformizer_ne_zero V ht
      have hu : 1 < (V.1.valuation t)⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 ht0)).2 ht.1
      have key : ∀ z : ℤ, V.1.valuation t ^ z = (V.1.valuation t)⁻¹ ^ (-z) := fun z => by
        rw [inv_zpow', neg_neg]
      rw [key (D V), key (-(E V))] at h1
      have := (zpow_le_zpow_iff_right₀ hu).1 h1
      omega
    have hsum : 0 ≤ HDiv.deg (D + E) := by
      rw [HDiv.deg, Finsupp.sum]
      apply Finset.sum_nonneg
      intro V _
      rw [hdeg1 V]
      simpa using hpos V
    have hadd : HDiv.deg (D + E) = HDiv.deg D + HDiv.deg E := map_add (degHom k (ArtinSchreierFunctionField q k)) D E
    omega
  rw [hbot]
  exact finrank_bot k (ArtinSchreierFunctionField q k)

end H
end PadicSections
