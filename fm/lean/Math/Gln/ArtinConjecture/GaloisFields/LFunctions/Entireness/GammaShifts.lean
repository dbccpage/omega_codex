import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entLocC
open ArtinGalois.Par

theorem gamP_eq_prod_complexGamma (μ : Multiset ℂ) (u : ℂ) :
    ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u = (μ.map fun m => Gammaℂ (1 / 2 + u + m)).prod := by
  unfold ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct
  congr 1

theorem gam_cancel (μ : Multiset ℂ) (u : ℂ) (hu : 0 < u.re) (hμ : ∀ m ∈ μ, -(1 / 2 : ℝ) < m.re) :
    ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u * (μ.map fun m => (Gammaℂ (1 / 2 + u + m))⁻¹).prod = 1 := by
  rw [gamP_eq_prod_complexGamma, ← Multiset.prod_map_mul]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hx
  have h1 := hμ m hm
  have hre : 0 < (1 / 2 + u + m).re := by
    simp only [add_re, div_re, one_re]
    norm_num
    linarith
  refine mul_inv_cancel₀ ?_
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hre)
  have hb : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Ne, cpow_eq_zero_iff]
  tauto

theorem multiset_prod_map_finset_sum {ι : Type} (s : Finset ι) (M : ι → Multiset ℂ) (f : ℂ → ℂ) :
    ((∑ i ∈ s, M i).map f).prod = ∏ i ∈ s, ((M i).map f).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

def sh {K : Type} [Field K] [NumberField K] (η : Fam K) : Multiset ℂ :=
  ∑ w : InfinitePlace K, if h : w.IsReal then 0 else
    (η.co w (InfinitePlace.not_isReal_iff_isComplex.1 h)).map fun c => c.2 + (c.1.natAbs : ℂ) / 2

theorem invLFactorInfinite_eq {K : Type} [Field K] [NumberField K] (η : Fam K) (hK : ∀ w : InfinitePlace K, ¬ w.IsReal)
    (s : ℂ) : invLFactorInfinite η s = ((sh η).map fun m => (Gammaℂ (s + m))⁻¹).prod := by
  unfold invLFactorInfinite sh
  rw [multiset_prod_map_finset_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [dif_neg (hK w), dif_neg (hK w)]
  simp only [invLFactorComplex, Multiset.map_map, Function.comp_def, add_assoc]

theorem card_sh {K : Type} [Field K] [NumberField K] (η : Fam K) (hK : ∀ w : InfinitePlace K, ¬ w.IsReal) :
    (sh η).card = Fintype.card (InfinitePlace K) * η.n := by
  unfold sh
  rw [Multiset.card_sum]
  rw [Finset.card_univ.symm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [dif_neg (hK w), Multiset.card_map, η.dimC]

theorem mem_sh {K : Type} [Field K] [NumberField K] (η : Fam K) {m : ℂ} (hm : m ∈ sh η) :
    ∃ w hw, ∃ c ∈ η.co w hw, m = c.2 + (c.1.natAbs : ℂ) / 2 := by
  unfold sh at hm
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hm
  by_cases h : w.IsReal
  · rw [dif_pos h] at hw; simp at hw
  · rw [dif_neg h] at hw
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hw
    exact ⟨w, _, c, hc, rfl⟩

theorem card_tensor_complexParameter (P Q : ComplexParameter₅) : (tensorComplex P Q).card = P.card * Q.card := by
  simp [tensorComplex, Multiset.card_bind]

theorem no_real {k K : DworkFamily.St.Fld} [NumberField k] [IsCMField k] [NumberField K] (h : k ≤ K) :
    ∀ w : InfinitePlace K, ¬ w.IsReal := by
  let _ := ArtinGalois.alg h
  intro w hw
  have := hw.comap (algebraMap k K)
  exact (NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (NumberField.IsTotallyComplex.isComplex _)) this

end ArtinGaloisProofs.entLocC
