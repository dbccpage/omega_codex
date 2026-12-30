import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.PlaceDegrees

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RatFuncGenusZero

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree

variable {k : Type} [Field k]

theorem exp_sum' {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (exp (f i) : ℤᵐ⁰) = exp (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, exp_add]

def gq : Option (HeightOneSpectrum k[X]) → RatFunc k
  | none => 1
  | some u => algebraMap k[X] (RatFunc k) (gn u)

theorem placeFunction_gq_ne_zero (o : Option (HeightOneSpectrum k[X])) : gq o ≠ 0 := by
  cases o with
  | none => simp [gq]
  | some u => simp [gq, primeGenerator_ne_zero]

theorem wv_some_gq_eq_ite (u : HeightOneSpectrum k[X]) (o : Option (HeightOneSpectrum k[X])) :
    wv (some u) (gq o) = if o = some u then exp (-1) else 1 := by
  cases o with
  | none => simp [gq]
  | some u' =>
    by_cases h : u' = u
    · subst h; simp [gq, wv_primeGenerator_self]
    · show wv (some u) (algebraMap k[X] (RatFunc k) (gn u')) = _
      rw [if_neg (by simpa using h)]
      exact wv_primeGenerator_of_ne (Ne.symm h)

theorem wv_none_gq_eq_exp_deg (o : Option (HeightOneSpectrum k[X])) :
    wv none (gq o) = exp (((if o = none then 0 else (pl o).deg : ℕ)) : ℤ) := by
  cases o with
  | none => simp [gq]
  | some u => simp [gq, wv_none_polynomial_eq_exp_natDegree (primeGenerator_ne_zero u), deg_some]

def hh (D : B.HDiv k (RatFunc k)) : RatFunc k := ∏ V ∈ D.support, gq (plE.symm V) ^ (D V)

theorem auxiliary_value_ne_zero (D : B.HDiv k (RatFunc k)) : hh D ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (placeFunction_gq_ne_zero _)

theorem wv_some_hh_eq_exp_neg (u : HeightOneSpectrum k[X]) (D : B.HDiv k (RatFunc k)) :
    wv (some u) (hh D) = exp (-(D (pl (some u)))) := by
  rw [hh, map_prod]
  have e : ∀ V ∈ D.support, wv (some u) (gq (plE.symm V) ^ (D V)) =
      if V = pl (some u) then exp (-(D V)) else 1 := by
    intro V _
    rw [map_zpow₀, wv_some_gq_eq_ite]
    by_cases h : V = pl (some u)
    · have h' : plE.symm V = some u := by rw [Equiv.symm_apply_eq, plE_apply, h]
      rw [if_pos h', if_pos h, ← exp_zsmul]; simp
    · have h' : ¬ plE.symm V = some u := by rw [Equiv.symm_apply_eq, plE_apply]; exact h
      rw [if_neg h', if_neg h, one_zpow]
  rw [Finset.prod_congr rfl e, Finset.prod_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h]; simp

theorem wv_none_hh_eq_exp_deg_sub (D : B.HDiv k (RatFunc k)) :
    wv none (hh D) = exp (D.deg - D (pl none)) := by
  rw [hh, map_prod]
  have e : ∀ V ∈ D.support, wv none (gq (plE.symm V) ^ (D V)) =
      exp (D V * V.deg - if V = pl none then D V else 0) := by
    intro V _
    rw [map_zpow₀, wv_none_gq_eq_exp_deg, ← exp_zsmul]
    congr 1
    by_cases h : V = pl none
    · have h' : plE.symm V = none := by rw [Equiv.symm_apply_eq, plE_apply, h]
      rw [if_pos h', if_pos h, h, deg_none]; simp
    · have h' : ¬ plE.symm V = none := by rw [Equiv.symm_apply_eq, plE_apply]; exact h
      rw [if_neg h', if_neg h, ← plE_apply, Equiv.apply_symm_apply]
      simp
  rw [Finset.prod_congr rfl e, exp_sum', Finset.sum_sub_distrib, Finset.sum_ite_eq']
  congr 1
  have hd : D.deg = ∑ V ∈ D.support, D V * (V.deg : ℤ) := rfl
  rw [hd]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h]

def phi (D : B.HDiv k (RatFunc k)) : k[X] →ₗ[k] RatFunc k :=
  (LinearMap.mulRight k (hh D)⁻¹) ∘ₗ (IsScalarTower.toAlgHom k k[X] (RatFunc k)).toLinearMap

theorem phi_apply (D : B.HDiv k (RatFunc k)) (p : k[X]) :
    phi D p = algebraMap k[X] (RatFunc k) p * (hh D)⁻¹ := rfl

theorem phi_inj (D : B.HDiv k (RatFunc k)) : Function.Injective (phi D) := by
  intro p q h
  rw [phi_apply, phi_apply] at h
  exact IsFractionRing.injective k[X] (RatFunc k)
    (mul_right_cancel₀ (inv_ne_zero (auxiliary_value_ne_zero D)) h)

theorem set_eq (D : B.HDiv k (RatFunc k)) :
    {f | B.InL D f} = phi D '' (degreeLT k (D.deg + 1).toNat) := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, mem_degreeLT]
  rw [inL_iff]
  constructor
  · intro hf
    by_cases f0 : f = 0
    · exact ⟨0, by simp, by simp [f0]⟩
    have hf0 := fun o => wv_ne_zero_of_ne_zero o f0
    have hg : ∀ u : HeightOneSpectrum k[X],
        (u.valuation (RatFunc k)) (f * hh D) ≤ 1 := by
      intro u
      have h1 := hf (some u)
      show wv (some u) (f * hh D) ≤ 1
      rw [map_mul, wv_some_hh_eq_exp_neg, ← exp_log (hf0 (some u)), ← exp_add, ← exp_zero, exp_le_exp]
      rw [← exp_log (hf0 (some u)), exp_le_exp] at h1
      omega
    obtain ⟨p, hp⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc k) _ hg
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hp
      exact mul_ne_zero f0 (auxiliary_value_ne_zero D) hp.symm
    refine ⟨p, ?_, ?_⟩
    · have h1 := hf none
      have h2 : wv none (algebraMap k[X] (RatFunc k) p) = wv none (f * hh D) := by rw [hp]
      rw [wv_none_polynomial_eq_exp_natDegree hp0, map_mul, wv_none_hh_eq_exp_deg_sub, ← exp_log (hf0 none), ← exp_add,
        exp_inj] at h2
      rw [← exp_log (hf0 none), exp_le_exp] at h1
      rw [← natDegree_lt_iff_degree_lt hp0]
      omega
    · rw [phi_apply, hp, mul_assoc, mul_inv_cancel₀ (auxiliary_value_ne_zero D), mul_one]
  · rintro ⟨p, hp, rfl⟩ o
    by_cases p0 : p = 0
    · simp [p0]
    have hpd : (p.natDegree : ℤ) ≤ D.deg := by
      rw [← natDegree_lt_iff_degree_lt p0] at hp
      omega
    rw [phi_apply]
    cases o with
    | none =>
      rw [map_mul, map_inv₀, wv_none_polynomial_eq_exp_natDegree p0, wv_none_hh_eq_exp_deg_sub, ← exp_neg, ← exp_add, exp_le_exp]
      omega
    | some u =>
      have hne : wv (some u) (algebraMap k[X] (RatFunc k) p) ≠ 0 := wv_ne_zero_of_ne_zero _ (by simpa using p0)
      have hle := wv_some_polynomial_le_one u p
      rw [map_mul, map_inv₀, wv_some_hh_eq_exp_neg, ← exp_log hne, ← exp_neg, ← exp_add, exp_le_exp]
      rw [← exp_log hne, ← exp_zero, exp_le_exp] at hle
      omega

theorem LSp_eq_map_degreeLT (D : B.HDiv k (RatFunc k)) :
    B.LSp D = (degreeLT k (D.deg + 1).toNat).map (phi D) := by
  rw [B.LSp, set_eq, ← Submodule.map_coe, Submodule.span_eq]

theorem ratFunc_riemannRochSpace_finiteDimensional (D : B.HDiv k (RatFunc k)) : FiniteDimensional k (B.LSp D) := by
  rw [LSp_eq_map_degreeLT]
  have : FiniteDimensional k (degreeLT k (D.deg + 1).toNat) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k _).symm
  exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective _ (phi_inj D) _)

theorem ratFunc_finrank_riemannRochSpace (D : B.HDiv k (RatFunc k)) :
    Module.finrank k (B.LSp D) = (D.deg + 1).toNat := by
  rw [LSp_eq_map_degreeLT, ← (Submodule.equivMapOfInjective _ (phi_inj D) _).finrank_eq,
    (degreeLTEquiv k _).finrank_eq, Module.finrank_fin_fun]

theorem isGenus : B.IsGenus k (RatFunc k) 0 := by
  refine ⟨fun D => ⟨ratFunc_riemannRochSpace_finiteDimensional D, ?_⟩, ⟨0, ?_⟩⟩
  · rw [ratFunc_finrank_riemannRochSpace]; omega
  · have h0 : (0 : B.HDiv k (RatFunc k)).deg = 0 := by simp [B.HDiv.deg]
    rw [ratFunc_finrank_riemannRochSpace, h0]; rfl

end RatFuncGenusZero
end G
end PadicSections
