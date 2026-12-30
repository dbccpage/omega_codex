import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.ResidueCardinalityProducts
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

def DivSet (L₀ : ℕ) : Set (places k).V := {v | ((L₀ : ℕ) : 𝓞 k) ∈ v.1.asIdeal}

theorem divSet_finite {L₀ : ℕ} (hL : 0 < L₀) : (DivSet (k := k) L₀).Finite := by
  have h1 : {u : RamanujanSelberg.Pl k | u.asIdeal ∣ Ideal.span {((L₀ : ℕ) : 𝓞 k)}}.Finite := by
    apply Ideal.finite_factors
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hL.ne'
  refine (h1.preimage (f := fun v : (places k).V => v.1) (fun a _ b _ h => Subtype.ext h)).subset ?_
  intro v hv
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Ideal.dvd_span_singleton]
  exact hv

def DivisorPlacesNormProduct (L₀ R : ℕ) (hL : 0 < L₀) : ℝ :=
  ∏ v ∈ (divSet_finite (k := k) hL).toFinset, (‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * R))⁻¹

theorem l_le_one (L₀ : ℕ) (u : RamanujanSelberg.Pl k) : ‖(L₀ : u.adicCompletion k)‖ ≤ 1 := ArtinGaloisProofs.SliceMinorEstimates.norm_level_le_one L₀ u

theorem l_pos {L₀ : ℕ} (hL : 0 < L₀) (u : RamanujanSelberg.Pl k) : 0 < ‖(L₀ : u.adicCompletion k)‖ := ArtinGaloisProofs.SliceMinorEstimates.localNormLevel_pos hL u

theorem l_eq_one (L₀ : ℕ) (v : (places k).V) (hv : v ∉ DivSet (k := k) L₀) : ‖(L₀ : v.1.adicCompletion k)‖ = 1 :=
  le_antisymm (l_le_one L₀ v.1) (not_lt.1 fun h => hv ((ArtinGaloisProofs.SliceMinorEstimates.norm_level_lt_one_iff L₀ v.1).1 h))

theorem prod_l {L₀ : ℕ} (hL : 0 < L₀) (r R : ℕ) (hrR : r ≤ R) (W : Finset (places k).V) :
    (∏ v ∈ W, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r))⁻¹ ≤ DivisorPlacesNormProduct (k := k) L₀ R hL := by
  set D := (divSet_finite (k := k) hL).toFinset with hD
  have hpos : ∀ v : (places k).V, 0 < ‖(L₀ : v.1.adicCompletion k)‖ := fun v => l_pos hL v.1
  have e1 : ∏ v ∈ W, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) = ∏ v ∈ W ∩ D, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) := by
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro v hvW hv
    have : v ∉ DivSet (k := k) L₀ := by
      intro h; exact hv (Finset.mem_inter.2 ⟨hvW, (Set.Finite.mem_toFinset _).2 h⟩)
    rw [l_eq_one L₀ v this, one_pow]
  have e2 : ∏ v ∈ D, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * R) ≤ ∏ v ∈ W ∩ D, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right : W ∩ D ⊆ D)]
    calc (∏ v ∈ D \ (W ∩ D), ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * R)) * ∏ v ∈ W ∩ D, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * R)
        ≤ 1 * ∏ v ∈ W ∩ D, ‖(L₀ : v.1.adicCompletion k)‖ ^ (4 * r) := by
          apply mul_le_mul
          · exact Finset.prod_le_one₀ (fun v _ => pow_nonneg (hpos v).le _) fun v _ => pow_le_one₀ (hpos v).le (l_le_one _ _)
          · exact Finset.prod_le_prod₀ (fun v _ => pow_nonneg (hpos v).le _) fun v _ =>
              pow_le_pow_of_le_one (hpos v).le (l_le_one _ _) (by omega)
          · exact Finset.prod_nonneg fun v _ => pow_nonneg (hpos v).le _
          · exact zero_le_one
      _ = _ := one_mul _
  unfold DivisorPlacesNormProduct
  rw [← hD, Finset.prod_inv_distrib, e1]
  exact inv_anti₀ (Finset.prod_pos fun v _ => pow_pos (hpos v) _) e2

end ArtinGaloisProofs.SliceLevelBound
