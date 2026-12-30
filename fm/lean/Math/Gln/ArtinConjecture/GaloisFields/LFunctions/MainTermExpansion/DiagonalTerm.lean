import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.Biadditivity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem exponentialProductIdentity_holds : ExponentialProductIdentity := by
  intro A
  have hAs := A.as
  have hL1 := A.l1
  have hB41 := A.b41
  unfold AsaiContinuation ForallTwistData at hAs
  unfold L1D ForallTwistData at hL1
  unfold SatakeBoundAndDual ForallTwistData at hB41
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hSet T gc hb R
  obtain ⟨K₁, hK₁⟩ := (hB41 k k' L K hSet T gc hb).1 R
  have hstar := (hB41 k k' L K hSet T gc hb).2
  obtain ⟨CL, hCL⟩ := hL1 k k' L K hSet T gc hb R
  refine ⟨3, fun n Tw m π hR u hu => ?_⟩
  have hpos : ∀ p : (base T).P, 0 < nm p := fun p => ArtinGaloisProofs.NormSquareSeriesBound.primePowerNorm_base_pos T p
  have hrk : ∀ a, (base T).rank (π a) ≤ R := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hR
  set K' := |K₁| with hK'
  have hd : ∀ a p, ‖(W0 T Tw n gc).dat (π a) p‖ ≤ K' := by
    intro a p
    have h1 := hK₁ (π a) p (hrk a)
    have hnm : (1 : ℝ) ≤ (nm p : ℝ) := by exact_mod_cast hpos p
    have hx1 : (nm p : ℝ) ^ (-th R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnm (by
      have : 0 ≤ th R := by unfold th; positivity
      linarith)
    have hx0 : 0 ≤ (nm p : ℝ) ^ (-th R) := Real.rpow_nonneg (by linarith) _
    have h2 : ‖(W0 T Tw n gc).dat (π a) p‖ ≤ ‖(base T).dat (π a) p‖ := by
      unfold TowerWithFamilies.dat off; split_ifs <;> simp
    calc ‖(W0 T Tw n gc).dat (π a) p‖ ≤ K₁ * (nm p : ℝ) ^ (-th R) := h2.trans h1
      _ ≤ |K₁| * 1 := mul_le_mul (le_abs_self _) hx1 hx0 (abs_nonneg _)
      _ = K' := mul_one _
  have hK0 : 0 ≤ K' := abs_nonneg _
  have hs2 : Summable fun p : (base T).P => (nm p : ℝ) ^ (-2 : ℝ) :=
    ArtinGaloisProofs.a4b.summable_primePowerNorm_rpow_neg (ArtinGalois.PW.placeNormCount_holds k) (by norm_num)
  set a : Fin m → (base T).P → ℂ := fun j => sh ((W0 T Tw n gc).dat (π j)) (u j) with hadef
  have hre3 : ∀ j, (3 : ℝ) ≤ (u j).re := hu
  have ha : ∀ j p, ‖a j p‖ ≤ K' * (nm p : ℝ) ^ (-(3 : ℝ)) := fun j p =>
    sh_norm_le _ K' (hd j) hpos (u j) 3 (hre3 j) p
  have hnm3 : ∀ p : (base T).P, (nm p : ℝ) ^ (-(3 : ℝ)) ≤ (nm p : ℝ) ^ (-2 : ℝ) := fun p =>
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos p) (by norm_num)
  have hsQ : ∀ j j', Summable fun p => a j p * a j' (bar p) := by
    intro j j'
    refine Summable.of_norm_bounded (hs2.mul_left (K' * K')) fun p => ?_
    rw [norm_mul]
    have h1 := ha j p
    have h2 := ha j' (bar p)
    rw [primeNorm_conjugate_eq] at h2
    have h3 : (nm p : ℝ) ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpos p) (by norm_num)
    have h4 : 0 ≤ (nm p : ℝ) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc ‖a j p‖ * ‖a j' (bar p)‖ ≤ (K' * (nm p : ℝ) ^ (-(3 : ℝ))) * (K' * 1) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left h3 hK0)) (norm_nonneg _) (by positivity)
      _ ≤ K' * K' * (nm p : ℝ) ^ (-2 : ℝ) := by nlinarith [hnm3 p]
  have hsT : ∀ j, Summable fun p => mu p * a j p / (Real.sqrt (deg p) : ℂ) := by
    intro j
    refine Summable.of_norm_bounded (hs2.mul_left K') fun p => ?_
    have hmu : ‖mu p‖ ≤ 1 := by unfold mu; split_ifs <;> simp
    have hsq : ‖((Real.sqrt (deg p) : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rcases Nat.eq_zero_or_pos (deg p) with h | h
      · simp [h]
      · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast h))
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    calc ‖mu p‖ * ‖a j p‖ * ‖((Real.sqrt (deg p) : ℂ))⁻¹‖ ≤ 1 * (K' * (nm p : ℝ) ^ (-(3 : ℝ))) * 1 :=
          mul_le_mul (mul_le_mul hmu (ha j p) (norm_nonneg _) zero_le_one) hsq (norm_nonneg _) (by positivity)
      _ ≤ K' * (nm p : ℝ) ^ (-2 : ℝ) := by nlinarith [hnm3 p]
  set Q : Fin m → Fin m → ℂ := fun j j' =>
    pr (sh ((W0 T Tw n gc).dat (π j)) (u j + u j')) ((W0 T Tw n gc).dat (π j')) with hQdef
  have hQa : ∀ j j', pr (a j) (a j') = Q j j' := fun j j' => pairing_shift_shift _ _ _ _ hpos
  have hQsym : ∀ j j', Q j j' = Q j' j := fun j j' => by rw [← hQa, ← hQa, pairing_comm₃]
  set T1 : Fin m → ℂ := fun j => ∑' p, mu p * a j p / (Real.sqrt (deg p) : ℂ) with hyp297
  have hAsC : ∀ j, AsC (W0 T Tw n gc) 1 (π j) (u j) = u j * Apm 1 (a j) := by
    intro j
    have h := (hAs k k' L K hSet T gc hb Tw n 1 (π j)).1
    unfold AsC
    rw [dif_pos h]
    exact h.choose_spec.2 (u j) (by linarith [hre3 j])
  have hApm1 : ∀ j, Apm 1 (a j) = exp (T1 j + Q j j / 2) := by
    intro j
    unfold Apm
    rw [hQa]
    simp [hyp297]
  have hApmS : Apm (-1) (∑ j, a j) = exp (-(∑ j, T1 j) + (∑ j, ∑ j', Q j j') / 2) := by
    unfold Apm
    rw [T1_sum a hsT, pairing_sum_sum a hsQ]
    simp only [hQa, hyp297]
    congr 1
    push_cast
    ring
  have hstW : ∀ j', st ((W0 T Tw n gc).dat (conjugateDualForm (π j'))) = (W0 T Tw n gc).dat (π j') := by
    intro j'
    have h := (hstar (π j')).2.2.2
    show st (off (W0 T Tw n gc).S ((base T).dat (conjugateDualForm (π j')))) = off (W0 T Tw n gc).S ((base T).dat (π j'))
    rw [h]
    exact st_off_st _ _
  have hDEz : ∀ j j', (if π j = conjugateDualForm (π j') then 1 else u j + u j') *
      DEz (W0 T Tw n gc) (π j) (conjugateDualForm (π j')) (u j + u j') = (u j + u j') * exp (Q j j') := by
    intro j j'
    obtain ⟨K₂, hK₂⟩ := hCL Tw n 1 le_rfl
    have hr' : (base T).rank (conjugateDualForm (π j')) ≤ R := by rw [(hstar (π j')).2.1]; exact hrk j'
    obtain ⟨g, hg, -⟩ := hK₂ (π j) (conjugateDualForm (π j')) (hrk j) hr'
    have hex : ∃ G, IsEntireRankinSelbergExtension (W0 T Tw n gc) (π j) (conjugateDualForm (π j')) G := ⟨g, hg⟩
    unfold DEz
    rw [dif_pos hex, hex.choose_spec.2 (u j + u j') (by simp; linarith [hre3 j, hre3 j']), hstW]
    unfold D
    simp only [hQdef]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1 h2
    · exact absurd h2 h1
    · ring
  have e1 : (∏ j, 2 * AsC (W0 T Tw n gc) 1 (π j) (u j)) = (∏ j, 2 * u j) * exp (∑ j, (T1 j + Q j j / 2)) := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hAsC, hApm1]; ring
  have e2 : (∏ j, ∏ j', if j < j' then (if π j = conjugateDualForm (π j') then 1 else u j + u j') *
        DEz (W0 T Tw n gc) (π j) (conjugateDualForm (π j')) (u j + u j') else 1) =
      (∏ j, ∏ j', if j < j' then u j + u j' else 1) * exp (∑ j, ∑ j', if j < j' then Q j j' else 0) := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j' _ => ?_
    by_cases h : j < j'
    · rw [if_pos h, if_pos h, if_pos h, hDEz]
    · rw [if_neg h, if_neg h, if_neg h]; simp
  have e3 : (∏ j, ∏ j', exp (-pr (sh ((W0 T Tw n gc).dat (π j)) (u j + u j')) ((W0 T Tw n gc).dat (π j')))) =
      exp (-(∑ j, ∑ j', Q j j')) := by
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]
  rw [e1, e2, e3, poly_diag, hApmS]
  have htri := sum_tri Q hQsym
  rw [div_eq_mul_inv, ← Complex.exp_neg]
  have hexp : (∑ j, (T1 j + Q j j / 2)) + (∑ j, ∑ j', if j < j' then Q j j' else 0) + -(∑ j, ∑ j', Q j j') =
      -(-(∑ j, T1 j) + (∑ j, ∑ j', Q j j') / 2) := by
    rw [htri, Finset.sum_add_distrib, ← Finset.sum_div]
    ring
  calc (∏ j, 2 * u j) * exp (∑ j, (T1 j + Q j j / 2)) *
        ((∏ j, ∏ j', if j < j' then u j + u j' else 1) * exp (∑ j, ∑ j', if j < j' then Q j j' else 0)) *
        exp (-(∑ j, ∑ j', Q j j'))
      = (∏ j, 2 * u j) * (∏ j, ∏ j', if j < j' then u j + u j' else 1) *
        exp ((∑ j, (T1 j + Q j j / 2)) + (∑ j, ∑ j', if j < j' then Q j j' else 0) + -(∑ j, ∑ j', Q j j')) := by
          rw [Complex.exp_add, Complex.exp_add]; ring
    _ = _ := by rw [hexp]
end ArtinGaloisProofs.ResidueExpansionBound
