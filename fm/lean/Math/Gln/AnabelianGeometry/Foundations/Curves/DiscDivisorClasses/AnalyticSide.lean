import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.PrincipalUnits
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section Dt
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
theorem discParameter_sub_const_ne_zero (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (z : Ω) : X.ta j - algebraMap Ω F z ≠ 0 := by
  intro h
  have h1 := congrFun (coeff_expansion_linear_factor X j z) 1
  rw [h, map_zero, map_zero, coeff_discParameterPower_mul, boundedLaurent_coeff_pointFactor] at h1
  simp at h1
theorem coeff_zero_ne_zero_of_principalUnit (x : K) (hx : U1 x) (j : Fin (r + 1)) : C.co x j 0 ≠ 0 := by
  intro h
  have h1 : ‖C.co (x - 1) j 0‖ ≤ ‖x - 1‖ := (C.nr (x - 1) _ (norm_nonneg _)).1 le_rfl j 0
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, h, boundedLaurent_coeff_one, if_pos rfl, zero_sub, norm_neg, norm_one] at h1
  exact absurd (h1.trans_lt hx) (lt_irrefl 1)
theorem coeff_neg_div_disc_factors_eq_zero (X : ModelInDiscsAtInfinity M τ C) (g : F) (E : HDiv Ω F) (hE : IsDivOf Ω F g E) (T : Finset (HPlace Ω F)) (jf : HPlace Ω F → Fin (r + 1)) (zf : HPlace Ω F → Ω)
    (hs : ∀ P ∈ T, ‖b.j (zf P)‖ < 1 ∧ P = X.Q (jf P) (zf P)) (hT : ∀ j z, ‖b.j z‖ < 1 → E (X.Q j z) ≠ 0 → X.Q j z ∈ T) (j : Fin (r + 1)) :
    (∀ n < (0 : ℤ), C.co (X.ex (g * (∏ P ∈ T.filter (fun P => jf P = j), (X.ta (jf P) - algebraMap Ω F (zf P)) ^ (E P))⁻¹)) j n = 0) ∧
    (∀ n < (0 : ℤ), C.co (X.ex ((g * (∏ P ∈ T.filter (fun P => jf P = j), (X.ta (jf P) - algebraMap Ω F (zf P)) ^ (E P))⁻¹)⁻¹)) j n = 0) := by
  have hH : ∏ P ∈ T.filter (fun P => jf P = j), (X.ta (jf P) - algebraMap Ω F (zf P)) ^ (E P) =
      ∏ z ∈ (T.filter (fun P => jf P = j)).image zf, (X.ta j - algebraMap Ω F z) ^ (E (X.Q j z)) := by
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro P hP
      obtain ⟨hPT, hPj⟩ := Finset.mem_filter.1 hP
      rw [hPj, ← hPj, ← (hs P hPT).2]
    · intro P hP P' hP' hz
      obtain ⟨hPT, hPj⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hP)
      obtain ⟨hPT', hPj'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hP')
      rw [(hs P hPT).2, (hs P' hPT').2, hPj, hPj', hz]
  have hTE : ∀ z, ‖b.j z‖ < 1 → E (X.Q j z) ≠ 0 → z ∈ (T.filter (fun P => jf P = j)).image zf := by
    intro z hz hE0
    have hm := hT j z hz hE0
    obtain ⟨h1, h2⟩ := discPlace_injective X hz (hs _ hm).1 (hs _ hm).2
    exact Finset.mem_image.2 ⟨X.Q j z, Finset.mem_filter.2 ⟨hm, h1.symm⟩, h2.symm⟩
  rw [hH]
  exact ⟨(coeff_neg_eq_zero_iff_regular_on_disc X j _).2 fun z' hz' => (div_disc_factors_unit_at_discPlace X j g E hE _ hTE z' hz').1,
    (coeff_neg_eq_zero_iff_regular_on_disc X j _).2 fun z' hz' => (div_disc_factors_unit_at_discPlace X j g E hE _ hTE z' hz').2⟩
end Dt
section Dt2
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
theorem principalUnit_prod₃ (C : Ce K) {ι : Type} (T : Finset ι) (v : ι → K) (h : ∀ i ∈ T, U1 (v i)) : U1 (∏ i ∈ T, v i) := by
  induction T using Finset.induction_on with
  | empty => simpa using principalUnit_one
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    exact principalUnit_mul₄ C (h a (Finset.mem_insert_self a T)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem prod_zpow_eq_zpow_sum₇ {G ι : Type} [CommGroup G] (T : Finset ι) (a : G) (f : ι → ℤ) : ∏ i ∈ T, a ^ f i = a ^ ∑ i ∈ T, f i := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]
theorem class_expansion_eq_sum_class_pointFactor (hN1 : N1) (X : ModelInDiscsAtInfinity M τ C) (g : F) (E : HDiv Ω F) (hg : g ≠ 0) (hE : IsDivOf Ω F g E) (hU : U1 (X.ex g))
    (T : Finset (HPlace Ω F)) (jf : HPlace Ω F → Fin (r + 1)) (zf : HPlace Ω F → Ω)
    (hs : ∀ P ∈ T, ‖b.j (zf P)‖ < 1 ∧ P = X.Q (jf P) (zf P)) (hT : ∀ j z, ‖b.j z‖ < 1 → E (X.Q j z) ≠ 0 → X.Q j z ∈ T) :
    (∀ j, ∑ P ∈ T.filter (fun P => jf P = j), E P = 0) ∧ C.toCe.cl (X.ex g) = ∑ P ∈ T, E P • C.toCe.cl (C.pt (jf P) (b.j (zf P))) := by
  have hpt : ∀ P ∈ T, ∃ v : Kˣ, (v : K) = C.pt (jf P) (b.j (zf P)) ∧ U1 ((v⁻¹ : Kˣ) : K) := fun P hP =>
    exists_unit_principalUnit_inv hN1 C.toCe _ (principalUnit_pointFactor C _ _ (hs P hP).1)
  choose! pv hpv1 hpv2 using hpt
  obtain ⟨gU, hgU, hgU'⟩ := exists_unit_principalUnit_inv hN1 C.toCe _ hU
  let LF : HPlace Ω F → Fˣ := fun P => Units.mk0 (X.ta (jf P) - algebraMap Ω F (zf P)) (discParameter_sub_const_ne_zero X _ _)
  let exU : Fˣ →* Kˣ := Units.map X.ex.toMonoidHom
  let HF : Fin (r + 1) → Fˣ := fun j => ∏ P ∈ T.filter (fun P => jf P = j), LF P ^ E P
  have hHF : ∀ j, ((HF j : Fˣ) : F) = ∏ P ∈ T.filter (fun P => jf P = j), (X.ta (jf P) - algebraMap Ω F (zf P)) ^ (E P) := by
    intro j; simp only [HF, Units.coe_prod, Units.val_zpow_eq_zpow_val, LF, Units.val_mk0]
  let u : HPlace Ω F → Kˣ := fun P => DiscParameterPowerUnit C.toLr (jf P) 1 * pv P
  let Pi' : Kˣ := ∏ P ∈ T, u P ^ E P
  have hPi : ∀ j, C.co (Pi' : K) j = C.co ((exU (HF j) : Kˣ) : K) j := by
    intro j
    have e1 : exU (HF j) = ∏ P ∈ T, (if jf P = j then exU (LF P) ^ E P else 1) := by
      simp only [HF, map_prod, map_zpow]; rw [Finset.prod_filter]
    rw [e1, Units.coe_prod, Units.coe_prod]
    apply coeff_prod_congr_on_disc C.toLr j T
    intro P hP
    split_ifs with h
    · apply coeff_zpow_congr_on_disc
      show C.co (DiscParameterPower C.toLr (jf P) 1 * ((pv P : Kˣ) : K)) j = C.co (X.ex (X.ta (jf P) - algebraMap Ω F (zf P))) j
      rw [hpv1 P hP, ← h]; exact (coeff_expansion_linear_factor X (jf P) (zf P)).symm
    · rw [show (1 : Kˣ) = 1 ^ E P from (one_zpow _).symm]
      apply coeff_zpow_congr_on_disc
      show C.co (DiscParameterPower C.toLr (jf P) 1 * ((pv P : Kˣ) : K)) j = C.co ((1 : Kˣ) : K) j
      rw [hpv1 P hP, Units.val_one]; exact coeff_parameter_mul_pointFactor_of_ne C.toLr (fun e => h e.symm) _
  have hgi : ((gU⁻¹ : Kˣ) : K) = X.ex g⁻¹ := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hgU, ← map_mul, mul_inv_cancel₀ hg, map_one]
  let Y : Kˣ := gU * Pi'⁻¹
  have hY : ∀ j, C.co (Y : K) j = C.co (X.ex (g * ((HF j : Fˣ) : F)⁻¹)) j := by
    intro j
    have e : X.ex (g * ((HF j : Fˣ) : F)⁻¹) = (gU : K) * (((exU (HF j))⁻¹ : Kˣ) : K) := by
      rw [map_mul, hgU, ← map_inv exU, ← Units.val_inv_eq_inv_val]; rfl
    rw [e, Units.val_mul]
    exact coeff_mul_congr_on_disc C.toLr j rfl (coeff_inv_congr_on_disc C.toLr j (hPi j))
  have hYi : ∀ j, C.co ((Y⁻¹ : Kˣ) : K) j = C.co (X.ex ((g * ((HF j : Fˣ) : F)⁻¹)⁻¹)) j := by
    intro j
    have e : X.ex ((g * ((HF j : Fˣ) : F)⁻¹)⁻¹) = ((exU (HF j) : Kˣ) : K) * ((gU⁻¹ : Kˣ) : K) := by
      rw [mul_inv, inv_inv, mul_comm, map_mul, hgi]; rfl
    rw [e, mul_inv_rev, inv_inv, Units.val_mul]
    exact coeff_mul_congr_on_disc C.toLr j (hPi j) rfl
  have hneg := coeff_neg_div_disc_factors_eq_zero X g E hE T jf zf hs hT
  have hYB : ∀ j, ∀ n < (0 : ℤ), C.co (Y : K) j n = 0 := fun j n hn => by rw [hY j, hHF j]; exact (hneg j).1 n hn
  have hYiB : ∀ j, ∀ n < (0 : ℤ), C.co ((Y⁻¹ : Kˣ) : K) j n = 0 := fun j n hn => by rw [hYi j, hHF j]; exact (hneg j).2 n hn
  let Sg : Kˣ := ∏ P ∈ T, DiscParameterPowerUnit C.toLr (jf P) 1 ^ E P
  let Mj : Fin (r + 1) → ℤ := fun j => ∑ P ∈ T.filter (fun P => jf P = j), E P
  have hSg : ∀ j, C.co (Sg : K) j = C.co ((DiscParameterPowerUnit C.toLr j (Mj j) : Kˣ) : K) j := by
    intro j
    have e1 : DiscParameterPowerUnit C.toLr j (Mj j) = ∏ P ∈ T, (if jf P = j then DiscParameterPowerUnit C.toLr j 1 ^ E P else 1) := by
      rw [← Finset.prod_filter, prod_zpow_eq_zpow_sum₇, discParameterPowerUnit_one_zpow]
    rw [e1, Units.coe_prod, Units.coe_prod]
    apply coeff_prod_congr_on_disc C.toLr j T
    intro P _
    split_ifs with h
    · rw [h]
    · rw [show (1 : Kˣ) = 1 ^ E P from (one_zpow _).symm]
      apply coeff_zpow_congr_on_disc
      show C.co (DiscParameterPower C.toLr (jf P) 1) j = C.co ((1 : Kˣ) : K) j
      have := coeff_discParameterPower_mul_of_ne C.toLr (fun e => h e.symm) 1 (1 : K)
      rwa [mul_one] at this
  let Pp : Kˣ := ∏ P ∈ T, pv P ^ E P
  have hPiS : Pi' = Sg * Pp := by
    simp only [Pi', Sg, Pp, u]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun P _ => mul_zpow _ _ _
  let W : Kˣ := gU * Pp⁻¹
  have hWY : W = Y * Sg := by
    show gU * Pp⁻¹ = gU * Pi'⁻¹ * Sg
    rw [hPiS, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  have hpvU : ∀ P ∈ T, U1 ((pv P : Kˣ) : K) := fun P hP => by rw [hpv1 P hP]; exact principalUnit_pointFactor C _ _ (hs P hP).1
  have hPpU : U1 ((Pp : Kˣ) : K) := by
    simp only [Pp]; rw [Units.coe_prod]
    exact principalUnit_prod₃ C.toCe T _ fun P hP => principalUnit_zpow₂ C.toCe _ (hpvU P hP) (hpv2 P hP) _
  have hPpiU : U1 ((Pp⁻¹ : Kˣ) : K) := by
    simp only [Pp]; rw [← Finset.prod_inv_distrib, Units.coe_prod]
    exact principalUnit_prod₃ C.toCe T _ fun P hP => by rw [← zpow_neg]; exact principalUnit_zpow₂ C.toCe _ (hpvU P hP) (hpv2 P hP) _
  have hWU : U1 ((W : Kˣ) : K) := by
    show U1 (((gU * Pp⁻¹ : Kˣ)) : K)
    rw [Units.val_mul, hgU]; exact principalUnit_mul₄ C.toCe hU hPpiU
  have hWiU : U1 ((W⁻¹ : Kˣ) : K) := by
    show U1 ((((gU * Pp⁻¹)⁻¹ : Kˣ)) : K)
    rw [mul_inv_rev, inv_inv, Units.val_mul]; exact principalUnit_mul₄ C.toCe hPpU hgU'
  have hM : ∀ j, Mj j = 0 := by
    intro j
    have c1 : C.co ((W : Kˣ) : K) j 0 = C.co ((Y : Kˣ) : K) j (0 - Mj j) := by
      rw [hWY, Units.val_mul, mul_comm, congrFun (coeff_mul_congr_on_disc C.toLr j (hSg j) rfl) 0]
      exact coeff_discParameterPower_mul C.toLr j (Mj j) _ 0
    have c2 : C.co ((W⁻¹ : Kˣ) : K) j 0 = C.co ((Y⁻¹ : Kˣ) : K) j (0 - -Mj j) := by
      rw [hWY, mul_inv_rev, Units.val_mul, congrFun (coeff_mul_congr_on_disc C.toLr j (coeff_inv_congr_on_disc C.toLr j (hSg j)) rfl) 0]
      exact coeff_discParameterPower_mul C.toLr j (-Mj j) _ 0
    have n1 : C.co ((W : Kˣ) : K) j 0 ≠ 0 := coeff_zero_ne_zero_of_principalUnit _ hWU j
    have n2 : C.co ((W⁻¹ : Kˣ) : K) j 0 ≠ 0 := coeff_zero_ne_zero_of_principalUnit _ hWiU j
    rw [c1] at n1
    rw [c2] at n2
    have a1 : ¬ (0 - Mj j < 0) := fun h => n1 (hYB j _ h)
    have a2 : ¬ (0 - -Mj j < 0) := fun h => n2 (hYiB j _ h)
    omega
  have hS1 : Sg = 1 := by
    apply Units.ext
    rw [Units.val_one]
    apply boundedLaurent_coeff_injective C.toLr
    funext j
    rw [hSg j, hM j]
    show C.co (DiscParameterPower C.toLr j 0) j = C.co 1 j
    rw [discParameterPower_zero]
  have hWB : ((W : Kˣ) : K) ∈ C.B := by
    rw [hWY, hS1, mul_one]
    apply (C.ft _).2.1.2
    funext p
    exact hYB p.1 _ (by omega)
  refine ⟨hM, ?_⟩
  have e : X.ex g = ((W * Pp : Kˣ) : K) := by
    show X.ex g = ((gU * Pp⁻¹ * Pp : Kˣ) : K)
    rw [inv_mul_cancel_right, hgU]
  rw [e, class_unit_eq_mk, ofMul_mul, QuotientAddGroup.mk_add, ← class_unit_eq_mk, ← class_unit_eq_mk, class_eq_zero_of_principalUnit_mem_B C.toCe W hWU hWB, zero_add]
  simp only [Pp]
  rw [class_prod_zpow]
  exact Finset.sum_congr rfl fun P hP => by rw [hpv1 P hP]
end Dt2
end PadicSections.G.LocalCurveModels.Q
