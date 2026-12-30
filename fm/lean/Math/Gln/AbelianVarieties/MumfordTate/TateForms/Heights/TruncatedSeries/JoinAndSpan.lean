import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.JetOrder
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.BoundedSeries
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU

set_option maxHeartbeats 1000000 in
theorem joinProperty_holds : S.JoinProperty := by
  unfold JoinProperty AllK
  intro K _ _ p _ io V J₁ J₂ J₃ J _ n d D e i₀ x z w₁ w₂ w₃ ι₀ ι₁ ι₂ ι₃ s W S F G c c' T₁ T₂ δ H
    hC hS1 hF hG _ hH hδ hx hw₁ hSe h7
  classical
  unfold Shows at hS1 hF hG
  letI : Algebra K ℂ_[p] := io.toAlgebra
  let Θ : V → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]) := fun u => C (W u) + X u
  let ξ : Fin n → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]) := fun i => C (zt ℂ_[p] i₀ i) + X (ι₀ i)
  let ξ' : Fin n → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]) :=
    fun i => C (MvPowerSeries.C (x i - io (z i))) + ξ i
  let 𝔪 : Ideal (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) := RingHom.ker constantCoeff
  have halgK : ∀ t : K, algebraMap K (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) t = C (MvPowerSeries.C (io t)) := by
    intro t
    first | rfl | simp [MvPolynomial.algebraMap_eq, MvPowerSeries.algebraMap_apply, RingHom.algebraMap_toAlgebra]
  have hplc : ∀ {I J' : Type} (κ₀ : I → V) (κ : J' → V) (g : MvPolynomial (I ⊕ J') ℤ),
      aeval Θ (shiftedRename κ₀ κ s g) = aeval (Sum.elim (fun i => Θ (κ₀ i))
        fun a => Θ (κ a) - ((s (κ a) : ℤ) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))) g := by
    intro I J' κ₀ κ g
    unfold shiftedRename
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun f => aeval f g) (funext fun v => ?_)
    cases v <;> simp
  have hzi : ∀ {T' I : Type} [CommRing T'] [Algebra T' (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))]
      (f : I → MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) (g : MvPolynomial I ℤ), aeval f (zi T' g) = aeval f g := by
    intro T' I _ _ f g
    unfold zi
    have : (aeval f).toRingHom.comp (map (Int.castRingHom T')) = (aeval (R := ℤ) f).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
    exact RingHom.congr_fun this g
  have hΘ0 : ∀ i, Θ (ι₀ i) = C (MvPowerSeries.C (x i)) + ξ i := by
    intro i
    simp only [Θ, ξ, hC.h₀, map_add]
    ring
  have hΘ1 : ∀ a, Θ (ι₁ a) - ((s (ι₁ a) : ℤ) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) =
      C (aeval (zt ℂ_[p] i₀) (w₁ a)) + X (ι₁ a) := by
    intro a
    simp only [Θ, hC.h₁, map_add, map_intCast]
    ring
  have eS := hS1 _ 𝔪 ξ (fun a => Θ (ι₁ a) - ((s (ι₁ a) : ℤ) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])))
    (by
      intro i hi
      rw [Set.mem_singleton_iff] at hi
      subst hi
      simp [𝔪, ξ, zt])
    (by
      intro a
      show Θ (ι₁ a) - _ - aeval ξ (w₁ a) ∈ 𝔪
      rw [RingHom.mem_ker, hΘ1, map_sub, constantCoeff_aeval_eq_aeval_constantCoeff]
      exact sub_aeval_constantCoeff_C_add_X_eq_zero i₀ ι₀ (w₁ a) (ι₁ a))
  have eF := hF _ 𝔪 ξ' (fun a => Θ (ι₂ a) - ((s (ι₂ a) : ℤ) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])))
    (by simp)
    (by
      intro a
      show Θ (ι₂ a) - _ - aeval ξ' (w₂ a) ∈ 𝔪
      rw [RingHom.mem_ker, map_sub, map_sub, constantCoeff_aeval_eq_aeval_constantCoeff]
      have h2 : aeval (fun i => MvPowerSeries.C (x i - io (z i)) + zt ℂ_[p] i₀ i) (w₂ a) =
          W (ι₂ a) - Int.cast (s (ι₂ a)) := by
        rw [hC.h₂, add_sub_cancel_right]
        exact (aeval_map_algebraMap_padicComplex (K := K) (B := MvPowerSeries (Fin n) ℂ_[p]) algebraMap_mvPowerSeries_eq_comp _ _).symm
      have hc : (fun i => constantCoeff (ξ' i)) = fun i => MvPowerSeries.C (x i - io (z i)) + zt ℂ_[p] i₀ i := by
        funext i
        simp only [ξ', ξ, map_add, constantCoeff_C, constantCoeff_X, add_zero]
      rw [hc, h2]
      simp only [Θ, map_add, constantCoeff_C, constantCoeff_X, add_zero, map_intCast]
      ring)
  have eG : ∀ m, _ := fun m => hG m _ 𝔪 (fun e : Empty => (e.elim : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])))
    (fun a => Θ (ι₃ a) - ((s (ι₃ a) : ℤ) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])))
    (by simp)
    (by
      intro a
      show Θ (ι₃ a) - _ - aeval _ (w₃ a) ∈ 𝔪
      rw [RingHom.mem_ker, (w₃ a).eq_C_of_isEmpty, aeval_C, halgK]
      simp only [Θ, hC.h₃, map_add, map_sub, constantCoeff_C, constantCoeff_X, add_zero, map_intCast]
      ring)
  have eS' : ∑ m, C (MvPowerSeries.C (c m)) * aeval Θ (shiftedRename ι₀ ι₁ s (S m)) - aeval ξ T₁ ∈ 𝔪 ^ d := by
    have hS_eq : aeval (Sum.elim (fun i => algebraMap ℂ_[p] (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) (x i) + ξ i)
        (fun a => Θ (ι₁ a) - ((s (ι₁ a) : ℤ) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))))
        (∑ m, c m • zi ℂ_[p] (S m)) = ∑ m, C (MvPowerSeries.C (c m)) * aeval Θ (shiftedRename ι₀ ι₁ s (S m)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, hzi, hplc, Algebra.smul_def, algebraMap_polynomialSeries_eq_C_C]
      refine congrArg (fun q => C (MvPowerSeries.C (c m)) * q) (congrArg (fun f => aeval f (S m)) (funext fun v => ?_))
      cases v with
      | inl i => simp only [Sum.elim_inl, hΘ0, algebraMap_polynomialSeries_eq_C_C]
      | inr a => rfl
    rw [← hS_eq]
    exact eS
  have eF' : aeval Θ (shiftedRename ι₀ ι₂ s F) - aeval ξ' T₂ ∈ 𝔪 ^ d := by
    have hΘ0' : ∀ i, Θ (ι₀ i) = algebraMap K (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) (z i) + ξ' i := by
      intro i
      rw [hΘ0, halgK]
      simp only [ξ', map_sub]
      ring
    have hF_eq : aeval (Sum.elim (fun i => algebraMap K (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) (z i) + ξ' i)
        (fun a => Θ (ι₂ a) - ((s (ι₂ a) : ℤ) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])))) (zi K F) =
        aeval Θ (shiftedRename ι₀ ι₂ s F) := by
      rw [hzi, hplc]
      refine congrArg (fun f => aeval f F) (funext fun v => ?_)
      cases v with
      | inl i => exact (hΘ0' i).symm
      | inr a => rfl
    rw [← hF_eq]
    exact eF
  have eG' : ∀ m, aeval Θ (shiftedRename Empty.elim ι₃ s (G m)) - C (MvPowerSeries.C (io (c' m))) ∈ 𝔪 ^ d := by
    intro m
    have hG_eq : aeval (Sum.elim (fun i => algebraMap K (MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])) (Empty.elim i) +
        (fun e : Empty => (e.elim : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))) i)
        (fun a => Θ (ι₃ a) - ((s (ι₃ a) : ℤ) : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p])))) (zi K (G m)) =
        aeval Θ (shiftedRename Empty.elim ι₃ s (G m)) := by
      rw [hzi, hplc]
      refine congrArg (fun f => aeval f (G m)) (funext fun v => ?_)
      cases v with
      | inl i => exact i.elim
      | inr a => rfl
    have hc_eq : aeval (fun e : Empty => (e.elim : MvPolynomial V (MvPowerSeries (Fin n) ℂ_[p]))) (C (c' m)) =
        C (MvPowerSeries.C (io (c' m))) := by
      rw [aeval_C, halgK]
    rw [← hG_eq, ← hc_eq]
    exact eG m
  obtain ⟨g, hg⟩ : ∃ g, g = shiftedRename ι₀ ι₂ s F - ∑ m, shiftedRename Empty.elim ι₃ s (G m) * shiftedRename ι₀ ι₁ s (S m) := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : MvPolynomial (Fin n) ℂ_[p], Δ = aeval (fun i => C (x i - io (z i)) + X i) (map io T₂) - T₁ :=
    ⟨_, rfl⟩
  rw [← hΔ] at h7
  obtain ⟨Y, hY⟩ : ∃ Y, Y = aeval ξ Δ + ∑ m, C (MvPowerSeries.C (c m - io (c' m))) * aeval Θ (shiftedRename ι₀ ι₁ s (S m)) :=
    ⟨_, rfl⟩
  rw [← hg]
  have hP1 : aeval ξ' T₂ - aeval ξ T₁ = aeval ξ Δ := by
    have hf : (fun i => aeval ξ (C (x i - io (z i)) + X i)) = ξ' := by
      funext i
      simp only [map_add, aeval_C, aeval_X, algebraMap_polynomialSeries_eq_C_C, ξ']
    have hf' : ∀ q : MvPolynomial (Fin n) ℂ_[p], aeval ξ (aeval (fun i => C (x i - io (z i)) + X i) q) =
        aeval (R := ℂ_[p]) ξ' q := by
      intro q
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
    rw [hΔ, map_sub, hf', ← aeval_map_algebraMap_padicComplex (K := K) (fun r => by rw [halgK, algebraMap_polynomialSeries_eq_C_C]; rfl) ξ' T₂]
    rfl
  have hdiff : aeval Θ g - Y ∈ 𝔪 ^ d := by
    have e1 : aeval Θ g - Y = (aeval Θ (shiftedRename ι₀ ι₂ s F) - aeval ξ' T₂) -
        ∑ m, (aeval Θ (shiftedRename Empty.elim ι₃ s (G m)) - C (MvPowerSeries.C (io (c' m)))) * aeval Θ (shiftedRename ι₀ ι₁ s (S m)) -
        (∑ m, C (MvPowerSeries.C (c m)) * aeval Θ (shiftedRename ι₀ ι₁ s (S m)) - aeval ξ T₁) := by
      rw [hY, ← hP1, hg]
      simp only [map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e1]
    exact sub_mem (sub_mem eF' (sum_mem fun m _ => Ideal.mul_mem_right _ _ (eG' m))) eS'
  have hξ : ∀ i, polynomialSeriesCoeffNormLe 1 (ξ i) ∧ vanishesBelowDegree₂ 1 (ξ i) := by
    intro i
    exact ⟨polynomialSeriesCoeffNormLe_C_add_X (seriesCoeffNormLe_coordinateSeries i₀ i) le_rfl _, vanishesBelowDegree_C_add_X _ _ (coeff_zero_coordinateSeries i₀ i)⟩
  have hR : ∀ m, polynomialSeriesCoeffNormLe (H ^ e) (aeval Θ (shiftedRename ι₀ ι₁ s (S m))) := by
    intro m
    rw [hplc]
    refine polynomialSeriesCoeffNormLe_aeval _ _ H e hH (hSe m).1 fun j => ?_
    cases j with
    | inl i =>
      simp only [Sum.elim_inl, Θ, hC.h₀]
      exact polynomialSeriesCoeffNormLe_C_add_X (seriesCoeffNormLe_add (seriesCoeffNormLe_mono (seriesCoeffNormLe_C _) ((hx i).trans hH))
        (seriesCoeffNormLe_mono (seriesCoeffNormLe_coordinateSeries i₀ i) hH)) hH _
    | inr a =>
      simp only [Sum.elim_inr]
      rw [hΘ1]
      exact polynomialSeriesCoeffNormLe_C_add_X (seriesCoeffNormLe_aeval_coordinateSeries i₀ (w₁ a) H (zero_le_one.trans hH) (hw₁ a)) hH _
  unfold Tiny
  intro α β hα hβ
  have h0 : MvPowerSeries.coeff β ((aeval Θ g - Y).coeff α) = 0 := by
    have := ker_constantCoeff_pow_jetOrder V (MvPowerSeries (Fin n) ℂ_[p]) d hdiff
    rw [(mem_jetOrderIdeal_iff d _).1 this α hα, map_zero]
  have hsplit : jt W g = Y + (aeval Θ g - Y) := by
    have hjt : jt W g = aeval Θ g := jet_eq_ringHom_apply W g (aeval Θ).toRingHom (fun u => by simp [Θ])
    rw [hjt]
    abel
  rw [hsplit, MvPolynomial.coeff_add, map_add, h0, add_zero, hY, MvPolynomial.coeff_add, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · have hβD : β.degree ≤ n * D := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ i, β i ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => (hβ i).le
        _ = n * D := by simp
    exact norm_coeff_coeff_aeval_le_of_degree_lt ξ hξ Δ (n * D + d) δ hδ h7 α β (by omega)
  · rw [coeff_sum, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun m _ => ?_
    have hb := polynomialSeriesCoeffNormLe_mul (polynomialSeriesCoeffNormLe_C (V := V) (seriesCoeffNormLe_C (n := n) (c m - io (c' m)))) (hR m) α β
    refine hb.trans ?_
    rw [norm_sub_rev]
    exact (hSe m).2

theorem truncatedSeriesSpan_holds : S.SpanStmt := by
  unfold SpanStmt
  intro E ι _ _ _ L k R U y hL hR hy hspan
  classical
  let u : Module.Basis (Fin (Module.finrank L U)) L U := Module.finBasis L U
  have hden : ∀ i, ∃ a ∈ R, a ≠ 0 ∧ ∀ s, a * (((u i : ι → L) s : L) : E) ∈ R := by
    intro i
    choose a ha ha0 haR using fun s => (hL _ ((u i : ι → L) s).2).2
    refine ⟨∏ s, a s, prod_mem fun s _ => ha s, Finset.prod_ne_zero_iff.2 fun s _ => ha0 s, fun s => ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), mul_comm (a s), mul_assoc]
    exact mul_mem (prod_mem fun t _ => ha t) (haR s)
  choose a haR ha0 hab using hden
  let b : Fin (Module.finrank L U) → ι → E := fun i s => a i * (((u i : ι → L) s : L) : E)
  have hsub : (fun w s => (w s : E)) '' (U : Set (ι → L)) ⊆ Submodule.span E (Set.range b) := by
    rintro _ ⟨w, hw, rfl⟩
    show (fun s => ((w s : L) : E)) ∈ Submodule.span E (Set.range b)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => ((u.repr ⟨w, hw⟩ i : L) : E) / a i, ?_⟩
    have hw' := congrArg (fun v : U => (v : ι → L)) (u.sum_repr ⟨w, hw⟩)
    funext s
    have hs := congrArg (fun v : ι → L => ((v s : L) : E)) hw'
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
    rw [← hs]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, IntermediateField.coe_sum, IntermediateField.coe_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [ha0 i]
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (Submodule.span_le.2 hsub hspan)
  obtain ⟨π, hπ⟩ := (Algebra.linearMap k E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k E).injective)
  have hπk : ∀ x (hx : x ∈ k), π x = ⟨x, hx⟩ := fun x hx => LinearMap.congr_fun hπ ⟨x, hx⟩
  have hbR : ∀ i s, b i s ∈ R := fun i s => hab i s
  have hbk : ∀ i s, b i s ∈ k := fun i s => hR _ (hbR i s)
  refine ⟨fun i => (π (e i) : E), b, fun i => ⟨(π (e i)).2, hbR i⟩, ?_⟩
  funext s
  have h1 : y s = (π (y s) : E) := by rw [hπk _ (hy s)]
  rw [h1, ← he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : e i * b i s = (⟨b i s, hbk i s⟩ : k) • e i := by rw [Algebra.smul_def, mul_comm]; rfl
  rw [this, map_smul, smul_eq_mul, MulMemClass.coe_mul, mul_comm]

end MumfordTateTateForms.LU.S
