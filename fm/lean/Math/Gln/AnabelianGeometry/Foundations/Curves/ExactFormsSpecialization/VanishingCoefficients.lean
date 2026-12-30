import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.AdjugateMap
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.ValueSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part03

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem exists_one_add_sum_coeffs_vanish_at_specialization (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hGv : GenericValuesStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Q : Fin C.g → C.CurvePlace₂)
    (hQ : IsNonspecialPointFamily C (k0 K k Ω) Q) (τ : Fin C.g → C.F) (hτ : IsLocalParameterFamily C (k0 K k Ω) Q τ)
    (P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (l : Fin C.g × Fin (p - 1) → C.F)
    (hl : IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l) (σ : Fin C.g × Fin (p - 1) → Fin C.g × Fin p)
    (T : Fin C.g → Fin C.g × Fin p) (hST : IsNonzeroMinorRowSplit (FullCoeffValueMatrix p τ Q l) σ T) (z : Fin p)
    (hz : (z : ℕ) = 0) (sp₀ : Sp Ω) (hsp₀ : SpecializesValues C (k0 K k Ω) p Q P sp₀) (sp' : Sp Ω)
    (hOv : sp'.IsSpecializationOver (k0 K k Ω)) (hRw : ∀ a ∈ GenericValueRing C (k0 K k Ω) p Q P, a ∈ sp'.w)
    (hker : ∀ a ∈ GenericValueRing C (k0 K k Ω) p Q P, sp'.SpecializesTo₂ a 0 → sp₀.SpecializesTo₂ a 0)
    (hy : ∀ i, sp'.SpecializesTo₂ ((AnnihilatingRowsColumnBlock (FullCoeffValueMatrix p τ P l) σ T z).mulVec (LocalParameterValues τ P) i) 0) :
    ∃ (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (c : Fin C.g × Fin (p - 1) → Ω),
      C.IsCurveReductionAlong (k0 K k Ω) sp' u rd rp ∧
      (∀ j (f : C.F), f ∈ (Q j).1 → f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) →
        f ∈ (rp (P j)).1 ∧ sp'.SpecializesTo₂ (C.vl (P j) f) (C.vl (rp (P j)) f)) ∧
      ∀ i j, FrobeniusBasisCoeff p (τ i) (1 + ∑ m, ((-c m) ^ p) • l m) j ∈ (rp (P i)).1 ∧
        (rp (P i)).1.valuation (FrobeniusBasisCoeff p (τ i) (1 + ∑ m, ((-c m) ^ p) • l m) j) < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  obtain ⟨Δ⟩ := PadicSections.G.Mv.derivationStatement_holds p K k Ω hp hU C hC
  set R := GenericValueRing C (k0 K k Ω) p Q P with hRdef
  set μ := FullCoeffValueMatrix p τ P l with hμdef
  have hGm := frobeniusCoeffRegularAtBase_holds p K k Ω hp hU C hC Q hQ τ hτ l hl
  have hμR : ∀ r m, μ r m ∈ R := fun r m =>
    Subring.subset_closure ⟨r.1, _, (hGm r.1 r.2 m).1, (hGm r.1 r.2 m).2, rfl⟩
  have hτQ : ∀ i, τ i ∈ (Q i).1 := fun i => ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le
  have hτp : ∀ i, τ i ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun i => (C.FunctionSubfieldOver (k0 K k Ω)).pow_mem (hτ i).1 p
  have hxR : ∀ i, LocalParameterValues τ P i ∈ R := fun i =>
    Subring.subset_closure ⟨i, τ i, hτQ i, hτp i, rfl⟩
  obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hU C hC sp' hOv
  have hj8 := hJ8 p K k Ω hp hU C hC sp' u rd rp hOv hRj
  have hj8f : ∀ V W : C.CurvePlace₂, rp V = W → ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ W.1 →
      f ∈ V.1 ∧ sp'.SpecializesTo₂ (C.vl V f) (C.vl W f) := fun V W h => (hj8.1 V W).mp h
  have hspec : ∀ j (f : C.F), f ∈ (Q j).1 → f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      f ∈ (rp (P j)).1 ∧ sp'.SpecializesTo₂ (C.vl (P j) f) (C.vl (rp (P j)) f) := fun j f hf hfp =>
    placeValue_specializesTo_reducedPoint hGv hp hU hC P hP sp' rp hj8f j f hfp (hRw _ (Subring.subset_closure ⟨j, f, hf, hfp, rfl⟩))
  refine ⟨u, rd, rp, ?_⟩
  set Q' : Fin C.g → C.CurvePlace₂ := fun j => rp (P j) with hQ'
  set μ' := FullCoeffValueMatrix p τ Q' l with hμ'def
  set x' := LocalParameterValues τ Q' with hx'def
  have hRle : R ≤ sp'.w.toSubring := fun a ha => hRw a ha
  let ρR : R →+* Ω := sp'.ρ.comp (Subring.inclusion hRle)
  have hρ : ∀ a : R, sp'.SpecializesTo₂ a (ρR a) := fun a => ⟨hRle a.2, rfl⟩
  set μR : Matrix (Fin C.g × Fin p) (Fin C.g × Fin (p - 1)) R := Matrix.of fun r m => ⟨μ r m, hμR r m⟩
  have hμR1 : μR.map R.subtype = μ := by ext r m; rfl
  have hμR2 : μR.map ρR = μ' := by
    ext r m
    exact specialization_value_unique₂ sp' (hρ _) (hspec r.1 _ (hGm r.1 r.2 m).1 (hGm r.1 r.2 m).2).2
  have hxρ : ∀ i, ρR ⟨_, hxR i⟩ = x' i := fun i =>
    specialization_value_unique₂ sp' (hρ _) (hspec i _ (hτQ i) (hτp i)).2
  have hd' : (μ'.submatrix σ id).det ≠ 0 := by
    intro h0
    have e1 : ρR (μR.submatrix σ id).det = (μ'.submatrix σ id).det := by
      rw [RingHom.map_det, ← hμR2]; rfl
    have e2 : ((μR.submatrix σ id).det : Ω) = (μ.submatrix σ id).det := by
      rw [← hμR1]; rw [show (μR.map R.subtype).submatrix σ id = R.subtype.mapMatrix (μR.submatrix σ id) from rfl,
        ← RingHom.map_det]; rfl
    have hsp0 : sp'.SpecializesTo₂ (μ.submatrix σ id).det 0 := by
      have := hρ (μR.submatrix σ id).det
      rw [e1, h0, e2] at this; exact this
    have h1 := hker _ (by rw [← e2]; exact ((μR.submatrix σ id).det).2) hsp0
    have h2 := specializesTo_det sp₀ (μ.submatrix σ id) ((FullCoeffValueMatrix p τ Q l).submatrix σ id)
      (fun k m => hsp₀.2 (σ k).1 _ (hGm (σ k).1 (σ k).2 m).1 (hGm (σ k).1 (σ k).2 m).2)
    exact hST.2.2.2 (specialization_value_unique₂ sp₀ h2 h1)
  set NR := (μR.submatrix σ id).det • (Matrix.of fun r ρ => if ρ = T r then (1 : R) else 0) -
      (μR.submatrix T id) * (μR.submatrix σ id).adjugate *
        (Matrix.of fun k ρ => if ρ = σ k then (1 : R) else 0) with hNR
  have hN1 : AdjugateAnnihilatingRows μ σ T = NR.map R.subtype := by
    rw [hNR, adjugate_formula_map_ringHom, hμR1]; rfl
  have hN2 : NR.map ρR = AdjugateAnnihilatingRows μ' σ T := by
    rw [hNR, adjugate_formula_map_ringHom, hμR2]; rfl
  set v : Fin C.g × Fin p → Ω := fun ρ => if (ρ.2 : ℕ) = 0 then x' ρ.1 else 0 with hv
  have hNv : (AdjugateAnnihilatingRows μ' σ T) *ᵥ v = 0 := by
    funext r
    have hyr := hy r
    simp only [AnnihilatingRowsColumnBlock, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id] at hyr
    rw [hN1] at hyr
    set yr : R := ∑ j, NR r (j, z) * ⟨_, hxR j⟩ with hyrdef
    have hyc : (yr : Ω) = ∑ j, (NR.map R.subtype) r (j, z) * LocalParameterValues τ P j := by
      simp [hyrdef]
    rw [← hyc] at hyr
    have hρ0 : ρR yr = 0 := specialization_value_unique₂ sp' (hρ yr) hyr
    have hρe : ρR yr = ∑ j, (AdjugateAnnihilatingRows μ' σ T) r (j, z) * x' j := by
      rw [hyrdef, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hxρ, ← hN2]; rfl
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fintype.sum_prod_type]
    rw [hρe] at hρ0
    rw [← hρ0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single z]
    · simp only [hv]; rw [if_pos hz]
    · intro j _ hj
      have : ¬ (j : ℕ) = 0 := fun h => hj (Fin.ext (by rw [h, hz]))
      simp only [hv]; rw [if_neg this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ z) h
  obtain ⟨c, hc⟩ := exists_mulVec_eq_of_kernel μ' σ T hST.2.2.1 hd' v (by unfold AdjugateAnnihilatingRows RowMinor at hNv; exact hNv)
  refine ⟨c, hRj, hspec, fun i j => ?_⟩
  have hdτ : Δ.dr (τ i) ≠ 0 := by
    intro h0
    have := Δ.hK (Q i) (τ i) (hτ i).2
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero (Q i) (hτ i).2) this.symm
  rw [coeff_one_add_sum_neg_pow_smul hp hU hC Δ (τ i) hdτ l c j]
  have hmemG : ∀ m, FrobeniusBasisCoeff p (τ i) (l m) j ∈ (Q' i).1 := fun m =>
    (hspec i _ (hGm i j m).1 (hGm i j m).2).1
  have hmemτ : τ i ∈ (Q' i).1 := (hspec i _ (hτQ i) (hτp i)).1
  have hmem : (if (j : ℕ) = 0 then τ i else 0) +
      ∑ m, algebraMap Ω C.F (-c m) * FrobeniusBasisCoeff p (τ i) (l m) j ∈ (Q' i).1 := by
    refine add_mem ?_ (sum_mem fun m _ => mul_mem ((Q' i).2.1 _) (hmemG m))
    split_ifs; exacts [hmemτ, zero_mem _]
  refine ⟨hmem, ?_⟩
  have hvl : C.vl (Q' i) ((if (j : ℕ) = 0 then τ i else 0) +
      ∑ m, algebraMap Ω C.F (-c m) * FrobeniusBasisCoeff p (τ i) (l m) j) = 0 := by
    have hsum : ∑ m, algebraMap Ω C.F (-c m) * FrobeniusBasisCoeff p (τ i) (l m) j ∈ (Q' i).1 :=
      sum_mem fun m _ => mul_mem ((Q' i).2.1 _) (hmemG m)
    have hif : (if (j : ℕ) = 0 then τ i else 0) ∈ (Q' i).1 := by split_ifs; exacts [hmemτ, zero_mem _]
    rw [PlaceValueLinearity.value_add₂ C hF (Q' i) _ _ hif hsum,
      PlaceValueLinearity.value_sum₂ C hF (Q' i) _ _ (fun m _ => mul_mem ((Q' i).2.1 _) (hmemG m))]
    have hcv := congrFun hc (i, j)
    simp only [Matrix.mulVec, dotProduct, hμ'def, FullCoeffValueMatrix, Matrix.of_apply, hv] at hcv
    have e : ∀ m, C.vl (Q' i) (algebraMap Ω C.F (-c m) * FrobeniusBasisCoeff p (τ i) (l m) j) =
        -(C.vl (Q' i) (FrobeniusBasisCoeff p (τ i) (l m) j) * c m) := by
      intro m
      rw [PlaceValueLinearity.value_mul₃ C hF (Q' i) _ _ ((Q' i).2.1 _) (hmemG m), PlaceValueLinearity.value_algebraMap₃]; ring
    simp_rw [e]
    rw [Finset.sum_neg_distrib, hcv]
    split_ifs with hj
    · simp [hx'def, LocalParameterValues]
    · have h0 := PlaceValueLinearity.value_algebraMap₃ C (Q' i) 0
      rw [map_zero] at h0
      simp [h0]
  have := PlaceValueLinearity.valuation_sub_value_lt_one₄ C hF (Q' i) _ hmem
  rwa [hvl, map_zero, sub_zero] at this

end PadicSections.G
