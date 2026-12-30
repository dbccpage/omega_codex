import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.BaseFunctionsStatement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Scaling

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem lift_mem_of_forall_functionsOver_mem (hLD : PlaceDivisorFirstStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F)
    (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp)
    (E L' : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F) (hLk : L' ≤ k0 K k Ω)
    (hLE : L' ≤ E) (hDw : ∀ a ∈ E, a ∈ s.w → D a ∈ s.w)
    (hLf : IsDerivationLiftToFunctions C E D δ) (hδL : ∀ f ∈ C.FunctionSubfieldOver L', δ f ∈ u) :
    ∀ f ∈ C.FunctionSubfieldOver E, f ∈ u → δ f ∈ u := by
  intro f hf hfu
  have hFLk : ∀ x ∈ C.FunctionSubfieldOver (k0 K k Ω), x ∈ u := fun x hx => (hR.2.2.2.1 x hx).1
  have hLk' : C.FunctionSubfieldOver L' ≤ C.FunctionSubfieldOver (k0 K k Ω) := FL_monotone_of_le C hLk
  have hLE' : C.FunctionSubfieldOver L' ≤ C.FunctionSubfieldOver E := FL_monotone_of_le C hLE
  have hwu : ∀ a : Ω, a ∈ s.w → algebraMap Ω C.F a ∈ u := by
    intro a ha; have h1 := hR.1; rw [← h1] at ha; exact ha
  obtain ⟨hder, hconst⟩ := hLf
  have hδ0 : δ 0 = 0 := by
    have := (hder 0 (Subfield.zero_mem _) 0 (Subfield.zero_mem _)).2.1
    simp only [add_zero] at this
    linear_combination -this
  have hδ1 : δ 1 = 0 := by
    have := (hder 1 (Subfield.one_mem _) 1 (Subfield.one_mem _)).2.2
    simp only [mul_one, one_mul] at this
    linear_combination -this
  let G : C.F → Prop := fun y => y ∈ C.FunctionSubfieldOver E ∧ y ∈ u ∧ δ y ∈ u
  have gadd : ∀ y z, G y → G z → G (y + z) := by
    rintro y z ⟨hy1, hy2, hy3⟩ ⟨hz1, hz2, hz3⟩
    refine ⟨Subfield.add_mem _ hy1 hz1, u.add_mem _ _ hy2 hz2, ?_⟩
    rw [(hder y hy1 z hz1).2.1]; exact u.add_mem _ _ hy3 hz3
  have gmul : ∀ y z, G y → G z → G (y * z) := by
    rintro y z ⟨hy1, hy2, hy3⟩ ⟨hz1, hz2, hz3⟩
    refine ⟨Subfield.mul_mem _ hy1 hz1, u.mul_mem _ _ hy2 hz2, ?_⟩
    rw [(hder y hy1 z hz1).2.2]
    exact u.add_mem _ _ (u.mul_mem _ _ hy2 hz3) (u.mul_mem _ _ hz2 hy3)
  have g0 : G 0 := ⟨Subfield.zero_mem _, u.zero_mem, by rw [hδ0]; exact u.zero_mem⟩
  have gsum : ∀ {ι : Type} [Fintype ι] (t : ι → C.F), (∀ i, G (t i)) → G (∑ i, t i) := by
    intro ι _ t ht
    exact Finset.sum_induction t G gadd g0 (fun i _ => ht i)
  have gFL : ∀ x ∈ C.FunctionSubfieldOver L', G x := fun x hx =>
    ⟨hLE' hx, hFLk x (hLk' hx), hδL x hx⟩
  have gconst : ∀ o ∈ E, o ∈ s.w → G (algebraMap Ω C.F o) := by
    intro o hoE how
    refine ⟨algebraMap_mem_functionsOver C E hoE, hwu o how, ?_⟩
    rw [hconst o hoE]; exact hwu _ (hDw o hoE how)
  have grep : ∀ {ι : Type} [Fintype ι] (o : ι → Ω) (x : ι → C.F), (∀ i, o i ∈ E) →
      (∀ i, o i ∈ s.w) → (∀ i, x i ∈ C.FunctionSubfieldOver L') → G (∑ i, o i • x i) := by
    intro ι _ o x hoE how hx
    refine gsum _ (fun i => ?_)
    rw [Algebra.smul_def]
    exact gmul _ _ (gconst _ (hoE i) (how i)) (gFL _ (hx i))
  have ginv : ∀ y v, G y → v ∈ u → y * v = 1 → G v := by
    rintro y v ⟨hy1, hy2, hy3⟩ hv hyv
    have hy0 : y ≠ 0 := by rintro rfl; simp at hyv
    have hvy : v = y⁻¹ := eq_inv_of_mul_eq_one_right hyv
    have hv1 : v ∈ C.FunctionSubfieldOver E := by rw [hvy]; exact Subfield.inv_mem _ hy1
    refine ⟨hv1, hv, ?_⟩
    have h := (hder y hy1 v hv1).2.2
    rw [hyv, hδ1] at h
    have : δ v = -(v * v) * δ y := by
      have h' : y * δ v = - (v * δ y) := by linear_combination -h
      calc δ v = (v * y) * δ v := by rw [mul_comm v y, hyv, one_mul]
        _ = v * (y * δ v) := by ring
        _ = -(v * v) * δ y := by rw [h']; ring
    rw [this]
    exact u.mul_mem _ _ (u.neg_mem _ (u.mul_mem _ _ hv hv)) hy3
  obtain ⟨N, M, hN, hM, hM0, rfl⟩ := exists_isFiniteCombination_eq_div C E L' hf
  obtain ⟨ι, _, c, d, hcE, hdL, rfl⟩ := hM
  obtain ⟨ι1, _, c1, d1, hc1, hd1, hli1, heq1⟩ :=
    exists_linearIndependent_sum_smul_eq hLD hp hU C hC E L' hLE _ ι rfl c d hcE hdL
  rw [heq1] at hM0 hfu ⊢
  have hex : ∃ j, c1 j ≠ 0 := by
    by_contra hne; push Not at hne
    exact hM0 (by simp [hne])
  obtain ⟨i₀, hc0, hdiv⟩ := exists_forall_div_mem_valuationSubring s.w c1 hex
  set cc := c1 i₀ with hcc
  have hccE : cc ∈ E := hc1 i₀
  have hdivE : ∀ i, c1 i / cc ∈ E := fun i => E.div_mem (hc1 i) hccE
  obtain ⟨v, hv, hMv⟩ := exists_sum_smul_mul_eq_one_of_coeff_eq_one C (k0 K k Ω) s u rd rp hR (fun i => c1 i / cc) d1 hdiv
    (fun i => hLk' (hd1 i)) hli1 i₀ (div_self hc0)
  have gM' : G (∑ i, (c1 i / cc) • d1 i) := grep _ _ hdivE hdiv hd1
  have gv : G v := ginv _ v gM' hv hMv
  obtain ⟨ι2, _, a2, x2, ha2, hx2, rfl⟩ := hN
  obtain ⟨ι3, _, a3, x3, ha3, hx3, hli3, heq3⟩ :=
    exists_linearIndependent_sum_smul_eq hLD hp hU C hC E L' hLE _ ι2 rfl (fun i => a2 i / cc) x2
      (fun i => E.div_mem (ha2 i) hccE) hx2
  have hcinv : algebraMap Ω C.F cc⁻¹ ≠ 0 := by
    rw [map_ne_zero]; exact inv_ne_zero hc0
  have hM' := sum_div_smul_eq_inv_mul_sum C c1 d1 cc
  have hN' := sum_div_smul_eq_inv_mul_sum C a2 x2 cc
  have hfq : (∑ i, a2 i • x2 i) / (∑ i, c1 i • d1 i) =
      (∑ i, (a2 i / cc) • x2 i) * v := by
    have hvv : v = (∑ i, (c1 i / cc) • d1 i)⁻¹ := eq_inv_of_mul_eq_one_right hMv
    rw [hvv, ← div_eq_mul_inv, hM', hN', mul_div_mul_left _ _ hcinv]
  rw [hfq] at hfu ⊢
  have hN'u : (∑ i, (a2 i / cc) • x2 i) ∈ u := by
    have : (∑ i, (a2 i / cc) • x2 i) = ((∑ i, (a2 i / cc) • x2 i) * v) *
        (∑ i, (c1 i / cc) • d1 i) := by
      rw [mul_assoc, mul_comm v, hMv, mul_one]
    rw [this]; exact u.mul_mem _ _ hfu gM'.2.1
  rw [heq3] at hN'u ⊢
  have ha3w := coeff_mem_of_sum_smul_mem C (k0 K k Ω) s u rd rp hR a3 x3 (fun i => hLk' (hx3 i)) hli3 hN'u
  exact (gmul _ _ (grep _ _ ha3 ha3w hx3) gv).2.2

end PadicSections.G.Mv
