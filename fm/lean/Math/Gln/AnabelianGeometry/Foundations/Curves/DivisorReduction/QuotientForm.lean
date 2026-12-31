import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.PushforwardEquality

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem exists_mul_eq_mem_riemannRochSpace_smul_inf (H : IsReductionSetting k p C s u rd rp) (g : u) (hg0 : rd g ≠ 0) :
    ∃ (N : ℕ) (a a' : u), rd a ≠ 0 ∧ rd a' ≠ 0 ∧
      (a : C.F) ∈ B.LSp ((N : ℤ) • Finsupp.single C.inf 1) ∧
      (a' : C.F) ∈ B.LSp ((N : ℤ) • Finsupp.single C.inf 1) ∧ (g : C.F) * a' = a := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  have hgen := H.2.2.1.2.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hgF : (g : C.F) ≠ 0 := fun h => hg0 (by rw [show g = 0 from Subtype.ext h, map_zero])
  obtain ⟨Dg, hDg⟩ := hdiv _ hgF
  let Pg : C.Dv := Finsupp.erase C.inf (Dg.mapRange (fun n => max (-n) 0) (by simp))
  have hPg : ∀ V, Pg V = if V = C.inf then 0 else max (-Dg V) 0 := by
    intro V
    by_cases h : V = C.inf
    · subst h; simp [Pg]
    · simp [Pg, Finsupp.erase_ne h, h]
  set dP := B.HDiv.deg Pg with hdP
  set N1 : ℕ := dP.toNat + 2 * C.g with hN1
  set X : C.Dv := (N1 : ℤ) • Finsupp.single C.inf 1 - Pg with hX
  have hdX : B.HDiv.deg X = N1 - dP := by
    rw [hX, PadicSections.G.RiemannRochInterpolation.deg_sub, Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_of_isFunField hF]
  have hdX2 : 2 * (C.g : ℤ) - 2 < B.HDiv.deg X := by
    rw [hdX, hN1]; push_cast; have := Int.self_le_toNat dP; omega
  haveI : FiniteDimensional Ω (B.LSp X) := (hgen.1 _).1
  have hr := finrank_riemannRochSpace_of_deg_gt hF hgen hdX2
  have hpos : 0 < Module.finrank Ω (B.LSp X) := by
    rw [hdX, hN1] at hr; push_cast at hr; have := Int.self_le_toNat dP; omega
  obtain ⟨⟨a0, ha0L⟩, hyp360⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := Ω)).1 hpos
  have ha0 : a0 ≠ 0 := fun h => hyp360 (Subtype.ext h)
  obtain ⟨c', hc'⟩ := H.2.2.2.2.1.2.2.2.2.1 a0
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.map_zero, Valuation.zero_iff] at hc'
    exact ha0 hc'
  have hac : u.valuation (algebraMap Ω C.F c') ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc'0)
  have hmv : u.valuation (a0 * algebraMap Ω C.F c'⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, hc', mul_inv_cancel₀ hac]
  have hmmem : a0 * algebraMap Ω C.F c'⁻¹ ∈ u := by
    rw [← ValuationSubring.valuation_le_one_iff, hmv]
  let m' : u := ⟨_, hmmem⟩
  have hm'u : IsUnit m' := (u.valuation_eq_one_iff m').2 hmv
  have hm'0 : rd m' ≠ 0 := (hm'u.map rd).ne_zero
  have hm'X : (m' : C.F) ∈ B.LSp X := by
    show a0 * algebraMap Ω C.F c'⁻¹ ∈ _
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ ha0L
  have hm'F : (m' : C.F) ≠ 0 := fun h => hm'0 (by rw [show m' = 0 from Subtype.ext h, map_zero])
  obtain ⟨Dm, hDm⟩ := hdiv _ hm'F
  have hmXd := (mem_riemannRochSpace_iff_neg_le_div hF hDm X).1 hm'X
  set N : ℕ := N1 + (-(Dg C.inf)).toNat with hN
  have hPg0 : ∀ V, 0 ≤ Pg V := fun V => by rw [hPg V]; split_ifs <;> simp
  have hXle : X ≤ (N : ℤ) • Finsupp.single C.inf 1 := by
    intro V
    rw [hX, Finsupp.sub_apply]
    have := hPg0 V
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> omega
  refine ⟨N, g * m', m', ?_, hm'0, ?_, riemannRochSpace_mono_of_isFunField hF hXle hm'X, rfl⟩
  · rw [map_mul]; exact mul_ne_zero hg0 hm'0
  · show (g : C.F) * m' ∈ _
    rw [mem_riemannRochSpace_iff_neg_le_div hF (PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDg hDm)]
    intro V
    have h1 := hmXd V
    rw [hX, Finsupp.sub_apply, hPg V] at h1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h1 ⊢
    by_cases hV : V = C.inf
    · subst hV
      simp only [if_true] at h1 ⊢
      have := Int.self_le_toNat (-(Dg C.inf))
      rw [hN]; push_cast; omega
    · simp only [if_neg hV, if_neg (Ne.symm hV)] at h1 ⊢
      have := le_max_left (-Dg V) 0
      omega

end

end PadicSections.G.ThetaVarieties
