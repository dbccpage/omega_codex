import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas

noncomputable section

open Classical

namespace PadicSections.G.RationalEffectiveDivisor

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem inRiemannRochSpace_of_le {D D' : B.HDiv K F} (h : D ≤ D') {f : F} (hf : B.InL D f) : B.InL D' f := by
  intro V t ht
  refine (hf V t ht).trans ((zpow_le_zpow_iff_right_of_lt_one₀ (PadicSections.G.DivisorDegreeElementary.unif_pos ht) ht.1).2 ?_)
  have := Finsupp.le_def.1 h V
  omega

theorem riemannRochSpace_mono₁₄ {D D' : B.HDiv K F} (h : D ≤ D') : B.LSp D ≤ B.LSp D' :=
  Submodule.span_mono fun _ hf => inRiemannRochSpace_of_le h hf

theorem val_const (V : B.HPlace K F) {a : K} (ha : a ≠ 0) : V.1.valuation (algebraMap K F a) = 1 := by
  have h1 : V.1.valuation (algebraMap K F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have h2 : V.1.valuation (algebraMap K F a⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a⁻¹)
  have hmul : V.1.valuation (algebraMap K F a) * V.1.valuation (algebraMap K F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := hmul.symm
    _ ≤ _ := mul_le_of_le_one_right' h2

theorem one_mem_riemannRochSpace_of_nonneg₂ {D : B.HDiv K F} (h : 0 ≤ D) : (1 : F) ∈ B.LSp D := by
  refine Submodule.subset_span ?_
  intro V t ht
  rw [map_one]
  calc (1 : _) = V.1.valuation t ^ (0 : ℤ) := (zpow_zero _).symm
    _ ≤ _ := (zpow_le_zpow_iff_right_of_lt_one₀ (PadicSections.G.DivisorDegreeElementary.unif_pos ht) ht.1).2 (by
      have := Finsupp.le_def.1 h V
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega)

variable {p : ℕ} {K' k Ω : Type} [Field K'] [Field k] [Field Ω] [Algebra K' k] [Algebra k Ω] [Algebra K' Ω]
  [IsScalarTower K' k Ω]

theorem gl_of (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) (hGn : PlaceDivisorTowerClause) (hp : p.Prime) (hU : IsUniversalDomain p K' k Ω) (C : Cv K' Ω)
    (hC : C.IsCurveModel) (L' : IntermediateField K' Ω) (E : C.Dv) (hE0 : 0 ≤ E) (hℓ : C.ℓ E = 1)
    (hX : E - (C.g : ℤ) • C.pnt C.inf ∈ B.DegreeZeroDivisors Ω C.F)
    (hfl : C.fl (E - (C.g : ℤ) • C.pnt C.inf) ≤ L') : E ∈ RationallySpannedDivisors C L' := by
  obtain ⟨G, hG1, hG2, hG3⟩ := hRa p K' k Ω hp hU C hC L'
  have hnInf : ∀ r : ℕ, C.nInf r = (r : ℤ) • C.pnt C.inf := fun r => rfl
  have hgS : C.g ∈ {r : ℕ | C.ℓ (E - (C.g : ℤ) • C.pnt C.inf + C.nInf r) ≠ 0} := by
    show C.ℓ (E - (C.g : ℤ) • C.pnt C.inf + C.nInf C.g) ≠ 0
    rw [hnInf, sub_add_cancel, hℓ]
    exact one_ne_zero
  have hrS : C.ℓ (E - (C.g : ℤ) • C.pnt C.inf + C.nInf (C.rX (E - (C.g : ℤ) • C.pnt C.inf))) ≠ 0 :=
    Nat.sInf_mem ⟨_, hgS⟩
  have hrg : C.rX (E - (C.g : ℤ) • C.pnt C.inf) ≤ C.g := Nat.sInf_le hgS
  set r := C.rX (E - (C.g : ℤ) • C.pnt C.inf) with hr
  set E' := E - (C.g : ℤ) • C.pnt C.inf + C.nInf r with hE'
  have hE'e : E = E' + ((C.g : ℤ) - r) • C.pnt C.inf := by
    rw [hE', hnInf, sub_smul]
    abel
  have hE'E : E' ≤ E := by
    rw [Finsupp.le_def]
    intro V
    have h1 : E V = E' V + (((C.g : ℤ) - r) • C.pnt C.inf) V := by
      conv_lhs => rw [hE'e]
      rfl
    have h2 : 0 ≤ (((C.g : ℤ) - r) • C.pnt C.inf) V := by
      simp only [Finsupp.smul_apply, smul_eq_mul, Cv.pnt, Finsupp.single_apply]
      split_ifs <;> omega
    omega
  have hFD : FiniteDimensional Ω (B.LSp E) := (hC.2.1.1 E).1
  have h1 : (1 : C.F) ∈ B.LSp E := one_mem_riemannRochSpace_of_nonneg₂ hE0
  have hspan : Submodule.span Ω {(1 : C.F)} = B.LSp E :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.singleton_subset_iff.2 h1))
      (by rw [finrank_span_singleton one_ne_zero]; exact hℓ.symm)
  have hne : B.LSp E' ≠ ⊥ := fun h => hrS (by
    show Module.finrank Ω (B.LSp E') = 0
    rw [h]
    exact finrank_bot Ω C.F)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hfE : f ∈ B.LSp E := riemannRochSpace_mono₁₄ hE'E hf
  rw [← hspan] at hfE
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hfE
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf0 (zero_smul _ _)
  have hE'0 : 0 ≤ E' := by
    rw [Finsupp.le_def]
    intro V
    obtain ⟨t, -, -, ht⟩ := (hGn p K' k Ω hp hU C hC).1 V
    have h3 := PadicSections.G.DivisorDegreeElementary.inRiemannRoch_of_mem hf V _ ht
    rw [Algebra.smul_def, mul_one, val_const V ha0] at h3
    have h4 : (1 : _) = V.1.valuation (t - algebraMap Ω C.F (C.vl V t)) ^ (0 : ℤ) := (zpow_zero _).symm
    rw [h4, zpow_le_zpow_iff_right_of_lt_one₀ (PadicSections.G.DivisorDegreeElementary.unif_pos ht) ht.1] at h3
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hE'G : E' ∈ G := (hG3 _ hX).2 hfl E' hE'0 (by
    rw [show E' - C.nInf r - (E - (C.g : ℤ) • C.pnt C.inf) = 0 by rw [hE']; abel]
    exact (B.Prin Ω C.F).zero_mem)
  have hinf : C.IsRationalPointOver L' C.inf := by
    have h5 := (hPv p K' k Ω hp hU C hC ⊥ C.inf).1 hC.2.2.2.2.2.2.2.1
    refine (hPv p K' k Ω hp hU C hC L' C.inf).2 fun f hf hfV => ?_
    exact (bot_le : (⊥ : IntermediateField K' Ω) ≤ L') (h5 f hf hfV)
  have hEG : E ∈ G := by
    rw [hE'e]
    exact G.add_mem hE'G (G.zsmul_mem (hG2 C.inf hinf) _)
  exact (hG1 E).1 hEG

end PadicSections.G.RationalEffectiveDivisor
